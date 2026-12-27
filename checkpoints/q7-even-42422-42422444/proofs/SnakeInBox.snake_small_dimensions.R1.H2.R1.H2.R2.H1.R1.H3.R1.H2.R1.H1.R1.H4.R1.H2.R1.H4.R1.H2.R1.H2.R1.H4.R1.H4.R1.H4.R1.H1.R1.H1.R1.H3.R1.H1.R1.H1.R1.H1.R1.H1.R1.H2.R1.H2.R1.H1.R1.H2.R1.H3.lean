import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s39068 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959367) (lf 855766399552307222) (lf 90117)) (node (lf 15503581351) (lf 9150593961442522431532) (lf 15503581351) (lf 15503581351)) (node (lf 119310502125705) (lf 9150666041026793046100) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080994217999302828) (lf 134706147819630) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 614411) (lf 126452897726518) (lf 8781415882289246978086) (lf 614411)) (node (lf 12819243183) (lf 9150593965840568942644) (lf 12819243183) (lf 12819243183)) (node (lf 15101173961) (lf 138001058430984) (lf 15101173961) (lf 15101173961)) (node (lf 974903) (lf 6272568599774962565128) (lf 974903) (lf 974903))) (node (node (lf 99516339626131) (lf 1080987065200279648) (lf 909835988728627270) (lf 99516339626131)) (node (lf 11437512780695877238806) (lf 16107044918) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 1130534358286712852) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522845) (lf 7305577262904345001996) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 119857237147676) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 981894677043822664) (lf 15235375299) (lf 15235375299)) (node (lf 13134604255219359170628) (lf 134702523793446) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391829) (lf 6493992585651732906004) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138823) (lf 1116978478555529244) (lf 8781623039076013375510) (lf 1138823)) (node (lf 101166882275464) (lf 900818886352879668) (lf 101166882275464) (lf 101166882275464)) (node (lf 99740291233317385788735498) (lf 126458870415456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317723713640) (lf 1130512371275055172) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 112710479093893) (lf 102263641948218) (lf 7453376409769309945894) (lf 112710479093893)) (node (lf 91882494649641645491191824) (lf 981886979388424246) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916739) (lf 1130484879725854732) (lf 14295916739) (lf 14295916739)) (node (lf 3113076) (lf 7305649318299359805448) (lf 3113076) (lf 3113076))) (node (node (lf 86871553228934) (lf 15436144742) (lf 7453376422963449479230) (lf 86871553228934)) (node (lf 1126004372998078618) (lf 954865382698156090) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909905947) (lf 1103492969447112726) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211569) (lf 6125012663782550487052) (lf 3211569) (lf 3211569))) (node (node (lf 15033680028) (lf 810742494550982700) (lf 15033680028) (lf 15033680028)) (node (lf 117111747289283) (lf 9150666034429723279432) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 134702523826218) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 1071957876316946452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 1116987274916986924) (lf 882806692369694746) (lf 1409392645)) (node (lf 26941055131685) (lf 102266661453876) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480331) (lf 1117019159479009382) (lf 15906480331) (lf 15906480331)) (node (lf 13651122103079349665842) (lf 138001997692998) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1302663) (lf 1080973871060746312) (lf 909828291207708714) (lf 1302663)) (node (lf 3557187619) (lf 954875276826345526) (lf 3557187619) (lf 3557187619)) (node (lf 1098997070630109380) (lf 1130512367516958732) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3482023) (lf 999900281473581064) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897477251082) (lf 6641602571436743295004) (lf 999906876395864132) (lf 85232590957989897477251082)) (node (lf 864796144299262110) (lf 109964048269376) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376087631) (lf 1130511268944838682) (lf 6376087631) (lf 6376087631)) (node (lf 3506491) (lf 7969759128750899150860) (lf 3506491) (lf 3506491))) (node (node (lf 12013887651) (lf 94565113970732) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 9150611993433217990732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071983720075411622) (lf 134702523875376) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3441003) (lf 7453223278585886048278) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 1116991671687872523) (lf 7453250307880231714852) (lf 73735)) (node (lf 1062946280693907596) (lf 9150503893848021368884) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695947) (lf 1103458883646619656) (lf 1695947) (lf 1695947)) (node (lf 9224480056518695862450) (lf 1130534363252768862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 116557561544788) (lf 1071957878195994672) (lf 12013707411)) (node (lf 101716973740181) (lf 14630469686) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288981) (lf 1130496974890811412) (lf 6510288981) (lf 6510288981)) (node (lf 3260687) (lf 8781541966586139164680) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 10469425180) (lf 8781650096957661364312) (lf 15944730714125)) (node (lf 106115624272048) (lf 1116998268758081600) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843423) (lf 1103486373316771876) (lf 1843423) (lf 1843423)) (node (lf 3342661) (lf 8191327223218675843084) (lf 3342661) (lf 3342661))) (node (node (lf 15369347237) (lf 9150485875051465343020) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 1008922871877861460) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196222757368004680) (lf 1103512762401538096) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375481) (lf 828759098526138390) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286727) (lf 85770967105564) (lf 882787997316579350) (lf 286727)) (node (lf 11208532105) (lf 9150611975841031946284) (lf 11208532105) (lf 11208532105)) (node (lf 14564270217) (lf 123159932829786) (lf 14564270217) (lf 14564270217)) (node (lf 110620845065368920025317422) (lf 1130512370872401982) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1663115) (lf 136348502523958) (lf 891813892429758502) (lf 1663115)) (node (lf 16040452267) (lf 8855464075059188760628) (lf 16040452267) (lf 16040452267)) (node (lf 123159128408264) (lf 1103490769484300296) (lf 123159128408264) (lf 123159128408264)) (node (lf 13872496543863466164312) (lf 7305586267904576503816) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117108525670533) (lf 1035953267681312868) (lf 1071965575314260038) (lf 117108525670533)) (node (lf 16711688377) (lf 8043645209526441345082) (lf 16711688377) (lf 16711688377)) (node (lf 123709622493385) (lf 1130494776001740822) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211559) (lf 666609717644263436) (lf 3211559) (lf 3211559))) (node (node (lf 1826975) (lf 123155772080156) (lf 1826975) (lf 1826975)) (node (lf 55531042021443) (lf 123158724870216) (lf 55531042021443) (lf 55531042021443)) (node (lf 125909316706469) (lf 1130511269750145062) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539285) (lf 8191102047635353419796) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204363) (lf 94567328563244) (lf 6272631660065350516762) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 1008905279020384308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 131956428636256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194349) (lf 1103503967650562116) (lf 16175194349) (lf 16175194349))) (node (node (lf 918820095354028164) (lf 12483354682) (lf 8781559997477323096102) (lf 918820095354028164)) (node (lf 132503030849709) (lf 1080966172666970166) (lf 132503030849709) (lf 132503030849709)) (node (lf 981901281160872082) (lf 1130493675819008012) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162371) (lf 7305658325498614562824) (lf 3162371) (lf 3162371))) (node (node (lf 5972877321) (lf 136348502524010) (lf 8781541996272953114686) (lf 5972877321)) (node (lf 1564735) (lf 981886980462428218) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 134700241584150) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391797) (lf 7010456379322219577356) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 8043591158634331406380) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 8265096220299510841420) (lf 125907840344261) (lf 125907840344261)) (node (lf 56631493189671) (lf 1103489672254357546) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490145) (lf 8191246162823429537812) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 837768496066019380) (lf 7305766421785276301338) (lf 4630814725)) (node (lf 1351106279510458404) (lf 105565196386356) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871693) (lf 136354877866086) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 1130522267282505802) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 1008918476045942860) (lf 7305766430581369323562) (lf 1695903)) (node (lf 12550840499) (lf 13690830902) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070629994644) (lf 1130525561656688652) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178761) (lf 7453340364479616499720) (lf 3178761) (lf 3178761))) (node (node (lf 120407194837147) (lf 774704904928591900) (lf 8781560015069509140550) (lf 120407194837147)) (node (lf 105565935485086) (lf 8855392024062220468288) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708908190) (lf 999883787524096026) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277119) (lf 7010555458514021908492) (lf 3277119) (lf 3277119))) (node (node (lf 29140078338083) (lf 7379535393577343860780) (lf 29140078338083) (lf 29140078338083)) (node (lf 6912811079) (lf 13691076684) (lf 6912811079) (lf 6912811079)) (node (lf 62129454243941) (lf 1103489672657010736) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309935) (lf 7010510428015306260502) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122439) (lf 12080021515) (lf 7969786163542802956324) (lf 1122439)) (node (lf 3288719403) (lf 8412670159695316156468) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 1103464381204840456) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 5534653800828964536328) (lf 958549) (lf 958549))) (node (node (lf 14161207443) (lf 14228185172) (lf 8191327243009885143088) (lf 14161207443)) (node (lf 1098979476296319124) (lf 15033172022) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288969) (lf 138001058529300) (lf 6510288969) (lf 6510288969)) (node (lf 3408153) (lf 972852293282758664) (lf 3408153) (lf 3408153))) (node (node (lf 156132597465100) (lf 105563585773596) (lf 156132597465100) (lf 156132597465100)) (node (lf 5033746499) (lf 136352327729216) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 1103492970386636836) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 6272568606372032331796) (lf 3293511) (lf 3293511))) (node (node (lf 99517413499013) (lf 112161729380396) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 8486529211176512684116) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076801067) (lf 108864000139334) (lf 61030076801067) (lf 61030076801067)) (node (lf 3506553) (lf 855785094336987158) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548883) (lf 918820095219302428) (lf 891795196571336726) (lf 548883)) (node (lf 12416589989) (lf 126455380754476) (lf 12416589989) (lf 12416589989)) (node (lf 58829174317131) (lf 126458467762266) (lf 58829174317131) (lf 58829174317131)) (node (lf 131957436235982) (lf 1103503967247908926) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 42333143932933) (lf 1138742) (lf 101166210678822) (lf 42333143932933)) (node (lf 8781505959783715651750) (lf 8855473082258443518004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131956429390024) (lf 1103500665089097736) (lf 131956429390024) (lf 131956429390024)) (node (lf 136905775325369) (lf 675614717875765256) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954848892909928580) (lf 1117018060974129252) (lf 1071975470918910040) (lf 954848892909928580)) (node (lf 34638576115739) (lf 900822187169611834) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117015867454554312) (lf 101165137043478) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162411) (lf 6272568601973985820684) (lf 3162411) (lf 3162411))) (node (node (lf 12819095703) (lf 1035913683316555804) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 9150611991234194735176) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 1103500667102363686) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490135) (lf 828759098391920660) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 981879286095626284) (lf 6272640667264605274138) (lf 1597587)) (node (lf 102815948431523) (lf 1080962874132054068) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982089117834) (lf 126459138850916) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958563) (lf 1103512763743715396) (lf 958563) (lf 958563))) (node (node (lf 385041) (lf 1116998270033264704) (lf 828759099868315690) (lf 385041)) (node (lf 12953460909) (lf 1026926274868150326) (lf 12953460909) (lf 12953460909)) (node (lf 12544308436063486623812) (lf 1103478675124649996) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3227907) (lf 6494019600652427411464) (lf 3227907) (lf 3227907))) (node (node (lf 153937533648904) (lf 1138794) (lf 972881980096708670) (lf 153937533648904)) (node (lf 34638576148527) (lf 125356808634426) (lf 34638576148527) (lf 34638576148527)) (node (lf 1126021967331868874) (lf 1130494776270176282) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522869) (lf 6272640659568023879692) (lf 3522869) (lf 3522869))) (node (node (lf 6644097059) (lf 8855247897879028072492) (lf 6644097059) (lf 6644097059)) (node (lf 125908377247941) (lf 116561923440716) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 1130514568553513002) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424613) (lf 1071938082557460500) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221568645) (lf 981883684142137396) (lf 972862188887408666) (lf 13221568645)) (node (lf 130304007577771) (lf 8265042163909842763828) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062962225558880396) (lf 136355548954736) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 1103512764146368586) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 1080976070084001868) (lf 855777394668585002) (lf 3288473613)) (node (lf 12550824083) (lf 116555346772022) (lf 12550824083) (lf 12550824083)) (node (lf 5973270551) (lf 1130534357749841932) (lf 5973270551) (lf 5973270551)) (node (lf 3326217) (lf 7305793433487435923464) (lf 3326217) (lf 3326217))) (node (node (lf 120409073901723) (lf 8412526031313100505116) (lf 999907975907491910) (lf 120409073901723)) (node (lf 175926223028272) (lf 119859653066816) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610177917086) (lf 1130534358689366042) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440961) (lf 972878683977744396) (lf 3440961) (lf 3440961))) (node (node (lf 10773348923200854310916) (lf 102266124582956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007486189767) (lf 8265123246295321624660) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243913) (lf 1103492971191943216) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457393) (lf 8191102048734865047574) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 109960223064118) (lf 1071957877390688292) (lf 1122313)) (node (lf 3154468903) (lf 9150539922645040398388) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 1130493675550572552) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 7305541231908302716936) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 119855827992666) (lf 999903583229689918) (lf 1220629)) (node (lf 34638307680279) (lf 15301640246) (lf 34638307680279) (lf 34638307680279)) (node (lf 729161) (lf 1130512368053829652) (lf 729161) (lf 729161)) (node (lf 3162395) (lf 5682263784414951669772) (lf 3162395) (lf 3162395))) (node (node (lf 10537312397) (lf 8412634117704157593628) (lf 10537312397) (lf 10537312397)) (node (lf 13356277955) (lf 9150503904843137646664) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 1130525563267301412) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 7453160227091591118868) (lf 3244363) (lf 3244363))) (node (node (lf 8412526040113556504708) (lf 954857686116761644) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 125358553464916) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630363545429098538) (lf 138002266783818) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375485) (lf 972878684648833046) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 1008892087766876188) (lf 909809595080851478) (lf 1138821)) (node (lf 828759099600830600) (lf 9150666019036560490540) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979607107) (lf 136354072559706) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317645164718) (lf 1071961172771455038) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000834017446539126980612) (lf 981886982677020730) (lf 7453340380972290916390) (lf 81000834017446539126980612)) (node (lf 62125695672337) (lf 12080463924) (lf 62125695672337) (lf 62125695672337)) (node (lf 745555) (lf 134699302060040) (lf 745555) (lf 745555)) (node (lf 1121531563521802424) (lf 8191047997842755108872) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954862087519248516) (lf 126453166194790) (lf 7305793463174249873470) (lf 954862087519248516)) (node (lf 1414162721943142426) (lf 9150503897146556252218) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136354476007624) (lf 1103489670912180246) (lf 136354476007624) (lf 136354476007624)) (node (lf 3309867) (lf 7453160222693544607756) (lf 3309867) (lf 3309867))) (node (node (lf 15100797085) (lf 10469851164) (lf 15100797085) (lf 15100797085)) (node (lf 97926681115941660810297348) (lf 126457259802696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616163) (lf 1103512761730449446) (lf 61029942616163) (lf 61029942616163)) (node (lf 3473755) (lf 891813891221798932) (lf 3473755) (lf 3473755)))) (node (node (node (lf 872488965) (lf 1035922481624170540) (lf 828755800259641370) (lf 872488965)) (node (lf 837765199746654346) (lf 8486340042399976734772) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 182524098199564) (lf 9150666049822886068324) (lf 182524098199564) (lf 182524098199564)) (node (lf 974899) (lf 1103500669249847366) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 1008916276754251848) (lf 7969786166841337839658) (lf 81605370723245044590002182)) (node (lf 1080969475564880044) (lf 1026930672914726966) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544308436063486509076) (lf 1130507969470382092) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3318163) (lf 855785093397463048) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 16643981319) (lf 1071961172301643838) (lf 50031738724379)) (node (lf 11732417495893667069982) (lf 12483117114) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9224371956382669815962) (lf 134702523695130) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522871) (lf 828755799320117260) (lf 3522871) (lf 3522871))) (node (node (lf 15235063971) (lf 981879282806997036) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 9150593979034708475980) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143297191) (lf 134701583761450) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309929) (lf 8191048005539336503318) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074183301) (lf 98965375500340) (lf 6494019616045590200356) (lf 11074183301)) (node (lf 130304007577741) (lf 109963242962996) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 16845832309) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 134704670769240) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 1008922871206674439) (lf 855785096081817648) (lf 1812111379)) (node (lf 1387172460461703188) (lf 1026940568519524406) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7986733079) (lf 1103472078591655956) (lf 7986733079) (lf 7986733079)) (node (lf 3293453) (lf 7453376393276635529224) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539944263818) (lf 954848888547098652) (lf 972888577166475338) (lf 8043618172539944263818)) (node (lf 106115691389105) (lf 125357211287616) (lf 106115691389105) (lf 106115691389105)) (node (lf 23623114846) (lf 1103478676735262756) (lf 23623114846) (lf 23623114846)) (node (lf 3547567) (lf 7453340366678639755276) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565667) (lf 105564659515436) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035937878814244998) (lf 9150566961834990714964) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738633) (lf 1103503966308384816) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424627) (lf 7305676347593705472022) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1138699) (lf 119855827861558) (lf 828755801064947750) (lf 1138699)) (node (lf 7449468967) (lf 981883681927544884) (lf 7449468967) (lf 7449468967)) (node (lf 16174932173) (lf 1130496974085505032) (lf 16174932173) (lf 16174932173)) (node (lf 991351) (lf 7305577260705321746440) (lf 991351) (lf 991351))) (node (node (lf 5704491029) (lf 14630871130) (lf 972885284000301124) (lf 5704491029)) (node (lf 65425170161687) (lf 15435874358) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510288981) (lf 1130522263658627092) (lf 6510288981) (lf 6510288981)) (node (lf 3293467) (lf 6493920523659648335884) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 954848890023739420) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 954873079279550536) (lf 13624729795) (lf 13624729795)) (node (lf 1035953273856082082) (lf 1130534359360454692) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440973) (lf 6272586620770541846548) (lf 3440973) (lf 3440973))) (node (node (lf 10847144912193109417990) (lf 8412697176895033917484) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119310502125765) (lf 126458065109076) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177901) (lf 134705074077790) (lf 16175177901) (lf 16175177901)) (node (lf 3473789) (lf 7305766419586253045782) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 155653) (lf 774704907143184412) (lf 8781505945485701529622) (lf 155653)) (node (lf 1035923583015338118) (lf 123156845821996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270277) (lf 131955623329876) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 138004682702958) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 126453166161974) (lf 828759099599880230) (lf 1155211)) (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (node (lf 16174915785) (lf 1130507969201946632) (lf 16174915785) (lf 16174915785)) (node (lf 16712130791) (lf 828744803935240200) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 1117015861950873696) (lf 972886383511928902) (lf 117108525670547)) (node (lf 12953526453) (lf 16643981366) (lf 12953526453) (lf 12953526453)) (node (lf 6510288969) (lf 1130488178931875862) (lf 6510288969) (lf 6510288969)) (node (lf 3195173) (lf 7453151215494289850380) (lf 3195173) (lf 3195173))) (node (node (lf 1302683) (lf 8412724189696705167388) (lf 1302683) (lf 1302683)) (node (lf 8338874188302428700867) (lf 8855419050058031251528) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604255219359170596) (lf 138001058676774) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3424597) (lf 828752501322055700) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 1116978477548142603) (lf 999881587628425238) (lf 1204359)) (node (lf 101166882259080) (lf 918833285130797108) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410416455883) (lf 1080987063388291168) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792662138928) (lf 1103492972534120516) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 112711552835717) (lf 102263910383674) (lf 7969885243834116915238) (lf 112711552835717)) (node (lf 11216124835161333678096) (lf 1008908577555300406) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916691) (lf 1130485979237498892) (lf 14295916691) (lf 14295916691)) (node (lf 2056429) (lf 8191093033839028895752) (lf 2056429) (lf 2056429))) (node (node (lf 10604437638) (lf 15435874315) (lf 7969885257028256448574) (lf 10604437638)) (node (lf 1126004372998013082) (lf 8855392020763685584954) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52232909840411) (lf 1130514567211335702) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244337) (lf 6272586616372495335436) (lf 3244337) (lf 3244337))) (node (node (lf 123158188507292) (lf 7379508371979579588652) (lf 123158188507292) (lf 123158188507292)) (node (lf 125907840311491) (lf 131954818023496) (lf 125907840311491) (lf 125907840311491)) (node (lf 65427989127207) (lf 138001058709546) (lf 65427989127207) (lf 65427989127207)) (node (lf 3375457) (lf 7305766418486741418004) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 11543863340) (lf 891813891624452122) (lf 2483134469)) (node (lf 26941055131661) (lf 7379562419573154644020) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980237) (lf 15435907174) (lf 13758980237) (lf 13758980237)) (node (lf 2023669) (lf 1103512763877933126) (lf 2023669) (lf 2023669))) (node (node (lf 1433735) (lf 1117002667811340360) (lf 972878685991010346) (lf 1433735)) (node (lf 3557187603) (lf 1035940071326974006) (lf 3557187603) (lf 3557187603)) (node (lf 1098997070630109332) (lf 1103492968776024076) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3514795) (lf 101164197412872) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 7527046286976412385308) (lf 1071964470836527172) (lf 85232590957989897410068490)) (node (lf 105565935583406) (lf 9150503900445091135552) (lf 105565935583406) (lf 105565935583406)) (node (lf 12913153249393756454942) (lf 1130512368456482842) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522875) (lf 8191120057635816423436) (lf 3522875) (lf 3522875))) (node (node (lf 15235113123) (lf 1080958476085542956) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 125358016593996) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108012517094375590) (lf 138001058758704) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457387) (lf 7969732112650693017622) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 1116991672963498036) (lf 7969759141945038684196) (lf 188423)) (node (lf 1062944631225090188) (lf 112162266251316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695943) (lf 1130480481410842632) (lf 1695943) (lf 1695943)) (node (lf 2007157) (lf 134706147213416) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1080980468130512980) (lf 7453340386469849055280) (lf 14161191059)) (node (lf 99517816152213) (lf 123152416636982) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 1103478675661520916) (lf 5973385289) (lf 5973385289)) (node (lf 3293455) (lf 8191264170624869285896) (lf 3293455) (lf 3293455))) (node (node (lf 156132597514260) (lf 9150422815860589019164) (lf 1071975465952804952) (lf 156132597514260)) (node (lf 1597507) (lf 12885770304) (lf 1597507) (lf 1597507)) (node (lf 1843417) (lf 1130507971080994852) (lf 1843417) (lf 1843417)) (node (lf 3162439) (lf 5682272796012252938260) (lf 3162439) (lf 3162439))) (node (node (lf 12148056197) (lf 109962706092076) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 8855446078252865290324) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860044872) (lf 1130534360165761072) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3408249) (lf 7305703369191469744150) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286731) (lf 85771235541020) (lf 7453376400973216923670) (lf 286731)) (node (lf 12416589991) (lf 125355869110316) (lf 12416589991) (lf 12416589991)) (node (lf 972888033719779464) (lf 125358956118106) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13503521126143398363182) (lf 1130514569895690302) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1155085) (lf 136348770959414) (lf 909828290939273254) (lf 1155085)) (node (lf 12819226791) (lf 9150611980239078457396) (lf 12819226791) (lf 12819226791)) (node (lf 131955221430472) (lf 1130512367248523272) (lf 131955221430472) (lf 131955221430472)) (node (lf 1693419988264583272) (lf 7453160220494521352200) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117110136348821) (lf 125353386131556) (lf 972888582535184458) (lf 117110136348821)) (node (lf 136352328261812) (lf 864793390150582330) (lf 136352328261812) (lf 136352328261812)) (node (lf 136904298930389) (lf 1130496975025029142) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227943) (lf 8781316788803793485836) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 1026906484061798428) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 8486529204579442917448) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497435301) (lf 1103490771497566246) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359063) (lf 6494019607249497178132) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 837764092583575559) (lf 6493992588950267789338) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1026919677798301748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927853687049044106) (lf 136354475212896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175194289) (lf 1130525565414785092) (lf 16175194289) (lf 16175194289))) (node (node (lf 918828891447050372) (lf 12483387450) (lf 972868785957175334) (lf 918828891447050372)) (node (lf 12953460911) (lf 1116994970222805046) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 1130494775330652172) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 7453232278088559411208) (lf 3187075) (lf 3187075))) (node (node (lf 5972860937) (lf 136348770959466) (lf 7969903271426765963326) (lf 5972860937)) (node (lf 35738356244535) (lf 119859250413626) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224209946) (lf 137998776467478) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424565) (lf 6272631652368769122316) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 8412526040109193527340) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 8486457149184428113996) (lf 125908377215173) (lf 125908377215173)) (node (lf 65428391780391) (lf 1130511270018580522) (lf 65428391780391) (lf 65428391780391)) (node (lf 3514795) (lf 891794097059708948) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 900818890580885556) (lf 8191210137324945391642) (lf 9463472261)) (node (lf 1351104630041640972) (lf 7527172400960118521908) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906480325) (lf 1117024657037197418) (lf 15906480325) (lf 15906480325)) (node (lf 2007219) (lf 1130525565817438282) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 1026932874287022156) (lf 7453340383171314171946) (lf 1695919)) (node (lf 12148170915) (lf 981901273039798326) (lf 12148170915) (lf 12148170915)) (node (lf 5973368903) (lf 134699570495500) (lf 5973368903) (lf 5973368903)) (node (lf 3211529) (lf 7969849198544423469064) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 9150359765465805717532) (lf 8191327255104513048646) (lf 102814874558611)) (node (lf 105015844126878) (lf 9150539929242110165056) (lf 105015844126878) (lf 105015844126878)) (node (lf 123160269373598) (lf 1130525562596212762) (lf 123160269373598) (lf 123160269373598)) (node (lf 3350935) (lf 7969786150348663422988) (lf 3350935) (lf 3350935))) (node (node (lf 29140078338053) (lf 8043618180232095678508) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 9150666036628746534988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 1130511270421233712) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342703) (lf 7305658333195195957270) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1237127) (lf 12080734260) (lf 792723701350400036) (lf 1237127)) (node (lf 3288719399) (lf 8486457135990288580660) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1130485978969063432) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 6051162634893771505672) (lf 958517) (lf 958517))) (node (node (lf 12013756563) (lf 14228217940) (lf 882809992917844030) (lf 12013756563)) (node (lf 1098977826827436180) (lf 1035953265466703926) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120967257) (lf 1130507970007253012) (lf 8120967257) (lf 8120967257)) (node (lf 3424537) (lf 999873891047030792) (lf 3424537) (lf 3424537))) (node (node (lf 10537361557) (lf 900805694495195164) (lf 10537361557) (lf 10537361557)) (node (lf 5570650179) (lf 8043699260418551283784) (lf 5570650179) (lf 5570650179)) (node (lf 7181492323) (lf 1130514568150859812) (lf 7181492323) (lf 7181492323)) (node (lf 3457353) (lf 828744804740546580) (lf 3457353) (lf 3457353))) (node (node (lf 125906229502117) (lf 8043735273822407524396) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 1026937270387376212) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 134703463465030) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539321) (lf 882806692101259286) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548899) (lf 954848891969896476) (lf 8781541974282720559126) (lf 548899)) (node (lf 11879620745) (lf 1080958476085968940) (lf 11879620745) (lf 11879620745)) (node (lf 50032947060803) (lf 1117012562409242714) (lf 50032947060803) (lf 50032947060803)) (node (lf 131957436235950) (lf 1130525565012131902) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 42334217805837) (lf 900822189115768890) (lf 1071957877524906022) (lf 42334217805837)) (node (lf 1450033) (lf 9150620987438333214772) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1130522262853320712) (lf 1728595) (lf 1728595)) (node (lf 136905708437720) (lf 8781325793804024987656) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 954862087519248530) (lf 1117018061242564708) (lf 122058139566174) (lf 954862087519248530)) (node (lf 34638576050203) (lf 9150485882748046737466) (lf 34638576050203) (lf 34638576050203)) (node (lf 123159866671304) (lf 134702523662358) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195179) (lf 6493929530858903093260) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 9150620974244193681436) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 125357748158536) (lf 55531042021381) (lf 55531042021381)) (node (lf 9003074083391570215076) (lf 1130525563401519142) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359067) (lf 7010555462912068419604) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 1008900883591462956) (lf 828753601236353050) (lf 1597603)) (node (lf 102816082649251) (lf 1116991671687888948) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 1080989262411546724) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 1130534361507938372) (lf 958547) (lf 958547))) (node (node (lf 647185) (lf 12886007872) (lf 7010555475006696325162) (lf 647185)) (node (lf 16174686381) (lf 12885426230) (lf 16174686381) (lf 16174686381)) (node (lf 12544308436063486623764) (lf 1130500272888872972) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3252619) (lf 7305676339897124077576) (lf 3252619) (lf 3252619))) (node (node (lf 153937533632520) (lf 1117024658043895920) (lf 8781623061066245931070) (lf 153937533632520)) (node (lf 34638576148511) (lf 1035930175990972474) (lf 34638576148511) (lf 34638576148511)) (node (lf 1126021967331868826) (lf 765696606900404250) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3359031) (lf 828753600296828940) (lf 3359031) (lf 3359031))) (node (node (lf 11208532131) (lf 9150395803058917769260) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 981896876067078220) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 1103500667370799146) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457381) (lf 6272586621870053474326) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 1008905281637974068) (lf 6272640672762163413028) (lf 10000375941)) (node (lf 95119232770189) (lf 8412616116499787612212) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 137998105485324) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 1130534361910591562) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 1117004866834595916) (lf 8781505956480817807402) (lf 3288473609)) (node (lf 837768498751226002) (lf 1080980466318344246) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6376022087) (lf 1103464382010146836) (lf 6376022087) (lf 6376022087)) (node (lf 3178765) (lf 7969876220142187741192) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 810733701947621404) (lf 8781650087062056714310) (lf 120409073868947)) (node (lf 21475369022) (lf 123158187999296) (lf 21475369022) (lf 21475369022)) (node (lf 1843297) (lf 1130494776941264932) (lf 1843297) (lf 1843297)) (node (lf 3473729) (lf 101164465848332) (lf 3473729) (lf 3473729))) (node (node (lf 11611185315) (lf 8043645201829859950636) (lf 11611185315) (lf 11611185315)) (node (lf 127007486173379) (lf 8486484175180238897236) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755017) (lf 1130514568956166192) (lf 66527500755017) (lf 66527500755017)) (node (lf 3482023) (lf 747680008495218710) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 112159514787894) (lf 7969849213937586257956) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 116560312827956) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 1103473177297993736) (lf 16040845519) (lf 16040845519)) (node (lf 2007221) (lf 8190984947447971807240) (lf 2007221) (lf 2007221))) (node (node (lf 29139004465171) (lf 119856096428122) (lf 104465953521726) (lf 29139004465171)) (node (lf 30239992635415) (lf 126450951569462) (lf 30239992635415) (lf 30239992635415)) (node (lf 991321) (lf 1103492969312894996) (lf 991321) (lf 991321)) (node (lf 3195163) (lf 6051198665889813790732) (lf 3195163) (lf 3195163))) (node (node (lf 86321998758028) (lf 918820093004709916) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624713411) (lf 112163608428616) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 134701181108260) (lf 15369789603) (lf 15369789603)) (node (lf 3260747) (lf 7969669061156398088212) (lf 3260747) (lf 3260747))) (node (node (lf 1368103) (lf 9150539918246993887276) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 1035944469642133588) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630361895557480490) (lf 134704671424600) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391869) (lf 999900282413105174) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 1026906486276390940) (lf 8781559988681230073878) (lf 1204357)) (node (lf 101166882275492) (lf 131952938975276) (lf 101166882275492) (lf 101166882275492)) (node (lf 99739700883462732043010058) (lf 1026943867457142880) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407076245678) (lf 1103512763341062206) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000834017453136398098442) (lf 1008908580441292858) (lf 8191210143922015158310) (lf 81000834017453136398098442)) (node (lf 62126769446929) (lf 9150666023434607001652) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107586627) (lf 137997836943368) (lf 6107586627) (lf 6107586627)) (node (lf 136905573990584) (lf 693629116385280008) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1237015) (lf 1080990363466727526) (lf 7969876249829001691198) (lf 1237015)) (node (lf 105015911276715) (lf 112162668904506) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454554312) (lf 1130511268676403222) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3457325) (lf 7969669056758351577100) (lf 3457325) (lf 3457325))) (node (node (lf 15101075615) (lf 9150666010240467468316) (lf 15101075615) (lf 15101075615)) (node (lf 112713432342723) (lf 1080973869248757832) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273482311) (lf 1130534359494672422) (lf 57731273482311) (lf 57731273482311)) (node (lf 3490139) (lf 972878684514615316) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 94565113888779) (lf 7010528444612839030810) (lf 1409359877)) (node (lf 837764100167843978) (lf 837768493851426868) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1495237412451287052) (lf 131956697071716) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811091) (lf 1103503967784779846) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 1026930675263766600) (lf 792726999885283370) (lf 1302667)) (node (lf 1466419) (lf 1035937872303685686) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1103489670241091596) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326211) (lf 891813890416492552) (lf 3326211) (lf 3326211))) (node (node (lf 50031738740763) (lf 16644104312) (lf 7969885260326791331908) (lf 50031738740763)) (node (lf 11732412989545260630046) (lf 9150666026733141884986) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1826911) (lf 138001058578458) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 7010528436916257636364) (lf 3359035) (lf 3359035))) (node (node (lf 11476983971) (lf 1008900880973873196) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 123158993305676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805189808295) (lf 138000118644778) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342697) (lf 6272631657866327261206) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221666949) (lf 1080962875676033076) (lf 828755800930730020) (lf 13221666949)) (node (lf 130303739076749) (lf 7822338320538517733428) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 138001460928574) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 1103512765085892696) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1008922873824018516) (lf 891813893100847152) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 1035947767908483126) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12618104422856315781142) (lf 1103473178103300116) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3162383) (lf 7969885227341442498568) (lf 3162383) (lf 3162383))) (node (node (lf 8043618171440365453450) (lf 1026906483658768412) (lf 8781650089261079969866) (lf 8043618171440365453450)) (node (lf 12953575609) (lf 1035933474525855808) (lf 12953575609) (lf 12953575609)) (node (lf 23623114840) (lf 1130500274499485732) (lf 23623114840) (lf 23623114840)) (node (lf 3359043) (lf 8191210129628363997196) (lf 3359043) (lf 3359043))) (node (node (lf 125906229436579) (lf 7822320301741961707564) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035941177416278150) (lf 119860995244116) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66528037642313) (lf 1130525564072607792) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506547) (lf 7453250300183650320406) (lf 3506547) (lf 3506547)))) (node (node (node (lf 106507) (lf 119856096297014) (lf 7010528451209908797478) (lf 106507)) (node (lf 7449600047) (lf 9150566944242804670516) (lf 7449600047) (lf 7449600047)) (node (lf 15101190345) (lf 1103478674856214536) (lf 15101190345) (lf 15101190345)) (node (lf 8121147447) (lf 7969660047360073564168) (lf 8121147447) (lf 8121147447))) (node (node (lf 3556941829) (lf 1026943869403299936) (lf 999906881764573252) (lf 3556941829)) (node (lf 65424633159703) (lf 136347495776310) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865737) (lf 1130525562193559572) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391773) (lf 828743704692031500) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 9150539909450900865052) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 9150539933640156676168) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1130496976098770982) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 6493947549655459119124) (lf 3457357) (lf 3457357))) (node (node (lf 88859811120685952352403462) (lf 9150566939844758159404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 1080980466318524500) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676941) (lf 138003608961118) (lf 15906676941) (lf 15906676941)) (node (lf 3506557) (lf 7453340372176197894166) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 286725) (lf 810733703893778460) (lf 7453367393773962166294) (lf 286725)) (node (lf 11879637157) (lf 8486529189186280128556) (lf 11879637157) (lf 11879637157)) (node (lf 13490495625) (lf 136353669906516) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929895) (lf 1103489673596534846) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1269899) (lf 9329000502) (lf 855785095410728998) (lf 1269899)) (node (lf 11745452199) (lf 8486529193584326639668) (lf 11745452199) (lf 11745452199)) (node (lf 16175079629) (lf 1103489669972656136) (lf 16175079629) (lf 16175079629)) (node (lf 16645021926) (lf 7010438362724686807048) (lf 16645021926) (lf 16645021926))) (node (node (lf 117110136283283) (lf 15033491552) (lf 999907981276201030) (lf 117110136283283)) (node (lf 136902151184565) (lf 7379562422871689527354) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120967257) (lf 1130493676490096662) (lf 8120967257) (lf 8120967257)) (node (lf 3227941) (lf 7969660049559096819724) (lf 3227941) (lf 3227941))) (node (node (lf 1302679) (lf 1008892085552283676) (lf 1302679) (lf 1302679)) (node (lf 1613893) (lf 119860189937736) (lf 1613893) (lf 1613893)) (node (lf 13134604253569890156580) (lf 1130507971215212582) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473749) (lf 6272640663966070390804) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335431) (lf 1116978478823964700) (lf 8781650060673777647638) (lf 1335431)) (node (lf 1400875) (lf 954862082686631988) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 15033253984) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317723713584) (lf 1130514570298343492) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 112711552966797) (lf 1080966174479351866) (lf 8191246172719034187814) (lf 112711552966797)) (node (lf 11216124835161333661712) (lf 1035930175722176566) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14698569923) (lf 1130488178260787212) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 6272640657369000624136) (lf 2007277) (lf 2007277))) (node (node (lf 1543675913) (lf 15436177510) (lf 8191246185913173721150) (lf 1543675913)) (node (lf 1126002723126591642) (lf 9150539925943575281722) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 50033349713947) (lf 1103500666028621846) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309873) (lf 6493947545257412608012) (lf 3309873) (lf 3309873))) (node (node (lf 15033958558) (lf 7527082324569524437036) (lf 15033958558) (lf 15033958558)) (node (lf 125908377182403) (lf 136352864600136) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 855777395541000234) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408225) (lf 8191210134026410508308) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 98965106638900) (lf 972878684917268506) (lf 4630618117)) (node (lf 24741897609229) (lf 8855301945472603127860) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 9150666050922397696102) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056437) (lf 1130534361642156102) (lf 2056437) (lf 2056437))) (node (node (lf 1695879) (lf 1117002668079775816) (lf 101166479114282) (lf 1695879)) (node (lf 3959873587) (lf 112157300195382) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 1130514566540247052) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3547567) (lf 1071957875511640072) (lf 3547567) (lf 3547567))) (node (node (lf 87421711769747) (lf 7822194192156302082076) (lf 7969903275824812474438) (lf 87421711769747)) (node (lf 105565935583390) (lf 112163071557696) (lf 105565935583390) (lf 105565935583390)) (node (lf 123710025195727) (lf 1130514567479771162) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211583) (lf 765688909446594572) (lf 3211583) (lf 3211583))) (node (node (lf 8338730055520019054755) (lf 1116987273641377836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 126457528238156) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 1103486374122078256) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506539) (lf 8191093041535610290198) (lf 3506539) (lf 3506539)))) (node (node (node (lf 319495) (lf 12080021511) (lf 765702103586127908) (lf 319495)) (node (lf 1062946280693858444) (lf 8043735278220454035508) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1827023) (lf 1103463281693196296) (lf 1827023) (lf 1827023)) (node (lf 991349) (lf 138004682096744) (lf 991349) (lf 991349))) (node (node (lf 10403111059) (lf 1117009264881107028) (lf 7969849220534656024624) (lf 10403111059)) (node (lf 101716973625493) (lf 1080987063388209206) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901717) (lf 1130500273425743892) (lf 8120901717) (lf 8120901717)) (node (lf 3326223) (lf 909801898499457032) (lf 3326223) (lf 3326223))) (node (node (lf 156132597514252) (lf 102265050841116) (lf 1071978764487688286) (lf 156132597514252)) (node (lf 4765294659) (lf 9150666030031676768320) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 1103489671851704356) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 6051207677487115059220) (lf 3211591) (lf 3211591))) (node (node (lf 15369412773) (lf 918828889097732140) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 9150593983432754987092) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860028488) (lf 138001461477438) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3424633) (lf 7453277321781414592534) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548875) (lf 837755301926486044) (lf 7969885235038023893014) (lf 548875)) (node (lf 11879637129) (lf 8855473077860397006892) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 8855473103149164445786) (lf 1663051) (lf 1663051)) (node (lf 132507192058063) (lf 1103500668712976446) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 24740957921293) (lf 1105974) (lf 972878685722574886) (lf 24740957921293)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (node (lf 131956429406412) (lf 1103492968507588616) (lf 131956429406412) (lf 131956429406412)) (node (lf 1693419988264583256) (lf 7969669054559328321544) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117110136283269) (lf 1080989263955099748) (lf 999917876880851032) (lf 117110136283269)) (node (lf 1531963) (lf 9150449853951027707962) (lf 1531963) (lf 1531963)) (node (lf 136903762026697) (lf 1103478675795738646) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309863) (lf 5682272791614206427148) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 9150611967044938924060) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 1026930673317609544) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820260036) (lf 1130512369261789222) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408215) (lf 828755799856988180) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 837764098019508268) (lf 828752501724708890) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 1035926877187260468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982156300426) (lf 8855473108646722584676) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175177905) (lf 134703328591940) (lf 16175177905) (lf 16175177905))) (node (node (lf 918828892453707914) (lf 1035933476740448320) (lf 999890383721447462) (lf 918828892453707914)) (node (lf 16174686383) (lf 12482723894) (lf 16174686383) (lf 16174686383)) (node (lf 46734814781461) (lf 1103475376589717516) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195139) (lf 8191102041038283653128) (lf 3195139) (lf 3195139))) (node (node (lf 153937533648916) (lf 1106026) (lf 909831585313407038) (lf 153937533648916)) (node (lf 35738356244511) (lf 123157785346106) (lf 35738356244511) (lf 35738356244511)) (node (lf 1558295504352788506) (lf 1130534358420930582) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473717) (lf 7969732107153134878732) (lf 3473717) (lf 3473717))) (node (node (lf 2885984291) (lf 8486313016404165951532) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 954875278302806092) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808136231) (lf 1103490771766001706) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 972858890352525332) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 954862086109429812) (lf 855768598575562778) (lf 10000343173)) (node (lf 97318390292645) (lf 7822320306140008218676) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758931085) (lf 16107044970) (lf 13758931085) (lf 13758931085)) (node (lf 2056439) (lf 134703731245130) (lf 2056439) (lf 2056439))) (node (node (lf 927837191354269830) (lf 112157300195339) (lf 7969849217236121141290) (lf 927837191354269830)) (node (lf 12148170899) (lf 1008922871206674486) (lf 12148170899) (lf 12148170899)) (node (lf 6376071239) (lf 137998105378828) (lf 6376071239) (lf 6376071239)) (node (lf 3227913) (lf 8191210127429340741640) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 94568469331996) (lf 972886378143219782) (lf 120407060603027)) (node (lf 1581121) (lf 116561118134336) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 134700510019610) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375425) (lf 792710507210866700) (lf 3375425) (lf 3375425))) (node (node (lf 55528894341157) (lf 837764095804915756) (lf 55528894341157) (lf 55528894341157)) (node (lf 113812943986883) (lf 131955086458956) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731273498697) (lf 1103490772168654896) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408241) (lf 7453232285785140805654) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1368199) (lf 102263641554998) (lf 972878685588357156) (lf 1368199)) (node (lf 4228259887) (lf 954862084163272756) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1130488177992351752) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 6272523563778688778248) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 1008926172627337306) (lf 891817192172601406) (lf 14161240211)) (node (lf 1098979476296204436) (lf 1080989262411497526) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 794713) (lf 1103489670777962516) (lf 794713) (lf 794713)) (node (lf 3490073) (lf 1071931485487693832) (lf 3490073) (lf 3490073))) (node (node (lf 10537361549) (lf 9150485866255372320796) (lf 10537361549) (lf 10537361549)) (node (lf 6644392003) (lf 8486421118188385828936) (lf 6644392003) (lf 6644392003)) (node (lf 7181459523) (lf 1103500666968145956) (lf 7181459523) (lf 7181459523)) (node (lf 3162443) (lf 7010438369321756573716) (lf 3162443) (lf 3162443))) (node (node (lf 125905692565637) (lf 8265096202707324796972) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745221) (lf 8855464092651374805076) (lf 57730333745221) (lf 57730333745221)) (node (lf 58830516477995) (lf 138001998348358) (lf 58830516477995) (lf 58830516477995)) (node (lf 3187075) (lf 891813891356016662) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848892238331932) (lf 7969903249436533407766) (lf 77978150488493595035746308)) (node (lf 12416491657) (lf 1116987273641803820) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 14630600794) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317645164718) (lf 134702925938750) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 80999653353768227677749252) (lf 954865384912748602) (lf 7231979452087373643814) (lf 80999653353768227677749252)) (node (lf 35737416605713) (lf 126455917625396) (lf 35737416605713) (lf 35737416605713)) (node (lf 696403) (lf 1103503963624030216) (lf 696403) (lf 696403)) (node (lf 136905708437688) (lf 828747002958528520) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 954862087049461892) (lf 15301927012) (lf 1071978769453793374) (lf 954862087049461892)) (node (lf 1414164371814629418) (lf 109963645616186) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136354476007636) (lf 138001058545686) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244331) (lf 828744804203675660) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 126454307012636) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 8855473093253559795784) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820014244) (lf 134701315325990) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391835) (lf 855785094202769428) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 1008900883859898412) (lf 7010510430214329516058) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 12080037940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 1117018059967381604) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 1103492972668338246) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 12886040640) (lf 7305703380186586021930) (lf 647199)) (node (lf 132504104607917) (lf 954873077803057206) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974708232082422267924) (lf 134702523580428) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3260675) (lf 8191120055436793167880) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1117024658312331376) (lf 999903577860980798) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 8855473085556978401338) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1126021967331803290) (lf 1130496975293464602) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3408183) (lf 7010510422517748121612) (lf 3408183) (lf 3408183))) (node (node (lf 11476967587) (lf 98967589650476) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 9150566957436944203852) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941383) (lf 1130522265135022122) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506533) (lf 828747003898052630) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 1008905281906409524) (lf 828753601907441700) (lf 11074117765)) (node (lf 130303739125901) (lf 900818888634728500) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 137999045009434) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 1103503968992739416) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 1117004867103031372) (lf 8781541985277836836906) (lf 1204243)) (node (lf 1482805) (lf 1117009263874179126) (lf 1482805) (lf 1482805)) (node (lf 6376022039) (lf 1130485979774369812) (lf 6376022039) (lf 6376022039)) (node (lf 3195149) (lf 8191237149027105013768) (lf 3195149) (lf 3195149))) (node (node (lf 6862900449933387776138) (lf 9150395794262824747036) (lf 1071965570348154950) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 1026926275271098432) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818520) (lf 1103475378200330276) (lf 193520556818520) (lf 193520556818520)) (node (lf 3506497) (lf 1071957875780075532) (lf 3506497) (lf 3506497))) (node (node (lf 12148056227) (lf 8412580083304722071596) (lf 12148056227) (lf 12148056227)) (node (lf 927851487757353094) (lf 981901274113589332) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66528037642341) (lf 1103500667773452336) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359091) (lf 6494019608349008805910) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13490004101) (lf 116557292929078) (lf 7969885242734605287460) (lf 13490004101)) (node (lf 7449468971) (lf 8265123228703135580212) (lf 7449468971) (lf 7449468971)) (node (lf 13893214409) (lf 1130494775062216712) (lf 13893214409) (lf 13893214409)) (node (lf 2023543) (lf 5534689829625983565832) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122323) (lf 1117012563684425818) (lf 1071961177267748926) (lf 46732801122323)) (node (lf 34638307581975) (lf 1080990361923141686) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 1130514567077117972) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 6124985642184786214924) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 112160655638556) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 8043735289215570313288) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 137999715991588) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 675621314945531924) (lf 3293515) (lf 3293515))) (node (node (lf 10846928735012479320070) (lf 116559775957036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532535098123534404) (lf 8855473099850629562452) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16175177957) (lf 138003206307928) (lf 16175177957) (lf 16175177957)) (node (lf 3416479) (lf 101165136936982) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 85771235967004) (lf 8191327228716233981974) (lf 1335429)) (node (lf 96768164659336) (lf 136350985551916) (lf 96768164659336) (lf 96768164659336)) (node (lf 99740291179273090748661770) (lf 9150612004428334268512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 1130534361105285182) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017453136196747268) (lf 1026922978950807610) (lf 855775195645329446) (lf 81000834017453136196747268)) (node (lf 11215908654132681342992) (lf 131953475846196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586579) (lf 1103512759717183496) (lf 6107586579) (lf 6107586579)) (node (lf 2056411) (lf 6272631650169745866760) (lf 2056411) (lf 2056411))) (node (node (lf 450583) (lf 1117019160485757030) (lf 8191237178713918963774) (lf 450583)) (node (lf 105015911211163) (lf 8043735281518988918842) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 1103490770423824406) (lf 1794139) (lf 1794139)) (node (lf 3522861) (lf 8191029985643268849676) (lf 3522861) (lf 3522861))) (node (node (lf 15101075613) (lf 131951865233436) (lf 15101075613) (lf 15101075613)) (node (lf 117111478853827) (lf 1117002666804592712) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273482279) (lf 1103478677137915946) (lf 57731273482279) (lf 57731273482279)) (node (lf 3539291) (lf 999900282278887444) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483101701) (lf 94567328989228) (lf 828759098794573850) (lf 2483101701)) (node (lf 837765199679471754) (lf 8855274923874838855732) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 182524098150412) (lf 136354743648356) (lf 182524098150412) (lf 182524098150412)) (node (lf 811059) (lf 1130525565549002822) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 1035937874518523976) (lf 8781442906086034505770) (lf 1433739)) (node (lf 3691421747) (lf 109958276907062) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 1130511268005314572) (lf 117112149942421) (lf 117112149942421)) (node (lf 3416479) (lf 909828288926007304) (lf 3416479) (lf 3416479))) (node (node (lf 85231410240267290920763402) (lf 16643981323) (lf 891820485338775620) (lf 85231410240267290920763402)) (node (lf 106115691405487) (lf 131953878499386) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510338139) (lf 1130507970409906202) (lf 6510338139) (lf 6510338139)) (node (lf 3391803) (lf 7305676342096147333132) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 1026915279751790636) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 8486529206778466173004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846534) (lf 1103512761998884906) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359083) (lf 6493992586751244533782) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221798021) (lf 1080962875944468532) (lf 7010528450110397169700) (lf 13221798021)) (node (lf 792728653582860428) (lf 8412634130898297126964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 138002266234954) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 134705073422430) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 1008922871206674443) (lf 972878686393663536) (lf 10134659219)) (node (lf 1387172460461588500) (lf 1080983764853276726) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12618104419557378146326) (lf 1130494775867523092) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3211535) (lf 8191246156226359771144) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539877081226) (lf 85769020948508) (lf 1071967769371410506) (lf 8043618172539877081226)) (node (lf 12953575601) (lf 126456722931776) (lf 12953575601) (lf 12953575601)) (node (lf 15101321433) (lf 134702523777060) (lf 15101321433) (lf 15101321433)) (node (lf 3178821) (lf 7969885229540465754124) (lf 3178821) (lf 3178821))) (node (node (lf 12148121765) (lf 8265042159511796252716) (lf 12148121765) (lf 12148121765)) (node (lf 1035941177349128326) (lf 8412724220483030745172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860044900) (lf 134701986414640) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3539315) (lf 7969759134248457289750) (lf 3539315) (lf 3539315)))) (node (node (node (lf 221195) (lf 123154631229494) (lf 7305676356389798494246) (lf 221195)) (node (lf 11879702699) (lf 119858847760436) (lf 11879702699) (lf 11879702699)) (node (lf 16174932169) (lf 1130500272620437512) (lf 16174932169) (lf 16174932169)) (node (lf 974951) (lf 8191020976244990836744) (lf 974951) (lf 974951))) (node (node (lf 5704687637) (lf 1026943869671735392) (lf 107764488405060) (lf 5704687637)) (node (lf 11437512784544503578662) (lf 868406) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973385289) (lf 134700107366420) (lf 5973385289) (lf 5973385289)) (node (lf 3440925) (lf 7010429357724455305228) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 116558702215196) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 116561655005256) (lf 15235342531) (lf 15235342531)) (node (lf 57731139264549) (lf 1103478676869480486) (lf 57731139264549) (lf 57731139264549)) (node (lf 3490125) (lf 7453178241490100633620) (lf 3490125) (lf 3490125))) (node (node (lf 11745419427) (lf 119858310889516) (lf 11745419427) (lf 11745419427)) (node (lf 14564270279) (lf 1117009263874359380) (lf 14564270279) (lf 14564270279)) (node (lf 15906676909) (lf 16443179112) (lf 15906676909) (lf 15906676909)) (node (lf 3539325) (lf 7969849206241004863510) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 548869) (lf 810733704162213916) (lf 8191237156723686408214) (lf 548869)) (node (lf 12416508069) (lf 1026915280154820652) (lf 12416508069) (lf 12416508069)) (node (lf 119310502109321) (lf 9150593986731289870426) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856929871) (lf 1130511271360757822) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1400971) (lf 131950724382774) (lf 882806693175001126) (lf 1400971)) (node (lf 12819226795) (lf 1026919678201331764) (lf 12819226795) (lf 12819226795)) (node (lf 16175079625) (lf 1130511267736879112) (lf 16175079625) (lf 16175079625)) (node (lf 2039929) (lf 7231799291609604079624) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 15033524320) (lf 108864000032838) (lf 99516339626117)) (node (lf 16711622837) (lf 7527136375461634375738) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 1103473178237517846) (lf 8120901705) (lf 8120901705)) (node (lf 3162407) (lf 8191020978444014092300) (lf 3162407) (lf 3162407))) (node (node (lf 1564831) (lf 9150593952646429409308) (lf 1564831) (lf 1564831)) (node (lf 55530236715075) (lf 9150593976835685220424) (lf 55530236715075) (lf 55530236715075)) (node (lf 13134604255219358924836) (lf 1103489671985922086) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3490133) (lf 828753600833699860) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 810742500255236140) (lf 1071939182069088278) (lf 1597575)) (node (lf 58827831877675) (lf 981883680853508148) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416439491) (lf 9150666047623862812768) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317723664432) (lf 1103500669115629636) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 774704907278172292) (lf 1116994971498381370) (lf 909818391173873702) (lf 774704907278172292)) (node (lf 11879702701) (lf 102261695397942) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 1103472078054785036) (lf 14698569875) (lf 14698569875)) (node (lf 16779215084) (lf 828753600028393480) (lf 16779215084) (lf 16779215084))) (node (node (lf 5972877333) (lf 131950724382826) (lf 891817186803892286) (lf 5972877333)) (node (lf 9224227823600260169882) (lf 116560715481146) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558297154224275530) (lf 1130525562327777302) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375413) (lf 828747003226963980) (lf 3375413) (lf 3375413))) (node (node (lf 15033958556) (lf 7822230229749414133804) (lf 15033958556) (lf 15033958556)) (node (lf 117111747322053) (lf 8043735291414593568844) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808365607) (lf 1130507971483648042) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440993) (lf 7969885233938512265236) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483200005) (lf 98965375074356) (lf 999900282681540634) (lf 2483200005)) (node (lf 26941055082509) (lf 9150449850652492824628) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 131956831289446) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1103500669518282826) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 13422878792) (lf 7231979454286396899370) (lf 1433759)) (node (lf 3691405331) (lf 1117004865827602486) (lf 3691405331) (lf 3691405331)) (node (lf 1098995421161226388) (lf 1103500665357533196) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3383707) (lf 7305766411889671651336) (lf 3383707) (lf 3383707))) (node (node (lf 102815008792731) (lf 8412490002516081475612) (lf 909835983359918150) (lf 102815008792731)) (node (lf 864796144299262110) (lf 8412670166292385923136) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123160269373646) (lf 1130522264061280282) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244351) (lf 8781415867995595816972) (lf 3244351) (lf 3244351))) (node (node (lf 1351717) (lf 11543167020) (lf 1351717) (lf 1351717)) (node (lf 4899528771) (lf 1117004865827848268) (lf 4899528771) (lf 4899528771)) (node (lf 9076870067985174806694) (lf 1130507971886301232) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 828753600967917590) (lf 3285391) (lf 3285391)))) (node (node (node (lf 581639) (lf 12080701492) (lf 8781415881189735350308) (lf 581639)) (node (lf 1433647) (lf 8265096207105371308084) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 1130484879457419272) (lf 1958095) (lf 1958095)) (node (lf 958565) (lf 5460866824533992112136) (lf 958565) (lf 958565))) (node (node (lf 12013723795) (lf 1117009265149542484) (lf 8191210149419573297200) (lf 12013723795)) (node (lf 1098979476296319140) (lf 1117015860944044086) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 729173) (lf 134702523645972) (lf 729173) (lf 729173)) (node (lf 3375385) (lf 8191327221019652587528) (lf 3375385) (lf 3375385))) (node (node (lf 1279038238836817932) (lf 9150449837458353291292) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033730115) (lf 131954281152576) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 1103490771363348516) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 6124994653782087483412) (lf 3227975) (lf 3227975))) (node (node (lf 15369281669) (lf 9150503889449974857772) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745223) (lf 123159530176596) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076801099) (lf 134703329247300) (lf 61030076801099) (lf 61030076801099)) (node (lf 3449251) (lf 7969786155846221561878) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 900805696441352220) (lf 8191246163922941165590) (lf 286739)) (node (lf 12416508041) (lf 9150620983040286703660) (lf 12416508041) (lf 12416508041)) (node (lf 50033081294923) (lf 9150621008329054142554) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192058031) (lf 1130522266477199422) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42333143965709) (lf 442379) (lf 999900283486847014) (lf 42333143965709)) (node (lf 16040583343) (lf 1035926877456089140) (lf 16040583343) (lf 16040583343)) (node (lf 131956429406408) (lf 1130514566271811592) (lf 131956429406408) (lf 131956429406408)) (node (lf 1693419988130267224) (lf 8191029983444245594120) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 810733704834072708) (lf 1080989264223535204) (lf 118759604682840) (lf 810733704834072708)) (node (lf 34638576115755) (lf 105565599039546) (lf 34638576115755) (lf 34638576115755)) (node (lf 136904298930377) (lf 1130500273559961622) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326247) (lf 6051207673089068548108) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 125354795368476) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 8855464086054305038408) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260004) (lf 1130514568285077542) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424599) (lf 7010528441314304147476) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 954857688331354156) (lf 7010501423015074758682) (lf 1335443)) (node (lf 102816082665643) (lf 98963160481844) (lf 102816082665643) (lf 102816082665643)) (node (lf 981896882577490058) (lf 9150621013826612281444) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507124990128) (lf 138001863475268) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7527046286980775231620) (lf 1116998269764829248) (lf 8781650069469870669862) (lf 7527046286980775231620)) (node (lf 132504104607919) (lf 900825483422728246) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972254741) (lf 1130496974353940492) (lf 48933972254741) (lf 48933972254741)) (node (lf 3219847) (lf 8781397851398063046664) (lf 3219847) (lf 3219847))) (node (node (lf 1261056275651919880) (lf 868363) (lf 8191327250706466537534) (lf 1261056275651919880)) (node (lf 35738356211759) (lf 9150611983537613340730) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 1130493676758532122) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506485) (lf 738667311682322444) (lf 3506485) (lf 3506485))) (node (node (lf 2886000675) (lf 810742498040643628) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 9150539935839179931724) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 1130512369530224682) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391845) (lf 999880488116797460) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 954862086377865268) (lf 891797395594592282) (lf 11074084997)) (node (lf 97318390292621) (lf 8043681235024925491252) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906480269) (lf 16643981418) (lf 15906480269) (lf 15906480269)) (node (lf 2023651) (lf 138002266128458) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 112159515033676) (lf 8191210146121038413866) (lf 1140957193)) (node (lf 12550824099) (lf 1026937269984591926) (lf 12550824099) (lf 12550824099)) (node (lf 6376071191) (lf 1103512759985618956) (lf 6376071191) (lf 6376071191)) (node (lf 3293449) (lf 8781505937789120135176) (lf 3293449) (lf 3293449))) (node (node (lf 120409073885339) (lf 7527082315773431414812) (lf 8781623065464292442182) (lf 120409073885339)) (node (lf 175926223028272) (lf 981890278997311552) (lf 175926223028272) (lf 175926223028272)) (node (lf 123160269275294) (lf 137999044902938) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408193) (lf 891813890684928012) (lf 3408193) (lf 3408193))) (node (node (lf 10773132750418740527108) (lf 9150422824656682041388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007083520195) (lf 136353133035596) (lf 127007083520195) (lf 127007083520195)) (node (lf 66528037642343) (lf 1130512369932877872) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441009) (lf 7969741119849947774998) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1630343) (lf 102263909990454) (lf 101166076461092) (lf 1630343)) (node (lf 7449485359) (lf 8855392017465150701620) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 1103472077786349576) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 6493884492663606050824) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 1026940570868416602) (lf 972881985465417790) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 1117018059967332406) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901705) (lf 1103490770289606676) (lf 8120901705) (lf 8120901705)) (node (lf 3522841) (lf 5534689831825006821388) (lf 3522841) (lf 3522841))) (node (node (lf 86322065875085) (lf 109961632350236) (lf 86322065875085) (lf 86322065875085)) (node (lf 97322144410151951708749891) (lf 918844282260521032) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504023779) (lf 1103503965503078436) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 7305586274501646270484) (lf 3195211) (lf 3195211))) (node (node (lf 125906229436549) (lf 8412670155297269645356) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166948361) (lf 9150611997831264501844) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098570) (lf 134703731900490) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3219847) (lf 909828289865531414) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 981870490002604060) (lf 8191264178321450680342) (lf 1106053)) (node (lf 12416589961) (lf 11543593004) (lf 12416589961) (lf 12416589961)) (node (lf 58829979639883) (lf 131956025983066) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957436039342) (lf 138001460822078) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 81000833945388945089052676) (lf 981886982408585274) (lf 7305766428382346068006) (lf 81000833945388945089052676)) (node (lf 62126769446957) (lf 1116991671688314932) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 1130525561388253192) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 7305604282303086018568) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7822230220957683957892) (lf 15301640203) (lf 130854232637544) (lf 7822230220957683957892)) (node (lf 1414164371814629402) (lf 918836585679126586) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354006204616) (lf 1130507970141470742) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260715) (lf 7305586270103599759372) (lf 3260715) (lf 3260715))) (node (node (lf 12953313437) (lf 1116978477548781596) (lf 12953313437) (lf 12953313437)) (node (lf 97926681079912863791333380) (lf 9150620998433449492552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 137999850209318) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 882806691967041556) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 1026915282369413164) (lf 6494019610548032061466) (lf 1089541)) (node (lf 783720904639398026) (lf 8412553066105004310580) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 182524098199620) (lf 15301689444) (lf 182524098199620) (lf 182524098199620)) (node (lf 974931) (lf 1130514570432561222) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 954873081225707592) (lf 7453277332776530870314) (lf 647215)) (node (lf 16174817457) (lf 981894675969933366) (lf 16174817457) (lf 16174817457)) (node (lf 12544308434414017740820) (lf 138001058463756) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293443) (lf 7305703361494888349704) (lf 3293443) (lf 3293443))) (node (node (lf 50029725442067) (lf 16107233392) (lf 8781650082664010203198) (lf 50029725442067)) (node (lf 11732417495893935505438) (lf 126456320278586) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1126020317460381850) (lf 1130500273828397082) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3506487) (lf 6494019602851450667020) (lf 3506487) (lf 3506487))) (node (node (lf 12013838499) (lf 900814488306368556) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 119860458373196) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 1130525563669954602) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539301) (lf 7010456384819777716246) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 1026919680415924276) (lf 7010510435711887654948) (lf 13221601413)) (node (lf 97318390243469) (lf 9150485879449511854132) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 138000118751274) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 1130525566756962392) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 13690830859) (lf 8191327239711350259754) (lf 1543675923)) (node (lf 1387172460461703204) (lf 14227767350) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6375923735) (lf 1130488178797658132) (lf 6375923735) (lf 6375923735)) (node (lf 3244301) (lf 882780300735184904) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 98966515908636) (lf 8191327257303536304202) (lf 8043492070650799079562)) (node (lf 21475369008) (lf 9150611986836148224064) (lf 21475369008) (lf 21475369008)) (node (lf 193520556818520) (lf 1130496975964553252) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522881) (lf 7305766414088694906892) (lf 3522881) (lf 3522881))) (node (node (lf 15369281699) (lf 864785693569187884) (lf 15369281699) (lf 15369281699)) (node (lf 8486430125394151096454) (lf 8855419056655101018196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227529) (lf 1130522265537675312) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391859) (lf 828755799991205910) (lf 3391859) (lf 3391859)))) (node (node (node (lf 109960357789828) (lf 116557561364534) (lf 6494019617145101828134) (lf 109960357789828)) (node (lf 4228243495) (lf 8412697181293080428596) (lf 4228243495) (lf 4228243495)) (node (lf 15101190349) (lf 1103475376321282056) (lf 15101190349) (lf 15101190349)) (node (lf 8121147495) (lf 828743704423596040) (lf 8121147495) (lf 8121147495))) (node (node (lf 3557007381) (lf 14630838362) (lf 909834889216999492) (lf 3557007381)) (node (lf 65425170161703) (lf 1117019159478976566) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769429) (lf 1103500665894404116) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 6272559594774731063308) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 8412670146501176623132) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 8265096218100487585864) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1103512761596231716) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 6051225691885624573972) (lf 3342667) (lf 3342667))) (node (node (lf 10847144907794593103878) (lf 8265123224305089069100) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512069) (lf 9150621005030519259220) (lf 13490512069) (lf 13490512069)) (node (lf 16175177933) (lf 122058139672670) (lf 16175177933) (lf 16175177933)) (node (lf 3441021) (lf 1071957876451164182) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597573) (lf 1080949681804935196) (lf 972859989864153110) (lf 1597573)) (node (lf 101166211170440) (lf 837768490630168628) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291233317385855918090) (lf 125359358771296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856913457) (lf 1103490773510832196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95118293049477) (lf 1035930177937129530) (lf 8781505954281794551846) (lf 95118293049477)) (node (lf 11216124826914795126800) (lf 136351522422836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698586323) (lf 1130534357481406472) (lf 14698586323) (lf 14698586323)) (node (lf 2056379) (lf 6493992579054663139336) (lf 2056379) (lf 2056379))) (node (node (lf 86871553228934) (lf 1117019160754192486) (lf 882809987549134910) (lf 86871553228934)) (node (lf 1126004372998078634) (lf 8412670162993851039802) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909905995) (lf 1130512368188047382) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178801) (lf 6051225687487578062860) (lf 3178801) (lf 3178801))) (node (node (lf 12886196380) (lf 136349911810076) (lf 12886196380) (lf 12886196380)) (node (lf 125907571876035) (lf 13422641224) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 1130500274902138922) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277151) (lf 101165002719252) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 1116987274648551468) (lf 7010555466210603302938) (lf 4630585349)) (node (lf 1417261) (lf 9150422829054728552500) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 1080990361923174502) (lf 13758980293) (lf 13758980293)) (node (lf 679987) (lf 134703462809670) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 109960223342664) (lf 891813892698193962) (lf 1695883)) (node (lf 3959857203) (lf 13422362678) (lf 3959857203) (lf 3959857203)) (node (lf 119311307415701) (lf 1103490769752735756) (lf 119311307415701) (lf 119311307415701)) (node (lf 3449251) (lf 972878683709308936) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 16644137080) (lf 972885278631592004) (lf 85232590831888008332066826)) (node (lf 106115691405471) (lf 136351925076026) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034719) (lf 1103489671180615706) (lf 53332690034719) (lf 53332690034719)) (node (lf 3440955) (lf 7453250294686092181516) (lf 3440955) (lf 3440955))) (node (node (lf 15235080355) (lf 1035922479140749356) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 1026932872340865100) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 1130534359763107882) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391851) (lf 7305649325995941199894) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7231862348606289805445) (lf 1116991672695062580) (lf 7305676355290286866468) (lf 7231862348606289805445)) (node (lf 1062946280693907620) (lf 918833287144243252) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449862223) (lf 138003608412254) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 138003608305758) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1008922874092453972) (lf 101166881767472) (lf 10403094675)) (node (lf 101716973740197) (lf 1117012562409111606) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 1103475377126588436) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 891787499989942280) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 1116978477548355612) (lf 999917871512141912) (lf 1286173)) (node (lf 12953526449) (lf 1080969471202246720) (lf 12953526449) (lf 12953526449)) (node (lf 15101321433) (lf 138001058660388) (lf 15101321433) (lf 15101321433)) (node (lf 3195205) (lf 8191264172823892541452) (lf 3195205) (lf 3195205))) (node (node (lf 11611185285) (lf 900814490588217388) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 8486511196778003169364) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 138000521297968) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3252619) (lf 8191120063133374562326) (lf 3252619) (lf 3252619)))) (node (node (node (lf 352267) (lf 125353386082358) (lf 7453250308979743342630) (lf 352267)) (node (lf 11879702695) (lf 1008905279691817012) (lf 11879702695) (lf 11879702695)) (node (lf 16175079631) (lf 134702523547656) (lf 16175079631) (lf 16175079631)) (node (lf 7986798647) (lf 5682272789415183171592) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 123154631311456) (lf 1071964475802632260) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 1117024657037197366) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901717) (lf 137998642249748) (lf 8120901717) (lf 8120901717)) (node (lf 3490077) (lf 7231790286609372577804) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 981870487788011548) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 8265123239698251857992) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1130500274633703462) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375445) (lf 6272631656766815633428) (lf 3375445) (lf 3375445))) (node (node (lf 15503515811) (lf 1008900881645305900) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 14227947604) (lf 13490512009) (lf 13490512009)) (node (lf 15906480301) (lf 16845832296) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 8191210135125922136086) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p39068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7a357d2c11a2a495406581870d3e0d0c357817702fe1a7469d92bb1bf51abe9609255050e02f434f8343069a061c97d924108b2020495b826f0d3a368c9568cb7250234ec06d91a31bf6148c35780d31902012c8dd84cf1be91abe0329287017208fc12086dd1abe1abc02a86f3014e057c09f52ff848232a297ec04d23914bee949923f1b054be634e817702fe34c46c992bba57649a297bcd8f0b5a38da97ac7ef0da948de91b829ea5e7167c6cb52f1a4a232aa977c5ad0b423902976c69d1a6235142d691d91a85462e32086a123161f5292cc64124b21eb2975d1c30b054ba602a80a6a5cf01fc03281af258608ac38492e58fde1c4a971c04b07fe01da94dd29b0e154b8603292c2a5bf11bc95752dda5a2089c62152db8d3e2cd461f51d39b1e323c96180d323a54b6605c809725af1b6c3f686d2a5ab0344123829ea5a7020c02580a6a5a31a7c59b52cf809601340b9525188c2494294bc45908ba38da355c7070e1a1aac35c86c90ed24a5a359c6b3259b1b7c05c52cb81721b6c36f86ab0d661b243b39297a52e01ca964c7df0ecd4b1e0d4823ca58b48fc6fd52c3835e07da960c191257f01ac091525181061a7492852bd82e2067a59ac22716694a2634f9288a57706742a652b98b42377a95bc69f06860d6c6e152b58d3a116422e92b39ba647646e752b18bd60da42918420a477021491d52af8d3a1542956c07f0486034400452aba3b238f2954c69d08be468c6db52a79a8647646a242a1854202e2952c095053a4a8e36a92a18fde1c8294fc089253b1184066529b8fbe1b7a150c6e305424a6635c8724a52f001c1e5400984de1a7414e92390e3e002403180670d56342c68f871123b208ac2f58d22a52b01f403f8d34a5270a2c92a5291830e0d2a947c08302e248d2946c7c70ded4a2e34f81bb0479499634f9264a5130a1c1a5528784d6019434f9239069a0d0a942c28b0695497692e8706a5071a7491c923324854a060b69268a4ff1fb4383527da4da49e293dc7ef0de549e6351869f04c20994043828724e949de1329275836a08f2939c46b0aa149c63f68762a4df1bcc3f786dca4db061c935c69f05020d741a352698d3e1a74933c08502b149961ac8342a4c71a7c0c3835b068d49860c6922aa4bf037408f525d8fda1b2292dc433083549663ff87d4a4af148c72991d909ae391292ac187249d494e34f9245810e4912928c4430859493e34f834aa49b1ae4386524b8ad217bc363c6c70f791efe3fa87bea4931c3405c86b90dc5491e34f8342a4771a7c34e923aa48b0a1c11c5243a3463982920ce03247f1a7c1ad8342a47b06bc0fa523b81ca057291cc29d246f02e438f87ed0db548d602980a6a4671a7422d8457246339148ec8e52a45f1a7c06080c306951f4631186c18d821f42916c1e523ad48ae34f869d245302140ae522788de15421a2c6550c9a16fa1a1c345018e0d0a912c69f051e186c06483468e7319c41d384c08d8b1b1439c5209a4121cea0dfc1bd037e1982911d2190aa948868098fcb0b42404290fc66d06121a5290ec66d0a1a1a4a346c4b30f0e1a34361c6c30fd1486e09c8162a3271f8c35ec6bd0fe6464a905c7e30e531fd439445598d42156490587f28d8f1b1c3f8c7f10d41486690187a4a42f19b434a52158d8e1d32909c7a90d861d541a952118d8e1d341a9520f86a60bfc906c74d0e671ffc39947838cd21afe3c186bf0fef1fdc350520b8fea1e92904c7ff0e4d470616c872b8d424704395520786a648163a792038d7a1fcc35052018cca1a328ffc11d05fd1f663ec86408dfb1bf48fec7e70f0547ee09986ed8d861bb28fcc77f0f271ffc3c951f78cda1a4a8fac77f0f171ffc3c551f38d3e0c8419182cf046d47c637e91ef8fce1caa157c2af019947b601780310af147ae0e18289046d47a634084ed023a136a8f3c6550c8e1a9a8f2c2870469478e1428236a3c3193c323850b0d25477e33484e3092a12c28eec01b00620eea0dbc1b7036a0c928edc321064a021c0da8287046d4766044846906f210c28ebc67306060b9a8eac0dd021d474e14f91d18e0e473e3f6871e864b1a7c19251cd819206828e5c06f07a947260348076a38f0b2417351c5817e031401a51c38d421ec48e0c7e70fed06e60db81b90cc146fe037846907a946f6172810ea37701a42048076a373038c25446998d061a628dbc185034146d6034840700ed1a6e287869aa36719b434d51b18ac246be232848ea35b1a7c59c51ab850618628d4cc8f0a46325a8d3c67303ca1652214c08906e610a28d2c4630a9701bc1fb837107ad151e2a580c90a8d468e0c491a18ac211942a6519f80d2118c1ff83d6a33b01a42028076885310fc2308428a337118c1ff83d4a3331a841a887f30fea1d3a8cbc1ef03b600d28b8c7f70d7e1cac3f986bd0fc645c28cac67b0a0a1a328c9c6650d41464632486a6a31f1054293918d8d421e4c8c5c7ff0fe146260dd8234a30f19943458583230b1f8c3d7c7f50f5d460e32b8649230317fc353517f882a14b28bec47b019945ee332867909e61a328bcc0ed02ad2f8e27584e517c545de332867b0d1945d625084a3006945ce33291718d1a18e416b516f852e189a8b6c2c506560c5284dd137224a16b484d516b83760a1410151698a7a12642935167852e0922344c6650d11) (ReplayFast.packedGroup 6 0x275c5ad81590dcd2d7e709871189ae38220acd32d16be48ec68b80631b8e1a7434f818302ba0564940802f0062037c0af8cb919d601ec0688041012a1b5436987ef0fda1b7438892e7047a032c13382890862387470584590172468c0bf8e12a5cf32e403d8dc71b4e09a411581af035a36146b182071bc94a2e6e3869d0d3e0d340c1815d02b24a0401780df02be32e4675807b01a2010404a86d50fde1c8414e826704d2473e11e8da696bf1a8c5098a1716be0d841818183250209948d68a9915fa0afc99246e796b634f43738a13869a284c8d646e7861e2d6c69e8a1713ae34dc13686a316be0d843738d35252a4c4c12f8d31042a06bc636822b01a624be38891cf05391b9e4eb8b5b1a7a2d7c1b083032516031c0618d3704da0c3c322869d0cae089414282891a62354403291ad125e2a6457e82bf06660bd418c8d030e76047c3ff91a301ba1b9c6a58cd708be03f491c8bff01a6130c26f813096bf1a7c5af528b96b634f44eb830f251634c498c92e6a5174cb494593138d46285c12f82071a754b9e18789d7265a2d6c989836106124b9a996c6a3010e020c130883ca633061468182f515f94b9e57e89d71a6e2d6c69e826d061e1a8c34f82f5142e24b46278d03023e00bc11e8d3504be4b9c0f08d4f0b9630da989d1ad16b6284c69e52c780ca1a7c91e81f5258e34d25afca1316152d6e98b925496ab1c2c0fa49d7861e49b48d689d72632284e57e832b16c5275e989829318b6385c8cc86550c8a0844351858f1426082c32689d716aa0acc1538b5f0b924adc5ad532b86a2485690a873a94270ac418482b71426281c2ea8a14a6274c4c98cc2b1142d4c4e5b191ad1bca0cac57e52b78b7e170c2388616861f0c3c8d64695857e0b5e33582d6861f0c3c34a92b7047e4c8c6d3923b1a2e379498c8241048a371c65c82172626320a994ce0b08b23872991c0850d3e4c8a98ccde5010a08fc34f8d63042a08446418dc7263232e41218da7036a08ea98cd23b1a2e4c4e98993189aaf06341a54695861e1a7c69e931725210c3e11f869f061e2bf4162832b126224b45b186951a6a08ec11c802f0376031c69882f5023e340a34ac931047e196434f869523ae2a646ab9323847608e401780c72455355e32286550d464c8c6ab430f861e2bf2993c3f1007e01ca187c30f047e191432a86a3065624c44968b63264e34ec1038211060634c469b8a9905ea090c6818ca5030a047c02a928f005e02ac66b81f101fa16341d88bfea64f191432c86550d4634bc8eb8a99264707342c78c36861f0c3c57e832b16c61a549918183044a0d7c940923f196609146ad532383064a0465b82451abd1a5634e80850c8a1964326869f038e4c940c1869502ba056462780df033a19941748c2526462a62992c1c7010a1a7434f83090606313c54c81830cca056416b819d0e6230943ac87eb23294c8e2829171a2e21a82990c7310eb21fac8bd531f8b96461a98ec1832637057406f9319824a33aa91dc18b24754c4e042869d0d3e037c0b7815aa56f4c5c34f818d26264adc1a35317851e4c5614086aea56f063434f92b705560d2a989c18d0d3e0a4c357828f06954c4669a85eb1a894c3e24b918aa35346a4636530d8d3a285c4fe89e909ae105471b530b8caa1934984c5c30c354c1e23380cca6070a4c35792ff851e49526bac45b08ae35d291ac0bb24694b8e97185c2a5f71fb4388523fa47e4bfc65752f98d3a36c48ec8daea5e31a742168cc1086600e404b52db8fbe1c2a950cd0b25f6338293cc0d301a2318a91fc2470486355a366c7df0d99474e34e8c8f23b2322a6bacd8f23b2363235cc69d09ae15446c946af8d724a4c3578d8f24824adc960869d23b2363422e8d090d3e0d0c0c39255069a032c14392f91af64ab49784a1b8e3e0a8a35cd2c124824adc137869f0d3a019450d922f0686495405e80cb050e35d48ec8431003e00c41b1837324c2474c68f8d1b1a1611742d692c30e1a1ae43b483cb07be0f9403b8c6aa3a71a748ec834d1b4637b469d845d02ee4ab49288cb69aeb286c3578df09437019491f86af24824adc13792930d4619543268a1b042a18bc2df8d751c9e187c2d09263050e36c496d91d29aeb1a748ec92ef1aea28449289278a4a71ffc39d4d758d3a476497792a1188e187c96882271b75286e91f86af256e4a4c92086a30caa193431785bf143635ac6ba92a10c3e168412f8d5725b6284250dc6550c8a1a8c2c7821d2606494c950825f1436187c3028dbb0482284250dc089143609041238daf195e36ec2d6804b185a02ac2bf84471b554a86044869f0d3a4c1a929c6a325ee494c50892a104bd4c0e034869d23b2393c929861f0b42286c61692790afe012c71283fb00ed494e11f824124a636c296ec563034948fe34f83430d5e4b0434f869d247e4b746918d0b01124c1a96ed23f0d5e4a4c920869f0d3a195432692dd011247642e393031af64c1e143823d006610c4982c0c906954c0e34e91d926060a1c6d785ad023a2bca981c69d23b2022434f834b019206542188033047a36bc980c4d71b6d4b769508db0a47f1abc1ad8df125260d6c92092b71b06193432a869d23b2171c1378ded0b5a4b749734cc18d3a02248ec842d08863302357d23f0d5d4bee0928c78a57712040d252a1850e4952943c7132542)) (q (ReplayFast.packedGroup 6 0x3424693807d05e64d541b58d0b047a00cc3b18d2d04f2274c38880d3019e4d5c68749d3819203042cb85ad07ba347a3b1c2a10306340c0c48d270176032434f80c706d6342c684823926aa0bcc03e817500c2186c30b85970d6e1c4413582b31a1d1c4692481f686d70a840c48d2726aa342417981831a0601f40ba80c9018e0184138836b1a5a186c30b859703ee1c343d086e301721ade069862b1a1d0dae1508d0904e2062469393550306340c34e836b1a461506291836d8bd630521b5c2f30306340c03e8175019202ec030869d23b210b42188d1f086600c400f836306e616b468d803f07ca0f2c3b187650ece1fb43f787df0eba1ab436f8395002a02e425580d9019e3354651817102210bce06380bb0d3e06a40d7823d1a150a8615082f306d615041b6433982ea0ce21b6c2f50d6e09dc0ba806106da06ac19c81f48a830a84179836b05ea1adc13b806101a6150438881891cc201f413b869f13a636dc584c3131559274e0ba80c9018e02ec34e869f047a08e4019823f086248e422c8e4a8e23018413b82f501a6150435b807d030605d406380bb1aea1c4422f935a8e231a7c941934d047e08e22a0c0c9018e186c30b85970c3a15040fc46b784ee060c0ba80c701764b1c19cc70b0fbe1d1c19c436d818e35d4189927506da0d7c559436d9b464cec6af436b83060dac69e82a1239e046c063818926320bcc030937d1bca316c1b68e1d0e224d4c06986b68e23032406386170c3602ec34e86550c9a1a7c2e191d91c16148c5848b4f056608e44e982271b4d0db60c18d3d00fa473c08d8175018e018434e827908be47449a9836d03ee1c343d086e301721c440678e0b1972148c9a28b4f248f17ac6d351d184f2018406980b90db61b7c3f687df0e3e1c2c15181f70c0a2d8a62dc1831a7a01f48e78175018e02ec030869f032e0d7c9a980d304d61adc70e845f247208fc11c8da7255a090465c92e91ac51ade13580c9018e186c30b85970c3a07dc2a0d1d105450dae063925485e7060c063854103120bcc92a8d3c85e7031c08d854126320d3415080c901761a7c923937d05e609ac138827926ba4d4a17dc3d707be01ca179d37d05f60bcc8e780db00c21adc0fb870d0f421c4470584570a460daa388c69d0e211ade06480c70b2e186c70e836d8b42385a1b5cc5b00fa05d403086e30d6e1be405c813f01a6057c9bc834f002a1d3c1b5836d0faf1fd43eb8640a6fb1a7426b8e0923b2382c2918ae0a6bb369c70e82390566185a98cd2551c2515061508183018e02ec351869f05ea4d742a0888f03124c640928cfb155a0c4c09c8db712c208f411c8171036a099298cc2f50d3e2ab403e8277018e02ec030869f062604e46db823d04724d140d4823f199207d40678039012a4c64386488f8312352a2a0ca1305ea4d7413b937d030605d406380bb00c2223c26784d70a82351c6a1938101721b7c3ef870b258d2d563ef8b54a7031a748ec81830192031c06980cf1a6e32949a2856307fa4c44247862b1aa14df69ae8d75027225840cc853d15d135d634f8aac8543060c063869d1a6249540c48d851b260a8458785231b1e476426b8d8c961f1a7434f935d06562caa150c1891b2635d406392551b0a060c698807d02ea032405d80610d3a1a7c9be8d9b0c2e18745878d7b047a08e4019823f0862363c291937f056a35fc069826d05414dfe34e8b50961f031c92a8d85030634c434f8313161e031c92a8d8504e603249be8d9b0c2e18740c48d931aea065c9bf8d7f06be360a9bfc1831a6201f40ba80bb00c2034c1508d53847e090c1208cab25d2354a9bec0c724aa36140c18d310d3e4df46bd8313023a2ab29bec1891b26031c92a8d8504f635d40c18d3100fa05d406480bb00c21a7434f823d047200cc11f84311b1e148c5a88d8306be35fc0699238a37b01648de433586260cd29bdc6cd0e454de605d8037007200fc65c93791c0d473e06380bb0d3e06a40d791cea6f3113405453779b7e4cec6bc53758c36378a9b9c07f01024da29b8c27304d2371a9b7c0c9018e115422c8e3d1cc24db62dc861a9aeb1a746ba536b84f636fa9b4c4d725f14d9e34e8e0b0e23476438853659af2081c70153638192031c06080bb00c21a748ec84311a3e00cc1b183730406346c2cb936187ca0f2a9afc45f24654a6e94d81f8a6bb1a74570535b81720ce437093598f8e1d229abd34519454d5634e845708b6348c8ec8d1ea6a7371c17a8d0e9aaf1a7c1408d56a6a31b8c11487198f421c6293ac69f1ab6367c0439274a69b4d346a8533b836a4cea9a7c0cb091d4d361898dbea69710c46e95349836a09829a3c27d1af54d16041869f049e08e296bd2d7017149be18980b924de04f29a1cd9f0626371a9a0c08725cd4cfe9898356a67b0e7c8cb533b8d3e021c126823aa56f195432692b6a6731b3436b5337862608a299ac4990a7a14a2999c53d183d4cc603f8228a65f183432a864d08c616f2996c6a30d3e0994131932584fa08f2973c69f25cd1cf63fa873ca6331e8436c53138fca1d42973c1bb050a08f2908c719002a1e8435b4ceb8d161fce35087e30fea1fca5adc62b0c2d1a36332849709fe1a32361c6c30f0d1e563fa87948e77484439d47e58fce1f924ebc6e301711e0669e923b1a2d1b9e3fa8780861f0afc16c4159861e) (q (ReplayFast.packedGroup 6 0x4d7473045e78bce384a17cc189030a061c00480cf01a60a849a08d7524224ac418992950d6e148c17c8ddaa52b135c6b8d25119911ade9ab8e4a85f30a849a08009019e06246ba818725620c4c0c2921101b61adc0588183252a0da42918e610bd60be41028d70a563384c65c8523263148469b29251194535d66db8caf0a46315e9288db08d6f06240c2800901a6032406386170d6e18ac26b8dda96bf18ac6598ddb24a235d226ac62b1b3d0be6030803d035a484411640098542060c06480c70d3a0be40048d4323b24db49a5400985f200240c182a126824a540ba80c9018e01845af8185030e06249aa92b101721b743f786f30e261dbc9b7936d0d3a4dbc8ec84d518ae4da406d814306264dae1b68e0a98af34b49b58e1c89ab1a7462b8da725f2342c6db8dbf09aa30529b7cd1f1b5e38249b5c0db0626050a9b4cd171a46106620c84209bdb1a7434f8d1b86262caa372c6e501712d7e17c800903060a849a0929502ea032406380610d3a06140c381891bbe4d5462c92b101721b843e3874916be37b48ec936126ca0c4c9b38e4b18ba14848d68d1b06754d9e189869f0a814d9669385231a454d867308523246137b61058deca6ab4d5413982751c124db470e5355a682369c6d7936d24ad4ac606480c70d3a2d6c9af8e3d26de4d6a918c69d2461377e34e8e091c2647642918e0a98b34be42918db685f3060c1509341252a05d40308b5f1bbe0be46a88d3526c209d405c42f9a562316417c52b198b2377c5af818305424d0494a817500c2046c0c893551b4e387413a80b90dba1fbc3b793652562382a9b2c18305424d0494a8ddf02ea018462c8b5f1c3a369c13a80b9019202ec34e843125520dcc70342f9830e179c17c536381721b6c3f686c900e54d865af8183019202ec34e934b08624aa41b98d40a58f10cc2164d1b8bd20bc262ccb5f1a364d2c34f92c706264d8462c81890a82392a9b0c313030a4d5a9aec4d71a594d5e34e869f1656148c9a6c4d71a454d2e150934103064b2e0ac93111aa110862f58420a58f0a849a0818503124ad69808d0aa4af09cc9b54d1b9bbe2d7c0c182a126824a540ba80c90176018434e842d087e346c6df8dab04f64aa405c4d1b9bbe060c1509341252a05d403082730172495c954818509ae346a954c6db0fda1b240309232a4af060c1509341252a377c0ba806104e602e436d87ed0d9206247159233807e0f940394ddf96be117422d8c59831239825afd2c70011284e2188db08bcf135c68b42f98312061c70940098542002417c92931b8d0be615080090192031c17c92b51bc64db46e7845b0312376a17cc2a1268200246cf81831a6e0c4c06480c70d3a1a7c17c8dcf23b2374c9b68de30a8317ac59c441984e60c4c00880130286106411642f983060a849a092950012367c139817500c202e436f87df0ece032405d869d1bbe0fac17c83cb06c60da49a542f98192031c2cb859f26e900260c182a126824a540ba80c9018e002430d86170b2e16e430e82f904da06140c485410bce272472f84d71a5527261f584d88bcf060c1509341252a09b40ba806101721b743f786f30192350c71e8daf1a3e0c4c06d8143246e148c1218cc11c6d150635182a12682060c06480bb0d3a1a7c2a08d431c7a36bc7208457062638dc2168cc124a210a4241824304c238841f889c88a831a8c15093410306032405d869d0d3e116c22a888f1b6e397c725831307d610b492884831992098412189c889b3018496542f98312002415080c9018e186c2dc8185030e2d7c68b400983060a849a0869d2526150417c82a126824a4c97484d9001211642f3400983060a849a0929525264ba40ba806101721b843e38749030a0be419b80091a160c4c681400983060a849a0929525264ba40ba806101721b843e3874905f20cdc36d87ed0e3e061426c86a30012368c103825f053a48fc092928f19c100260c182a126824a540ba831302b2089c00444d983060a849a0929502ea01846df81891cc248cc05c86db0fda1c7c9b2824105390be6150934125264ba40c1929502ea018434e935705f235449a68185031234b473080db246602e436e87ef0de6495c0a142f980c2060c150929326824ba49ab869d142613642f585e90bce0be44478d45030a476468184d71a85179e34e845f26b90be6189869f0d3a2cac0c182a126824a540ba806101721b7c37087df0f8e1d9c3a4833b0bce061417c849905e10be615093631a450bc617c82f12315179e06480bb0c8a1a7432a86a30d3e199c62c8c5d1662081c21684310746164a26cd29502ea34d462b92a9030a062405c8d0b1b6e1b743f786f326d2135606d85230bce050c18884d909aa462a9aec45d0312473a9add1d91c954d5e9a0869d0a83062469e8e1d1b4e384c0c28d170a824d9a94bd2971c8a115472953559c26064c68b533b8db602e298cd2511c154ba69b8826d1b4d0a860c282a0a58f03240638b5aa55b4a5469a92ab835e1c42953c69d08ae116c95352838d3a115c22d8e0b24eb47647045255856608e2924d24904f209ec6c252499b3609dc70e51d1a4a233428e7d2ab1c9535d62918dd285f71b2417d4c5b8b7e0f6a5a7c69d1b62148c60849d38b5a4b0a3b1c5ad26c10dae177918a85e717ac59442a183120a840c18175018e02ec030869f1a06) (ReplayFast.packedGroup 6 0x17a6230843089ab00e404c42fb85e64d7c03e817b0652492403080b90db61fb4369864d0d3a0bc48ec86550b8e022434f8c591af616b459b81391aea118401c92c7012d0bde044807d0d3a1a7c6df8239047a08fc01981b5085e35e42198443007a026466842f18a460bec660852305ee36c417d826701860bcc7298c5d0a424d7c0bd807d0012018434f8313167217a426a827f1ba6034c05c86e10f8e1d2419d82f11425135629182f71b620c4c17d8267018605ec0048d8f035e135417a8a1382464d9226ac06106762d543a342f785f6099c06180bd05e6148c9af817b00fa0024030828725ce09f47058d8f1ba6034c05c86dd0dc21fbc3e386f30e920bdc19d833705ea0d349b2819f023e057c06a813c85ef0bcc9af807d02f60bec13380610a4609f46e980d3017a4b9c6c78e53050e382c62e8521062206c42d08e4e836302e436f87df0e161c440fc81b105ee462a17dc52300121a7c17d84d5142636c434f8313115622a406644d585e6148c72982fb1b6209d49af817b00fa01842318e210172034c6e9926d1c160c4c26a84631c6e1a7c9978e4f0b3e2cda710c2f30a460bec6d880090d3e284c37187a10f92394c13a935f0626118c71b8e5309aa1874305859f1c9d135634f8b390caa193459e86050b7a2cda17dc2f30a46394c9af817b00fa388426a82fa9c43034c0678dd3268a3312660d3171c151ace2d585a723150bee030869f010e4b9c11e8d8f004a00cc0d481b504f235ac05c803d0db61c443f6859705f64bda26ac0c5017e0bcc2918e5326be05ec03e800900c21a7c973823d1b1e00bc0d4827901721b7c3ef870b03ea047c1a5936505ea382a179c07d0012018434e82f309aa1acc04491d908da0f542188e3d1b6e0dcc715803f07ca494466480cf1982099c141828d1bb6364c12181af045201cc6c4c6cd0e293306044846d0d3a3302359c4d505e601f40308e4b0d66099c141828d051e0a246ed8d931c2636dc06981af02f2362471e8e21082e46b2710c06101721c4436d85970fda46943648e2b264e397a6c4c4550e22169472f46b388ce135472582f300fa002434f86170c56376c94a8e5f1b6e1acc13480d30c36165c0308b811c7a4db46c981af25861c4438584170fbe1c541164b8181a611544e446b382f248421acc3591bf5168e004924e89ab01f40bd84d504ce0a0c146828f0b46377c6e38d852696385a2d1c4d505120a341418267019602f4290852302f60bcc03e869d0b4647642169251087e10c41b18e25256a1acc2418b811b1238841f88e409b130fac1f28e2e8d67018430885970d66363498c8dce8d67018422d86b31b114ad606980cf1965362603087670e160f2c1f292c31b113896291817b00fa01846ba92f91b56033c01c845b2569168e144828d0506099c065806118ba36c46e98d8f01a606bc98c860f1c9e4d2c71b91a51c4a00fc1f880730d921fb438392c303ea168c2ce836aa697034c22d85a513914c660d7869f0c22165c0fb870b0fbe2cf438a874704520a5c19b52b587ca4d8a392c3e509b11356291817b00fa0024030869f09aa119c30b861b0c3a18ac2cb92951c92382c6d88dd3068e034c134834d05461c8c39287df0f421c2c37192c30172363c22d936d1c6d392634e8e4897031a7c58a44d58a460bcc004869d08ce185c30d8597252a1354724800908ce185c315929517020334036806f26152e066e986a30d3e2e0226ac52302f601f497c8d7509aa36ec22d80cf04da272294ac69f010e08f40128b5e9703020c6628261048620b25afc08701990bce1798b8101860a3c5af8e129703002434f8b8124230d2c7094b818d3e0c4c5af8db7004a008411e42f3827204ec03e806105e62e041338283051e0a249588da72506371c067803904864b5c04a4b8188ce002434e8b811c930224660c431004e03325c0c2f30a46002434f8a138696382a179c5230d3a1a7c18982f3004a008401380c3018a08f45094b5f80120c4c6db8b11810e0a2498342f38a46002418982f318b2021c14483d51c6e179e23180cc87ab1a7c0438289047a00cc34e846d08610be62cb871085e70c4c2918139027601f400480610d3a0f1422d8467054236c46ba8089085a033c01c80cd0866025c13392d68543119c32a864d010e4b9c14493088013031c06481830012034c06782a11a6e32949288b5b26950a8600480cf01a60a8406480c70d3a1a7c0c3818905f233042f38b1107aa2d7c7098e4b1cc20c4c1794b5f8bce1a7434f8b2b07aa061c0c283131a2e2d7c2678e0e96bf061c06380c90542002406982f916220f541898e1d019e330470585eb197238242f3869d07fa158c5c08489089a381c1f88e1687ab032415082f90bce06240c2934101821a746d78d0b1b6e133c6da83fd170a0f541b88dab07e236ea588c61726da18ac6e745e78012033c06482f9198206240c292110bce392c58884cf1c912c4617c818901920a8400480cf030e377c66085e7198a38dc9a08c5906261a7c1fe8563162a12242268e2507e2393a2f3c2f90312031c06482a10012034c06785e726c24d0462c81871bbe0c4c0c292110a4617ac71e8b110252395a588c0090312033c66480c90d3e0ff42b18b110912113471583f11cbd179e5af861685f306240c3818505424d0434e869f05f24ad468d85e68d6f)))) (q (q (ReplayFast.packedGroup 6 0x150c5ad82fb16aa382403791d91c16316c066827d06d9316e34e8087248e23ca5aac2fb1b0a1e7e34e86550c9a0f145aa4543868e361403e806108c2118c2338e0b1c12492417d83690b5a02e436f87df0ece0f2c1f58e16868f026c004869d068e114c2a884530d3a150c9af8e6108ba11649ad8d708a87114c5ad434786d6026c004869d0d3e36ac1a38b2b11ee23e40668313268d0d1e0bc807d00c236ac5ad924901721b843e3879f01361a7434f83471a3601bc004854316be36da2a1c06f02f22d6c04d80090d3a195432688f90a86033413e8ddf07be316a6efc09b0d3a19345c283fd1b6a47dc2758c18868f026c004869d0caa19342e38d7116660d1a5adc28316b536ae23392491b56118c62f4dab81361a7432a864d078a171c6d58dcf9b364bcc6084dab81361a74599817900fa018405c834781361a7434f8d1b068d35e63b28d758fde1dba216c089085935c634e869f165623dc1898daf16bf09f45af4cc180c202e436d87ed0d9201cc002871086db0db46d34c5f819602fc04d869d0caa193434f8e450b8e2cac60a8c11062618146d79255182d31766c28b3305f5314e6bd82f719552d562e38b338b5a3042509ccb905ee369a2d1c28f0b45228632a864d04ce4c2244fc69d0ec702242184749a45e0332392c06d04fe0332371cdbf05ee3342292c6550c9a1492359c28d26d916ae2d5855085f3018417c45ab88de11cc72245a7a5ee4aaa292c2832611136634e91a289ab0024957409b86d6026a209c2bd0d6507ee03081fa86d700241acc69d23410d1e36f87df0e1636fc04392e71b360ca4924800900c21a7c9bb827d035608f40fa8025005e0bd408f8d2c866f09b413b8d7e85e70a2494a40b18d3a002405841378d3a02c6239855081370bcc04d80b1026e06c49628e1283f716b438841b183f601f40bc8313036107ee0678d708363398413a869d23b238f422e808900c202e436d87ed0da606c46ed925108c2148466441b18d3a47647308e3d08ba09d403080b90dbe1f7c38583371cc209d471e800900c21954326869f1b26171c0d785ad03f6227c17a81231a4d04de179809b1cc21a7405891d91c7a1174044807d1b6e4b9c6c982790b5a0d1c0d88e1302f204da1a3c09b1b6e02c40698b5504fa376a09bc1370d3a476426c8e3c826f1a748ec8e3d07ca10a471540b185e6026c730807d00121954326869f1c9604dc06980cf1bb6332493680831c260bdc6db85eb06262284058827f019a118c71e85bd1cbe167c59940b181a6376c0678cc905ee36dc0588e611b2606bc11687150fbe1c2c1a385a11cbd0d1e058806125850bde13e9344826f026c72581371c260bcc04d86af00121a7c1408359068d06c60049288826f0bcc04d8e61026e4d049b38db6826f0bcc04d8e6108b201f40bc806104f602e436e87ef0e26364c09b8db70bd60c4c0d7822c826f026c6c982f31cc2116403e817900c209ec05c8525026e376c0d8861f1cbd0bc6340918a8363021c13d80b90dbe1f7c3858c5f0d3e48dc11f823b03521c440fa85ab0b4e0daa09bc0870dba1fbc35686db0fda1b4c04d807d00c21a7c13e9345047208f4664823f035200e426a8095082604dc00a409b85e60bc404d82f703621b8c067929325611b8e04d82f305e20bdc0d882fb04ea02249af817b00fa018434e80b90db61fb436986e32526371c39292b08a43090c29046e385e20bdc19bc00904fe0c420d8c17b00fa0c4c509827f0362022434e8a13019610c41b9836304fe09cc11291d926be0184351869f01721d8c36f86e10dc61f7c3e387a10ece1d243e4833724a209844e88c5d0c16314c14b8dce98bb1a7c3518b390c0a18bc59e4c5380c2182c1e5829707ca372a509c06d0112002494e4763a6be09cc03080b90db61fb43698de301121a748e8872584861184290d2c709a90bde04d82f105e6148417b8725019e4ac414081b08e4b0bcc178809b0a420bdc044869d019610c41b9836304ce4d7c0bd807d00c202e436f87df0ece4c5417982fb00c2377c6c287631c0d0bde34e91d9044a0ca418982910c9a19542e3869f05ee2cdc59c8605055a2cf217bc64d0caa171c17b8d9a8a430bc4004831188c2392217bce450d3e2cdc2d28e648137002434f809b05ee4d049428da685ef0bcc04d82fb05e202249af817b00fa1a7417b83110196099c143827d0862377c6c28dc706e616b406987251c0d0c4617b82f10d3a022434f8a1285f7490470e42f78136369c2d182f31b7e35ec13c82f101121a74065843106e6389204dc2f101120bcc9af817b00fa018434e82f70196099c218837301364d0413f8c591b56367c01f83e501a64d8a04dc2f101121a7417b80cb086200cc133869f05f609f411d809b0363494495a409b847e0bcc326869d05e2476432a85c7011210c41b9842d0a424d7c0bd807d00c21a7c05c86db0fda1b2462e925101362ce459b8605167a121429e8b2c813701f403080b90db61fb436980890d3a10b421981390622026c9788cab18a616b40d84c5d80c239149198e3285f70bcc6df82fb019e35d217bc2f105e64d7c0bd807d00c21a745aa82f72682316492b80b908524aa46d54b558112002434f80cf1aea08f4012929c85ef0bcc19492490d3a0bc4044935f02f601f4030869f01721b6c3f686d305ee0bec509c23d0066) (q (ReplayFast.packedGroup 6 0x4404d9249019602fc004869d0d3e07ec91d815d005e037c3b7c23d16b50bde3268655078a171c3cf876e83f7114c06580bf000e056434f8d511a623514988808105ee08f465281a9019e07ea1a3c3471a3d2d6e003815916aa284c2f588a096ab01c49504b338bd6342a509cd2d13a7049468048a19a46049467a48979a4e049467d479f9b7e16b46bd476f9af6342c3a4c2f515f11b8e13b8d7a8b4716946a74543810a057401180cc8a43350c91d815d1a3e037c1a3c12519e10d1693886c88137119c5ad401182fa0604693923b1a95001e00480070022026c95a80830d5e02c614784670e91026e93680118162026c00380cf00221a741a28cb905f649449b543458d3e1a7404d8d1b0163026c00380d300221a7405892b51bc6367c04192e71afe0d1495c8c10868b001c06980b100224ad40418d9f25ce0d12058c0090136001c06780110caa193437184d9142602c4036934104fe36dc18891a108c639246dd85bd0b3e2d3a058c007019e314c00886e30012026c34e86550c9a02c43cf8d7100de305447c80cd055a49aa058c09b00221a7432a864d08c6171c5998c5e8023119c5ad800701a6002495a80830d3e1a7404d80111b8e0c4c44b80cd051a35fc550812326a5001e1a380070d5e168c003c00708a6002434e80b12506154470940b196aa02c2210c24313951066587937e8163001c058935f0362117422c84d90d3a473a0d8c69d248502c600380090362106497c8457016236da20cc45b09b236da0d8c45305e500461798d9e800f0d1c00386af0b46001e20c8347013601f4030869d19a2001c9a092e901721b743f786f30e261dbc0d885430a4237b417d8e0923b2382c62d85eb0842107c0088013086604fc115815f047e090c0568cb88a43150c0d88cd100fa018420c8347000e4d0497480b90dba1fbc3b786db0fda1b4c04d869d11420bec70e8e0b011249442308521197122865aa8543836210641a380072682026c34e86a31b7e18bc6dd861f182d06c6668807d08320d1c003934125d20a340d8854308ce186c35985971c12272470b4543851a01b404d80090d3a1a7c1898899260d06c6146934108ce186c35985971b5e27246dd400799a2026c03e80610d3a228492480b90dba1b7c3f787df0ede1c2c0d8800716aa38246c282fb23b2382c96184210b2e0d9c8d28e06800f06c4668807d00c2228492480b90db61fb436480071c1238cc0378345234a381c01f8d52800f22841a3809b0d46001c93a8d9a800f06c4668807d00c222849248419068e026c34e86a30a86021c4e98c5d0186032c2cb8007182a18143178c16800f106403e806101721b6c3f686c9246239140038d5380e60f7c1ed4543836222841a3809b00121a741488daf1c9201bc2a14c5d810e02e436d87ed0e3e1a7c38881a9161e08ec11f829c93a7021c20c869f24ad06c6668807d00c2228492480b90dbe1f7c38581b118ba0c4c6c289d305f5317604d8dde836319344508655078a171c04d869d0362317226ac23b047e48da0d8c09b1142193432a83c50b8e1a746e788a119a249240d8864d0caa0f142e3809b0d3a2ccc03e841909aa39849a58e64836322843268655078a171c668807d00c2492405c86dd0fde1dbc20c869f017e032c232846124ae36fc0d885ad169d2286668834700fa01844508d5326e202e436d87ed0d922d547048d85035e0be48d28e07264e385a6a9c4670012354c1798da69aa733444508467083201f4004806104da02e436d87ed0e3e493c97c8d7b24660f7c6a9861d054636ec1a683f325ba36d26a9c07d00c202e436e87ef0ede119c04d861105f2122c009925a99a313646d548a191420d1c9b88419013601f4030869d0d3e02e436e87ef0de61c4c6688d85062622640a18141001e057c6a9822899a31b7c3ef870b0db61fb438f846700c24b0c2cb85a50c2218741518b0f1c2d22861e2841908ce0a844508da702f248cc1f58dba88330d1c20c86af0b4610661a3809b00fa01846e38179245e378c13d80b90dba1fbc37987130ede46b46689285268210646cf52859bc6026c35192758c5e1a7460a86550c9a49ae60b8605248f16fc60851ad868e371c0bc922f0136491c9a091aca45f0d1c233809b00121a7434f82f3245d46b68d68d9ea4ab0c4c17a8aa099a31a74959400780fa018405c86dd0fde1dbc379809b006e001c0018039083604fc92a8cd10866057c11f80aea4af08e411f925580fa018404d8b0f2471493e00482f2a48f0f1432686550b8e1a746bf8b331bc546b603e8061068e4dc405c86dd0fde1bcc112809b00121a7434f9343112e050c06a80db235948ce03e806101721b7c3ef870b0dba1fbc37986db0fda1c7c364809b1af6369c66080730b2e000c0028611028607d430e832b054548be9a18b2aa423376c26b8d0ea3a31a7460b51ad8242343a8d0c69d0a8539267128ded1c67118c7044e2f88ce118c7224e2588c636ba710c0b91aea1b720d8c09b00fa39846db81b11c3a392a2a1c8f901990d1e1a3827f00121a7c1a585429c3b0da42104ddf8d3a1a7c5954dab82f205ec70945438a860d1c9a08da31bca2d5604d8dec8a87082c1a3436da53602e21a3c347001249aa1a3c09b0d3a0d1c1b6845316b64ca45aa927486db0d1c004869d06da4684709436d868e026c004869d02f6) (ReplayFast.packedGroup 6 0x2ca41a385eb05ea366a36fc3c50b561a742a885e88d7311bc2f6cded0bd3148c9b282f51b2516ae189869d0d3e2a8455385230bd616ac7304359800e0d642a1c54319050d66326809b0caa171c2d192cb257e1a7c18983591b1e348c72992f705ea2a921acc5a301364b2c1ac84d48b47026c96592bf0d3a369c6bd8d0b05ea168c1e292270b4f1a7462c8ae08b4719543268daf0b8e1e7c57c4543842e37922a0c0070d3a1a7c63a8c6b190646a492a45218556033228fc2ad01991356189869f0a8239842918dec86d719543268daf0b8e1e7c5a74311862209cc1388d8486231b8c6d342f998da085c69d42f38a4637ea177c523083107ee114800f035e050c6c785231b2506c695b86128013032c1a54007800e4c5c34f80090696001e00381b10f0234f434e869f010a4c720d8c1b103f601b434e91d90112001c004869f05de0bcc6a142ef8d3a0224004869f05de0bcc00380090d3a340c23084d70aa2352a177c00908c2227c018812083f71a740d88007001207ec939801083f71a740d891d90112001c004869f0a4207ec0d8869d0112002434f82ef05e7057401885e885df0cdc177840d000e01846a88d371a624bb422e80d308c2227c1b98d4107ca3304355800b03ed0bbe34e91d9000e0024030846d07aa227c01883732456350469b8d431a6234d401f83e501a601cc36487ed0e0e168c96141b185de06c49a083110d3a1a7c042800902ba037c91d88a105de06c49a083110d3a1a7c042800902ba037c91d800702b24d041a389d30bd6049467041b185e60bbc0fd800700121a74924836b247606c40be8011244e347a0d8c1fb05de0bcc924836b0d3a1a7c042800902ba037c91d88a105de49240fd82f306d6135417c845708b206c217cd3230d3a1a7c042800902ba037c668923b1426147c17c808100c202e436f87df0e161b6c3f6871f0da608fc0038159053e48e43028b0f0e2207e420a800503560bd404c8d0504a6328a28fcd0f024a339226ac69d0d3e0214004815d01be48ec65c8a1286d7001c0048d51062234dc6a28d431a62020422c836b25be00421b5c0d3010e001c0ac80610d3e02e436d86df0fda1f7c38f870b06d6340c17a836d03ea18140d484d486d7034c043800700121a7c1b5802f01ba08ec66b823f053a04ac1a692dd1a8d0dae004806f02410bce17782f326820dac188923b000e056462e8347260217ac35b4347966634b2179c00705e600442328cf085e707ec177924905e61a7434f80850012057406f802f24760d1c2a882ef249207ec179808524761a7434f800902ba00bc06f83470d720bbc0fd924905e648ec2d38cd1078a4a5c28f9211264608fc2a145a7810231722a1c3c50c9a19542e3806118b648e42d692d106560db228fc2f3010a48ec668869d0d3e00240ae802f01be0d1c1e2929700c2314c17b8c5f00fe169a1a3c69f01961dba179c3c5252e001c34e8d511a8a34c45ad85ad0102001c69b80d31392353a177c0070012119c2a182ef00da0a343598d43010a0332177c46719e2119c004869d0aa207ec23382ef010a48ec004869d0d3e057406f82f305f334240928cdc85e707ec233854305de021491d800919a21a7434f815d0046037c179828900620cdc5aa834707ba22840d7807f05f2115c44b42f380120332177c337000e002434e8d451a621544003800905e634d40d781590bda020469b80d318aa018434e869f0022352c953871101720be436f86110fbe18743859237247a089c33f82ef1656147c8c5454388ce002434e869f0ece02140ae80230a860a34066454388ce1d9c91d8cf103f6334434e869f010a00240ae80df0a860a2462988a099e3001c004869d0aa20042668c00925024ad2629c36908aa020419b80092476018405c86dd0dbe1fbc3ef86ad0e16314c66886b98d723422668c69d0d3e0214004815d01be035491d8061035e005401d8cd505ea48f2629c69d0d3e0214004815d01be48ec5aa476788ce07ec003869d1a6e351413680810ece0a3430d85971a9e2e045add1a300211d9e0fd80071a6e002434e8551000e34c4040826d0022352c9a58d4e8a870f149854431a6e24ba46cf41fb800e002434e869f03f634f43c08085263507ee04d800903f610c49a0827f0a862d6a218c1fb000e002434e869f0ece314c04491d90862350c018815c98a71d9c04d81fb0012314c2a1827d0d3a1a7c042800902ba037c91d8c5f114232e634e869f010a00240ae80df2476001c0ac85eb16a9317e34e869f010a00240ae80df2476284a629c0070012350c188806f16bd1d9e0fd80090d3a1544326809b0caa0f142e3924903f6001c00480610d3a0044629840d011210c4018836306e648ac6a08d5125da0f9422e83cb12461d9c3ef86df0172033c9288ca498a7026c0fd800702b20024629923b0a8609f417b8c5b0bd631769a68e4a98b748ec35b4c538c9a19541e285c7000e00246a88d31062216b4043827d124203322a1c69d0d3e150a188c007259507ee00381590012032c0fd934118a638bc71285eb0622118c71b4c538196031404d934116b61a7434f80bf0012057401782030caa19341e285bc96b7001c0ac80091aa20c4498841fb800e119406580bf0136002434e869f03f6314c91d815d005e037c11e831116b5314e2318d4283f7032c0048311000e))) (q (ReplayFast.packedGroup 6 0x1c63686450caa1a8c10a83351a5e18bc6a7858f1a82187c2bf8c3a802334f417d8d3b1a6234dc2338d4b254e00440038c6d00d20cdc32286550d46085419a8d2f1a9e163c6a0857f026e0a640688ca5009601dc11483ff018e4c2a14cc1ab00ca1c4491b859704820a8430d41379a6e119c351861d026e185c14d82990512097c4ea42fb9a6234dc6a592a71a7a00440038c6d00ca01a419b834d06c2085469784d5194a012c8dd80771a8e0ffc2668d4285430a2469a413780ca119c30b86110512165c956400385f21a740018e0b23460bec1508189026d0a8670985231bca001c64180690c8a1954351869f042a0cd470385930542358c6e3869d0d46369c12f824113f215fc70b433580a2467217dce130a460bec6e386a30c5e385c30f91d085df0a2430d42a1810e0a24150823d07fe007403b40038d3a468c00182f905de394c6e98d8f0caa193435184d885df0ce400182f905de0cd42108d930caa1934351862f0b7e1492210c6550c9a1a8c2104541800e31e48d48dec85df0bbc730433980060be432a864d0d460ce46c78dd31ca6136631785bf09b2393a19cc2f906c2000c32a864d0d460ce42a08d93084318bc2df84208a830ce419a86550c9a1a8c31785bf0842149672f84d98c3e1c7a26ac24701a248e2210c69d0a46474460a83598c0a304219cc0070c8a1a7432a864d0d46327c6cd8e61042a148c31785bf0b1e39941ac82f51a5a061419c435995b62b742e48ad88673001c64f806902450cd66ed85231bc635fc34e86550c9a4ae4923429580ca07da0fdc0870d461a7c93b823880071a7c0018087051208f4012930705f2000c04382890d3e08f40d48033004a0cdc32a864d0192186c2cb81fb031206140038c75235231ac0328b0f03ee0bd419c41fba336170a001c00303f6363c6d8818509aa348a0fdc0030192031c30d80c105f219543268185031207ec14a92e30a810a560c481850b2e0cdc6bd8db71a16019429182f5161e0ce40fc41fb85f207ec21086da83f71a8c13080070d3a31e46cf8d7b1b6e342c29182f506b226e410a923e80070be434e80031b620c4c14a91a3000e323c02583131b1e0cdc0bc81fb0fde1d1419a822988ce01a403b822903490cd60038c8f00d205e41a6833505ea048c69141fb800e323c03e86f30e2607ec11f92d3251e057c2928cf4852b36c46e986a30d3e0984662824313a108a632a864d07fe121c2d5400385f21a7432a864d0d46119c8d180030db61084041822900d2012c14a86b906b10a5602586db06261a748d1833702f201f4351869f0a46364c03284d90fde1b743a285a7017217a437082950d6e37ea370c06906261a7c5858415160e4aec03b45e980d21a748d1833702f20d3419a81230bd1169e02591bb0d3a468c72b86450d3e195c22a8417081e38f458b83ff089a4bf471584c719f612bc59044d980fa1bcc38985a703f508a634e91a305f20cdc0038c750a8246a40d78359083201ac041831302f201f400386450caa1a8c08f802f003603540a186f70f8e1c5c114823f048202ac638844d060616340f8442186260be419b817900fa1a74351869f04c2108426c824301a2272c41589cd0a46105c6c980b9035e4d42210c0070d3a1a7c8d4842118c51b6e189869d2346001c351869f0cae31f46ed80690a460d6444c821504be356c4e582451966012c055928f00ee46748dd873919ca372c6eb84af1639000e34e91a308ce0cdc0bc80070caa19343518c791b3e35ec6db806900ca115c29183590006020c02586b980ee08541ff825f0b8602ac24186108007001c63c80690d3a468c6db807d195e034405c86db0dba1fb43f786d30de6000c0d085631b6a133c2668d0b1b5e0484018919a8007034403e815f027e0854001923f01291ade4e8821504bd17b637080b88b57170c30845a7847e4b4c947815f19f6149606c813c89b31a8c130869d0d3e32cc6648523139648fc10a835986c2106217cc0070d3e0be405d80c706b231b404d92cb047a007444781852376340c2678d4686d70acc245435986d60d640038c8f042e37c21acc2f90312193426c809b06b20f1417c80c70176195434f8525047a00cc2d385bf233d169e003869d18ea31ac8d482f515c114962d383130bda14922d3cd7b1a160bd42d345258d3a1a7c5538aa10bd64d8226ac2f50d3e2c221acc35906d7001c2a143598c9a0be406485250caa171c1ac8d8f1ca64bdc0c2836a86b30be40c484d905f2032429280c701761a7c26a83590d6e08e226cc18505f10dae3a48d2286b30dac6db42f986b2001c17c43598d3e0d64043827d047a00942f386b91c1216ac68b84d709b2384a35cc69f06b2021c13e823d004a179c35c471f8b42311a371c6e315fa181458046b98d3e0d64043827d047a009436f86b88e0f12648c746e38d3a2b6c579841515851ae632685ab013619542e386b91b1e348c72992f70e911ae634f8359010e09f411c809b0b561ade35b85e90d711ade32686550b8e1a7435b8d9b1b1a364c6cb85230b3e2b6a35bc69d0dc62b6c97786b71c891b8e2918e6125de2be236fc465019916ae34f8359010e09f42d5823c8d730ac420c45ab805e009408f45a3a5ae02621acc007257e026c96585a306b2150c34f83130b56363c69182f5155916ae18983c50d3a1a7c2d586b90dbe) (q (ReplayFast.packedGroup 6 0x18403945858cce161209ec07d0279026603d8098845701fc115413f80fa04fa0a1c07d02850f2e03383ca812b01ec04a441d810210720a0c07d028107e603281f88837020420d441f8102107a04bc07b012d0b6e33582da85b319ac16c42dd8cd60b7225ac669096912e633484b8896f19a425b44b38cd212ca116c07f04591a2e332868a8d1f199434744b18cd212c22c3c6670b0d160633385808b07199c2c147b18fce1f623c7c7e70f1d1bae3f386ea8f571f9c3d846fb8fea1bea358c7df0d611c163ef87048edb1fb499d46a98fda1aa23acc7ed0ed91d5e3ac87568e871d643a147318eb21cc238ec7590e391c063ac87008ddf1d6437747a98f561ea23cdc7ab0f351e463d587908f0f1eac3c3477d8f561df237fc7ab0dfd1e863e987c28ef71f4c3bd476b8fa61daa3cfc7d30f651aee3ff86ba86df1ffc1b747818ffe1ef23a5c74b0f951dde3a587ba8ec31d2c3b0476f8f421f223b3c7a10f711ab63f786ac8ebf1fbc3af47038fde1c0a350c7fd0d411d6e3fd86a08e931fe435046418fba190238fc7db0c811aee3ea864086df1d6c1b740158d76005235ac6b500291ac635880148d5b1ab400a46a98d520052187c66b061d1c6e04391ea8e2f021c8f14713810e479234cc66d0d3102be04180ae8157020c055458f8cde163a175c67305d510ae044842a885f0224217420380da080a11ec087047908d60438234846f021c11b4239810e08e2386c087231108ee043823a86431a7c19044c38ce2130a299c69d0a6514d634e85348a6f1a7429b45318d3a14c21ebc06f07ad02a604180a8814f020c05340ad810602b2090c06b02411636337858c8b2b19bc2ca45918cde16422c9c66f0b25132633884c8898b19c426244c18ce21302263c671098d0ba633982e885db19cc17642e78ce60b9a34bc66d0d2d0c9e34f832686471a7c191431f8d3e0c7a385c08522f1055e042815682ab02140aa415b810a056a29cc69d0a710f6603783d887b701bc1ed4137881a04da26ac08709a91bde00391d28de71a0c8fb46f18ce6471a371c379237d1b8602891b48dbb01b48b546db800e325a36cc00719251b560038c8e8d73001c64546b7800e321a359c00718f91a4e0038c6a8bd3001c63345ab800e320a2d3c00719350d1e0b883468a870a3c9834541925e08aa292c5fb0d4d1366035925e8863037408f44198fa61c6a1eec44f0d4d0d6635385fb060607c21a3c08301524604053411f80d6047a19bc5ff04bd048e035818502450c468c6916885f3158c0d342f38ac6123a150c1890abe0682114c06f07b907de1fe848e83eb157c0d8c1890a9d05668e6854e826f000c6ab869d026e305409b81b102b104de00192651a76000c140869f069603241a1869d0caa19340d882b70c2e04da0d8c00305021a7c1a5819524ca0bca0aec74b0eed04de2df924106b2474205cc6d300ef1fb4378400380ee37c400180771bc9000e001818324d205ac9408081026a48ec03b815903620d8405c8419082e105409b934108623454031817d02ba082491f8d5f19d232dc02380d10b4505760d880771b8504de0018135247601dc0ac81b106c202e40c192810d4608a4150833508a101de0d880032476001c03b8c8f1c16374c691820f042a0cdc0318d8f1ad60bd40d581f50e1a1e8436c8183250249a4662815f013b01ec06882470086025203bc13502b248ec04286450d3a1964351869f01020be4034820f042a04dc0c1928124d20574132815f02d6006c99182eb00ee0c440fb809d247e0d1c1a6819d2516020434e817d09b248e42298457082e15346c982f51371136632a86450d46163c0688cab199a32a417a8335137a15fc65e43478c8a19340d2830b0a1e1a4a04ec3110d46099409b80810d3a35fc6728cb31ab6367c9a98047048a06ac0fa89b90e1a10543d086d9013907de09b8d091a1e34ac6828ca319aa48fc0d580d10082025436b86d50fbe1fbc382870b0e4207440fb85c9053d0be60038c83017302040c1926902d6057c940923b000e1a7463e8c6b24f2318c633826d00c605f402082f9012a1b543f786dd0172115c8d18c9685f3001c11f8243264631e20d8c0070362082c1068c8085ef00c41e041b18006001c2a180850d3a1a7c0c1815d005e1354018801b24d205ac940813502b248ec32286550c9a1a8c32b83470842084c996858f0362026c2df91a32376467c26182f709b2114417c8d23198a35ac725824526191366018801b080a0efa0d8d23b026a05640c180850d3a1a7c0ae802f09aa0d1c21082290036008c15582b7019a06c495b80771be211d43718e02868f085c1a344d58d3e4c92150c2a1083108a61148d148843001c6404347800e323c63c85eb0136327a19cc0690c8a195c03b8335022a102426042f785ee36ba17cc419068e105456482f51af617ac6cd42a1882a2b22114c2f51b0504de03180651a11000e0038003026e31b41078d3a826f000c003813700064d0434e86a304520a8417c820f0412097c6f891a306261a7434f8dc31bf6148c4e582411abd0be6001934105f10bee036811f830a047a17cc69d23461502150c0032682001c63c820f1b4508a6001820d04510a6e0c280cc853300cc1e04229800e082c64041379906083c6f2401188e21aca001c69d2346000c6a2808105f2004469d8d511a6e) (ReplayFast.packedGroup 6 0x23e04788251ef20ccc420835f0106021c0428f1f1256089c7918247206d3c7e0418087010a3c7c814824320553de6181886311160b140e382110d2a1c9c929819d06323de4420822712553de6041808704c217e49084801893e14da199c083010e0d7c12e408f811e0ccc0af80830052006404380850606043c43180f71de23ddc1228f788667057c04180290032021c04282110606043c43180f71de23dec1218f78811f222c162884124820cc4199808e882312648bf408f9082020c043923f1082057c400834d0112020c03c80290032021c042821103ba098408788630bfe03dc49588d51de23df47bd808f082248e2920c083010e0c5c39f91ef056209740e386950606218a91fc2b104b934ce3a486c10c41284e0438085063234cc5095211817e48442ff848ca423020c0439210a47b17e413047d18fa21d2291bc7490f3e1602919c891065622d2918c03919531154654522f8d8e17c2913c7490d821892908c2b104c1483e2b485d50b051cf639e8734a3d719cc35351e58fd245da38ac2bf23810bfe38a82fea3c721dc27b887ca3b7021c042904521860c4c87751d38cf60b14195920ea3a30cac90351cf805202ec09051c789ee39828dfc6c10e9146d635f84b099eb199467a51ad80ae02aa8d4c66b24050c5611387f124a60c520e0c1c1038619828d0c55f0a9d467e13b81812599467612780aaa337061c066518d831203328c4c4bf0ac6144a8c2c47107b508d613e824d036a08d2020cf5300823e7a8bcc04f23912e562ec85d517292e3e2e785d30b962e3a855d163215616b48a6516b892e14a2825c5d50b0e46143454fb98ad216127dbce33019a02141924e658cca39863f991769cbf0a5c8cc4d2d9a5a45da72bd1fd0f81394e78281291ddd393e12093309c97148c20d4e4980b20452722c5b9040510762f5841c9c7b05dc06d813c9c6f4ce404a4e33810e0a1c0664e2f8d5a1b2a715c05d006938960d68245266108ae13481ad048208aa70ec45d0b3e0f2a0c5d2a3053d03960c580e50241372e2348dca9c2f0ca4112831e9c2709640554751a3de1d42705c5670b05380e24a84e1096537ee18382e89be30c248d94ded83ba0b9a08cc0df02a9044e08c801b0225379637d87a49bc713046efc65b0b19376e3ca8d5a9baf127c39c4dd3850e0d226e7c49f0981372e1bc83d682cf1c040b34dc78cd2370e35f84b29b7f19a435f91de9b771afc25c43c38cd61d221dcc3b9003e0f0a6dac6550d4d36be1b983ba9b5747dc327858e9b4f0af46d1c73105ad367e32e85929b37127c26147c98f9210ea6cbc63d0b01364e16483249b1f127c2634d8d83d60baa6c4c2b70c5d361627b92009aff07941764d7b8e9235c63d085f29ad7196c2c7858d00ba0dd41dd4d638762164a6a7c4e51a9e12ca6afc64b0d4d356e3d285549aaf053c2994d538ae600d26a7c7870fd248026a5c7e32401351e31a85809a8304242634d3d8ae615c401a4d3b89ee156a69bc7c9087134be24f85309a5b4c4c1a94d238c521a9a68fc1990199346e08582ea9a2b1f948bd4d0f89ca3352684c1e505cd34161d584c09a0719bc3534d018e021a8267dc7f1057e494c18c4cf58fe61a22678c2bf063133961448ce1836a08da66ec08100fe333266bc4eb0cca19d466ac7f3240133461588360999b15a42f94cc9892e14b2660c0650ed24b2492692cd00160a5265ec08108b21db265cc083019932de1b883f9239532ce02b80a8995732cc0bb8caa996732cc7db817f209532ce0be817903023ee2655c17b02f23ffa654c36907d60d161e5834500e51b7e0c486de994b00fc06983f100e5328e02580a8993f0a0c3158c9b88ce185264bc5ff08a106e633081b9006a15c40f84c9381be060c0b581548ff709040d687fa991f032c2454c7998f24af2645c6430d4d321e0c381a4990700f40394c8188ca153a2dac03101c2038c11485af0b6a198263ec4311fdd31e61af8c75a51e05c4029825904ae2c1c638c6710d4d31b614082b898d70df41bd866098cf112c3534c6380fe09cc9374c5fa4ba0a5262ec7d50775316e2328409091d3166327921698ab10048e44c538e560b6a5c0c06b032203325adc56103490a6e035829a96ab031c0cf4b4f8ace1612599c0cb09112c7631686a6834715840d14b178bee1a9a587c31302f204f2585c187033d2c2619f80cc960f044408c80e105cd150e0c8806b0a852b7623989cc95b711bc1ed4ad986e211bc8e54ac3857e0c52553c46313f12a8623191ca9427494c3f849f986e2472a4eac0330779274e33686a6939b0a3c30c49cb805e07c24e4c10103aa00d24dcc72b05ad24be2af91f6914306e40f848978ce619b4185488f8d761c9a415c46304511ffe2b391868ffb11c406647fb84d24a1c11547f9a38616123fac02f01ce0ba40f847efa3ce16323f6c37107791f9e36286408fbf113405547dd86e20efa3edd2030e691506121826900fe1f1c00285408fb3362403947d586ee0dd433047d385fa1c56399872684b7096c35341cf839e1c1438a47cb886e1f263be875a868f014c1a3454184d215023e3c07b2549168e03d85a28e230194388436d80ca0db219cc04d06711f0e0408b808f7b09ac9a546ab80ce1aaa3ddc07f266d1ee60408e1c8163061c05847b38d3e476a2f3c06f0bcd1a6e336869a80e7))))) (q (q (q (ReplayFast.packedGroup 6 0x4747ef480b91f214f44834359823a3fca198c089010a0cc443e835910f6200443b880b0a7614d2405c66909c2488a1acc87d010602141ac880b102a05cc085853d108e206627688178cd6488a40ac359101621f4041808510ee19a40b980f110231afc7014359827221f428e80bf017602142a493350a7a1e6c6a4875a86630cc4445808f10220674405813906b220a2408c08f017e02ec044808510f614d429b865123421a5a198c33111210d66043808519be40e2198c33106b2473c92d808f10ba205440882c50cca020c042881702721a845098f271f6a1d0c1218245062e40f481682f5040a40ca40bc08f06b2205440088ed0ac6205c27991da902f0ca492087e122f52046400925b1032205c638867b011e0224043881b102223fc40e481b8cca12142fd881f10361754675481586620d6492d808f10ba205444e8227058a020c0148019010e284c79c816102223e3244ec89d11c1205644e881490bb217446f48ff844e105486048fd8e3e238e3c384b091bf067446f84ff1cca21f2464c5f50d4d21760ce80890106021c0428671100223b40b9810b10ba23fc11390c1082a1494464485d90aa0064043802b11fa07c40e6905b044e23fa1acc8e310ba0d62480c41522d10d662a9866510160d648f188770eb61e1c3d485570a760224041808502e614d4078925110f50d66041808502e6042c1ac48e38cca215c42e88770fe220043c9887b11a304e499a48cf89d645da460c665114b1fc43c9933490af13dc428c665104f480c3f188038cf24802199d20123521f8a198c8290662227441743319052023c8e78801106202141988803027204747da43318cca020c042819d02e620d4078810b232a209c3f18729061d023e8e78309011e0cc4199885710520c0c41382c50cf6214441784ff01fa221a428c851033a217441a4851900220c41818827010a200c42880f7027204747b1489d8cf61994687488785b221be39887eb24012176332925690af0ac444d86650106021c130825d0bfe17f40e38857110e243c49388d10cf60b142b4830310ba1a5439687270e621e7c35d87eb0b06161424991950bb20e141c889011182238c42cc5090981215e0e3830322f61f8c3d787290d2a216490788569093160c416c79f0e590cce1988309011e020c043886f105a19ec44d88a506661f8c34585d505622274406c1e104b90cce198882d0612023c4378333101a1ca4424489b8106021c15a923c90930c0c4248895857a03dc16c4885857a0b62428c02900320c0c08743338cca0674199889b038e21cc07882e510920af442882da90e7020c042817286630c2404791cf066221bc33d808900520064043830310920af4439810f101a03dc16c87270e5e1e2c3c39239112a200444c84f3023a126426d8f691ee2148c790487390920af43328083010a067444d91950fc61ca4403d24705b10cc6184808f24b6473c0418087010a0c0c403835f06b60674439835906623dda1acc665108e492438a433186060d7c1ad819d10e602f4044808300f2021c0158359110a0cc446782471e220bd479848cf9faa0bd483b43318406083c19848858106021c85982471e750cc62cb81790662233c79f8f111e6e3d1473680630f86034c79e85b91e8e187c44248cf8b2e091c0218fd51d6242ec85b8063019e32a485a85b9217a32f444286c90bb601ca442c4590c161dbc4eb435986060d7c1ad819d10e60d3405e80890106021c015835920ba414c7dd8f2b20c241640bc83310406083c03180d120ca165c74e87c320be16e4833861f197a286a1acc66524ae08fc00c802b03e219bc103819d06b6020c014808506b205cc4648115100241fa439c6650106089c44283131e9221ca442c2270cca3c94439c88510b223fc34a8851a4164652403c303047e0c24047925b239e020c014801900560214087835f06b6201c439822719be21447908f25109e3c7c338820706b23c3404988ce90a300a400c810f010604e418988511dfa090c7c94cdf844e2212439c35b06be00a400c810f047e020c043802b1ef6211c07b8cdf1dee3e2c049824710e60d647bf4f7b805200640878083010e02147bb813924ca214477b82471ef52146427880101ee21427bdd2431f1e3dfc17a82071f093dde7918fb3206e40ec17a82472062081c81448078106021c042880b100e0b147bd8f7706323c8c81b873f048e47bc34a4f7b89e604747bb8089010e02147ee8fdb054214d47ef8523102d3dde113881c9e43020c0428ef1048609147bd82111eed3c367868f2105ea3ca20b3c1670d41499604180871e6e05847c54f49848a09047a4525f8e561a52792c083010a09141208f24a4bb089c498525b817a02ec044834b000541fe044808710fa23b483f88fea4af1fcc8ca5053a0ba3eec17a9052a4ab1054293525189f2493e24b84b2a493020c042924781e205ca400c089010a2002921d24306b63db2427d24701f203dc4275247900e03f440a52439ed20c4c7b15241858a1ccc8ffc68123fd48e624a84e70965023e453808f2472209409c88f51116022404285350a6e14ec249849f11ce48fe340811d09ce03e426d91f5096541fe113841520fe432a91cc88b058a48e283fcfdb05ea41fa91cc083010a0c0c431866b02e603c48e05211882a17ca815c4b31efb0b647bcc7310f11) (ReplayFast.packedGroup 6 0xf7c85b8fa98ac63b4a7bac5f51e193ba61f583e50a9217a403584d7201117a67748ed307be009c01180171eea12fc2f483bf022a0b942c786551f513dd603492490a9201ac26b8e7507d63dd2934c22722d949261ef8fad248649d2774c3df1f5a3b4c062806d00d210842b1925f091d3b4e1ef8ed3000e3ba41f283eb07d249a49244ee99da601bc0358ee9241740341f990109dd33b4c2a484cf1dd13ebe90582d89dd3001c1ef806f1c721a9c92188fa9da701bc0348faf1db6324436c83df1dd20f8c89d8ed29f5f0f7c0348faf1f5a490c93c83e70b4e1a9a93cc3df1f5e3eb493ac06f00d2499635c86a69da30f9c1f68ed0a4c703140618027113e44fe9318002a27b135c80f513ba4861a9a47dc8fb22760fcc89e48fb87de23ea7d5c8db1c720fbc70f48db87ca0fac1f4913e8a933eac2a488db24c949be0d78710a4d709c4712526587be0f941f4926524d33eb4713526587d20fac1f2800707be49263539243227d15262a488db1f561584924525b84e24b82921c0c50896490c245524980de452c1f991509f57152446d85611f553b5e76f83e11dad48fe2fc86a6a3433b6c76983e31dd13ebe03780691f5e3b441f68edea17b0d047634faf80d20f841f38ed69f5b009c00b86710cde0efa7d5c06f00d23b9c76e83e71dd53ea625f92750bd312fc2f44e7b8046005c3398671022939e6220848a91b7158c2a4486f90de0c3a2f4c027002e0efc2fd83ba8a93496c2a485e907d649ba2f4c0c50182153c85e4549a47e3ab4481806f00d217a42a488db09f6492476d913b11f70fc48a64549a4b617a406280c100de39ec8a58549098117a691f8ead12060f7c2f488db09f6144493445e9a47e17a475689031cf201bc25f83b111f6176473d914c9f4f18e416c4e7ba47e3ab427789029cf30f7c06284888bd317a4034806f1cf23ea406280c11f560fcc8d08fa68bd301a42f483df1cf60f941f583e924ca3eb47d7855d216d39ee0348e7d07be49ac75688b90a3239ea935c06900d639d4268855d1cf548fe2a984e924d60f7c91f8ead0a320f7c0348c91216d49de2b7858ea4eb008c00b91eb022949ce3958884a4d749ac92d926f09d249a2937c3e921e2457a935c3df1d5a0fcc1f5851924d30314060806f0a9e452a2e2c72905b917062e2864f0b81499601380170ce219bc1df8ceca4bf2c74110525da17e090c86d525b87be496a2a4c49f0a91496e7568518a4930f7c7568510a487009c00b85f70bea0ef26bccd7908350d160628027068949061b4841aa47f031406080690d3a153436d523d907e217c0e68910a41f1f8c39482d6a3eb07342c343458bee10aa002c013000a0d128f1c2bd10f9476e2fa858c872f0e5c3af86caa35317f43535195892a12c28a9c9271c1543fe9bd829e917313b427888b8a1e30314060854e9d5b3ab4860c0c103493ab61848eaca17b01bc03580691dce3a3c2688edc9d5b3ab406280c100d642f486081290a9e3fca860c0c50182153c88650bd818a0304034854f1d813ab606280c10a9e01a436d8ead0cda42de35390b5818a123c856c5f709113ab60608fd1215a143406080c50a9e3ab4037806d00d2206c85b90b50c56088285bc0c1018a153c03590b6a15b0304062854f00d642b4857881b216f0d6444050af81823f4618481a49f1311043534ead818201b403580690046005c7568fd1024a423c7c48115060a0692856c0c5018601bc03685970c32429685a90ad214a167c85750b5a16a45442d09152a16b16942d69164a0ff005c01285fb0bfe07c283bc72905b1419e0e382930439411e82391e8a0c33de41874d9f8bfa07ac6cf82e6a0bf17f42ca505980de01b4829c56f0b85411e3c587a2a07b125481c91f523d140e607e8e028d571aac14a5037a41a0d4a818c65b0cbe0712816c1ab04f20a52815c4c1022940a602591c89fbf007c013802d006645d42624fb388e20f5a7c9c0c903493e3e06c8161027d3e16291814293af018c0bf89d69ef70e043304f7784fe093c0dd82369ee30edc02c85929ed311b41c0842a9ec71e843cc4f498f021c9a7a3cf4701ee03f44bb4f4792a203e45344f3d9e7a201407e88129e7b03e407b884c997b024c65e4f398d3e1a9a79bc6770d1120ae415840a9e6312841de4f2b8a1a1ce2793c38f1e4b15a42c04f218c6e18e48154f1f830e38ca256c63b095a1612786c56f0b1936be2c7858d00ba36ba762c0930e921dec21e4d97a3de1eac6cb82d89b470b3408282ea9a9318142b585ee9a1f17fc052826099bf0e7c1d78034997b05a437e84b685ef006c17b4c5fa1fe3b141f29108943719ac92f47cf8f561f3a509c5690b06249e6d187b691ff23fc198490f8106021c2fe81eb04c523fe0418087056223b60ee825c91d7077417648e198be01ca46fc53b0ab120768628f530486437a198c3311155202e29e835886630cc44058843011e06748e788df103a089c043811d1fad237e04788df0272497404380852071237e46f88f90112021429a853711d614ec249923e91bf200447c489d81f248e243ec67f0ad6462a43dc86301fe209243bc2471e71217604780bd01760adc40a48478ace199c8c5481586960d82405c8150a76202c40fc089010a14d240ac331011e473c05f80bd01760d2c2a7881490371a0c90b4815810e021482390f10626)) (q (ReplayFast.packedGroup 6 0x1e4c51d9279063228dc53b813912a128ee51d8a7912a604e46645369847a00cc3b153678b9e3cda496d36112594d961d48f0ca6c31a7c6814faf86e61632496d3550cc608942068faf26c219ac977866b26be19ac4965361a5f24c727d7ca991f5e2ffa9afd279131d4d7623686169b0b19ac93c92031af626343f186351b094d6e2b79350a6af159c2e492368d7f1afc25b52e785624b9a81ecc1517fe2bf429e903ca6ab19b479c53538a2646ca9a8c6830b794d3608e8ff68b8b17143f151f9892e33248fc84b0a69730646248ba5079214f48a54faf982a125c7d75347910a1d463a88356a68b4c7454c4d4f892a353a9a1c7930f454cee2ea9186a66f005c08a532f8cd6478a996c0c703494ca667892090d2946468c88532a64f18145fc482789d6209a992c7b10f8217ca98ed2791519460e1c791de8cc7198c8c18532a6370ac41324faf933203fc7d753198cd21d6c98ac7871075353e07f8d4ea62706d42c753118a661924986c69d0d4d4c262728826a60349e461e4faf989e353e33c8d4e99f72bf44cc84f7057a03fc7d79176925b03fc3508d7b0e6218f416c46638cc624b434e840d044a04d467d86a6a5db47bc16c4cfb8cde19ac97692790cd633ec59852ed8cd633ec59c492d8cc6108c34e82250112103435392cb0cde19ac976892ca5f319943348a70a313060c0664663881a089434e86a725f219bc331813523114be6211808910ce4b2a18cc6a10e921d0c3d08318a5ef152442552f38e560b72978c1e10b294bbe93c8bf0a5db49e448a52e9871e3ee2973c1e104c922de2a488b6a5c7467c2e052e1851218ba6f2c55b1bca058a96fc1bb050a08f296bc75b01fe1e1c70152d387fa1702968c49523694b2e117815101992c863358cfb16414b1e5348a6d2537199c93cc5691af5059e33480ff02cd467e1448616a3131fc4929878115320c662f9863d0ad20c6451b5153a4061f8c7c2d17714693b6e27a84f714ad391624a887c9c1717248a94d7f8d721a9a4e4c1e31391318e0bc8c628feb03743fa47c781a21f1a032c065233d3546232848c8b6b100c8c4454188e216d204cc0d10a81010e021809891f7019476d48db91b623ea6a2c17b1f092e562e58b948f7709cc3dd47b988aa1ee2297c18f0a5d350e2e48e0a9a6b0a3472241a38312068a698c3031afd0f5603e869d010235148ec8d4300fe34d49a08d3107aa354432a864d25351b6e34e869f02b600c493380c90ec6063400146b9818201a403786b90d3a031493c85510db54b16164831e8e1b0a1438652c38892095495ed2b501554aee02a81f0a5730dcc26352b7885a10ac019837f1aae08ea95ac01d003e4ace11b80cb08554ac62d686aaa55f18ec29652ad829e14d2955c01f2553118421552a7829e4a96299865f06494a86239828901994a6e2d685c7124532de2378cb68d8f1b1c4344cdd90761b0c8bd49178cf233d246bc0f105b923360a790b68d8f1b1c335808100f634da363c6c70bf6235a363c9170cd6337436385ff1199337603f807b039a092c38e866b0d411b1e33586c6907703f491c46c78d8e20ea466c8cd0d8f1b1c66e52978d06487a94ac50d09824a4e32891f6a51f033c04b933900e54a2e32e85c2a5130b24190528588da4a0614486148d570014355524387223ee2617c5d70ba2176c617520b973218145cf4b978ade16f25c7c5c90bae17545cb4b8b97222e3c5c549479286251c1c88944a16f127c2994fad831e046279ec57700693ba6192834a8e2f06ec38b4e91830a4af2297c46b0a5e1532309c1b30405184630880cb0c251a4e27384ed09e62f922f4c2bd2315152603585e90a921a4c74883e907d6407a748c06b00d23a341f38e908d27158c2a485e907be3ba41f28f3d00d601a434990b69e7b01ac7d68d189dd301ac03485490d2617a463486a707be490c77445498bd215241ef9281250a17a41f583e5241615242ae8f3ca50f05b405452858a9217a41ef928525034a0428c5285a41615242f480690aba135c76a83e31dd5498e24b84b0a417482c1ef924307be3eb493186a6a50714cc3b1528189ae3ab2932c7090529486690c855aa49319c48a0c66d0a213cf626b91408a933cf409285489e7b3cf426885e8a2770d5c2ad87558f521d5279ec06919221b6490585e90a920f7c060913b1e7a49240d24f3d81e242dc2648f3ca2770f7c0348c910db244ea924c56109ae3b9a905c54900d2482c9248125024e3afa924d20b0bd201ac0348e8307d23fc2905c06908420f7c035920b1a264922905c0690a92049463f842107be49222f4d2650a9217a4092806f00d6482a932c3df24ca3eb403780690d724922932c5e900de01a435c83df24ca492447d5275852e0d5a79ec19d06063cf2924d2490d4d49961ef806f1f5a38fc85ac3f11c3d3b6e03f81af0d5917a676d85e8a01347dc7e8c65109853b6e034806f00d63a242b085631dba133c76d4fa98cb6131a769c3b11173377c26345e980d201bc75d806900de0f7c06088b91db63f4428c454987be01bc03485490bd23b4c7d490b524ea4024932527980d601a426b8692a4eb01a401180170ce619c408a8c64a013135c774c06b00d23a1c1f18e909da73b4c80483f11dd2001c0378e3f0d4d3b4e76983df249102661238098a493158c85a500980de17a47748e1f000e) (q (ReplayFast.packedGroup 6 0x4c5431b520fa41e45da31bc98509ee18da9c1d1910d16059c2f98423081a4e5c9c192a7044a4a6a9cbc98f262b053c95385330cbe0c841438237004a3c7a8c8c68b0d3e255c0a79190a38f19a451a91c71505290e98a872e8d1717cc0b38a4301fe19a434587f723de4acc9c9c0ff110a271a345c0ff0cd21fdc8f7888515e112de3fb91ef0fca47f416e82d90c7e18e425b857f0d15290e54c840d2726290c54653958d3e274c54f52a585120c7a521c66908461a7c044840d272a49e492587f7044a180c8fe84831486274c952885f23070544157862e9487460c52153958cd21fdc3f287ab0906269c510939522ed3cde79b939589ee12145414f379e6e45dc5165393a7222a32377c11d0f121bbc09653918cd2492c33486a10eae180c3178a8785260d5a4d3c5d91e4d26460e68567057a249c2c249838a1e47da4a1c6771305059e54392a702ce25f46d381670be6250a057c055015d250e20689910cd6250a4c8c9a714b629a404986671a6d250e3ad877d176210e44fa4167950e4a9c2f9816712ae250c4b98949128e369c4c54947839a0e444a3899712eb19a43ad87f70f0e1eac2c2863b0ace12c44c884df0de5251e334875b0fee1e1c3d585850c76139425849439b4e17cc54392a702ce250c2068975039e263a4a1c669081a250c4a387caa71f07349c6c2bd05ad4e0e2728636958b12bc7dc41cf872219a43ad87f724f21df43d5843b048a490a0b3cda70be6059c0e780ff0cd210344f28ac51ef7024c69b4ac5958a2efa6c2c37f1ef5279633489e51b0a281a594c1cd25e5073e2068da70f91059e6d381cf0be62ca407f92b50126059c09a9382a56b19a4350873125692ca62068b28a57b139425952b597864ace0e682dc965319a45058b2913d1073e0e78da7946e4aa2594c3910f950246334809124f1073e2f9830d081a2ca45468a6301230e44334875b0fee492c3be87ab04ea10ec9218093012206b40e78e24965319a493c875b14ba26ac3be8439812610e24d7c9af256a4af40a78b2898a7369c3504ac593ca2b140e682bd18a52a1e2f98461085600cc4a8c951046d1f2633487c8935f00bc01892b28f9326bc5438a5f0722024c3e4538b905a0b6a965c7b50f6e1cc43c392cb05b54b1e149825e9e6f172c79b45f386324c442f992c6a70f1d6c39582d90f0e4b2e31f84b6a58f0acc8b9c25f04c2077c05446378cd21a843ad920319aa1cc43c387e30c6e1a3c8b984b10afe263a6d7c787097117ce18c85f304621184215802700620e046d7808919be16342ca838103da00d2790c4a702a614ca4c1c5cb0d1517ce112840d0be62fc494d8bfe8be71a7c4e992c70cd6089418c9311081a17cc94d898309ca265c5e380ff1b0b0e4435fc4950d7d260e94d866b133203fc7908bc7072236ea2f9d2c7044a4c44044840d1306361423084870be64b2a9c2c66b25c312546e14983a5c2260c272938189c23072970cc351a9e262a4c1c225130603fc9708f218cd63c826c2d385270d260e6c289829e433c8466a52c78d3e274c963531d87224652963c40d0632089496393810cd24c745438a5f09ca12541c891b4a63b19a498e538986f211a421553878a66197c190538586320c749c1c53306fe4aa2970d2e1189d4e06545929b152d4c460a79310a6ff078412f43198632110c1598260a6fb15a4975520f857a483a9bdc43f08c21304250849f0ec54de62788b9ca6ef118424753758d06171a2e2c5c524014dc604491750982130c1b9936f820600d29b6c6711e714dae2308762a6d303241a4535f8a32130a989c5d50bae2e72977c01f06e64bba6a0c3b31a814bbe2638cf181be043a5fdc6650cce2a2a590c32b1a5922fe34e8c708cc7152446145f38be6198c93c85491175198e2a488be8be71994335885e8633198c18c80a50be624b44bf922902e6392408a8265003a09f411e497f805e00c411e80cb0ec524b606380c926d1201e60a840d062230923a0c13519e117ce18c8663044a103434f8741125a2fec2f98d030cd64bba2f9c69f1a062fec3a080a5044a10344bf8b210cd617cc31e86310fee04d48f7880692ff19ac4bf5301892a1ec2904c2bd05b52fee3a0869f24124c045fd8d0317d52fee5fd866b0baa480c3f1868b0cf62b42980c69f1a064c02346c0fd09fe1a32980c741241231343358c370baa480c3f184ff0d1d0c463358310925b1d041129361125a4c4c980533fa67e48029a2c22524f14c4e335840d25de1034335927910ae121460f468d9e421a32980c69f13a61034970c66b260124b65ff848512594abe09a8cc8925b482461284f7125a45dc57e52098d3e3ebe4e98c4e9a77071c59cc2b304c92c86052840d0f8a1e6c664813508c22c82594c11502e52c863b18173147700c400f81148e831a7c6818740925b1fa43d48d3a8e83089420692c70cd24d1218cc663125a089420683190e822c8451d866b24f24d7c318813916612c863358225081a28ec4bfd27918151d06496831912fe2664112840d167204e467887410f363324590497f8cc624b418c8b2912fe2f5407f871494ef482456147158cd61c52319c7870f6918c653b86310c6617cc7b1852c94ef1fc46bd8793255d0c66331892d063228ee0e1823d01961d8c51bc3811f5d254613e92e08387070c9894319844a103496386690fe2) (ReplayFast.packedGroup 6 0x25269d793aa900f103433587490f4223346148d4923b2201c610856f0d064d6c2e1846d051a185a403c66b0d421cc4337869f100e1a9c15e85fb05b210bc078837f2571201e337869f0d4e17ec217837f06e63e9c57344398bf60ec47864163900e10e40b1866b13e226144ae92d7129125760b18439100e27c44c2866b131607343fb91ef23fa48149c6895c931719ac96b898a930b19ac4ff8985183603fc5944cfb857a2eb633587f70e9247bc20c82db0496022c92349f19e6e27c2571cc3707222f22199c67b066525e633785fb1e711de60e385908873201c0b1866b081a2b8c67d8979142e26645e480ff0872460c3bc497993e22eb47bd897899f717ec571880702c61a7c67d8faea40b03fc7014625852e18928c1d1fd1c0533ee67d8bfe95c7201c0b18be1130a19ac3fb91ef01fe221457149af865246624b9c56f0b21201e0b188070dff4a9c8c189ae888b48141ab4163900e233424f8533026a19ac2068163070a11149c987cb12e5111633884451e71058e403849f098e03c42998135277619ac3ad86ff02c54eee40388cd13314ee612382dca76f1ca43c653b58f2e1e3c8f44c338f1e1e5a5cdc5fb1bbd2e365cd85d50bb62e325cdcc330bb22e6a9d9c66b104d4ec62c693af87024daa9d6c1d722e94eae1d893a98bf616329d3c1cd12e22b8a9cdc66b13fe306c5718c53839a314a9c9c66b0eb61bfc07b8162a70717e479c409181224e6a977c1cd2705024604888cd093e14cc977939325514e9607b91c18cd647029d1c6671a6d4e8630785c104fe18ba9cfcae7273b07344b8539ba72625129cbd1c904454e561928321050e08da31cc6650c71235e39488d69f4f19943fb91ef0982131c26f80f11f4e0cca9c9c091272319c49c3c5f71e714e0e3fb91c3a3de1eac16d91c30b094d1624f84c11b364c7e1b9805b07794bb62b981d70b1d18e619987f70c724bb2965c5f51b4d4ad62b981d90b1d4abe37185c0a497345461e51c7a5c23ee268ac6651a2a1fda8e1c38501e2131a8dac49f232301747a3c059098d3c8679089f0946f17d451b4f3797d63c860e6897115a12f7e8f7938c934f13ac5ef40f586920c7a048c9a701ea3c840488bdb081a0c445f34f2181ea29ca6d7cf2511c7238c3da41678bea059a6a7c5f713a5352e33492029a6f470c79240f5812203d42fb8944999b2b248f18bc496df15a433485e9137503d69aa80f48d1b0e441c78b6e81eb024407a8c1515321a346274a0787221a2a07ad35501ea269e0488943890a251237cc05d077d03d6048816701e912de09a822506490c661c584f504eb125c34541b9857a1f5c6a540f5863206e4048840d134e281c33480f5187a28740e687f723de4e3458140f5892e19a430e830d199a492c94d84b70fee1fc413a80f50fca1e4c2938cc908be05ec09e86f90ede250c3054ccd983e2efe27b8a4f8cf20cca503c6691812306460589fd09ee26ae0e69170934f471c54f41b98122059c0dc4977806608da0dcc1b906322a6407f8669186e2ca450b431981220c644a24959846e0c7a0dcc09102ce25dc4ac831903721a7c8c880ff0cd21fdc8f78483272607344d582db071e0af455f49779a9e06e225bc669096d25660488944837306e49ca49478c86191c2de41b9812247642068945037219a493c924b0fee1fc411286030f561e4c4d3894709061f2452792af0649251e33487f70fca3cda4a2c46108591f26329865d0b7906e60488a8d02cf28dc9b540918f92059c2fc85f712b202444a385f512ee17e44a281cd0cd61fdc8f781b893cb135c7834971857a254e33589b8928f1f2404881670cd617dc20689471ef62ec24a3c5f913e91f260488a728d7f0894666409182ce17dc2fa85f9081a256404886bf1316254c4a4894712e51afe2fb85f50bf219a435f87c901fe2ca407f89e48d7f19a45df8f7b140d024620686bf12e2073c04849a59efa12e2048c1670bea17e42fb8959134a024433487f723de256c15e8f4705b126964b886bf012619a42068d3692e31afc04881670bf217dc4ac89a50bea17dc9cb8970934b024435f81670bee17d44d249ab81fe4b2c7dc49a581fe4ad24a6cdaf0f69250633493868d7f059c2fc85f712b202442fc8941134a25341c880ff0cd21afa4d2c5f70bf227a24a0c5f50bf2282a048c167081a02444d281cf128126962fb8a62928317d4546409182ce17e42fb895902ce17e4206830d0bea17dc4a089ab012226924acc9af254d18de2b38677263d17ce15e867f0d7506e69c6895882cf46d431b80890be6059c7908483116e19bc212869f1aa610fc2c6865b0cba193c0f381b89aa716542c783b51aa546d62f981670c6e46d25eec4eb17b94c5615b8360a5c320b416e51b594e62ffc4fa8bf10cd607349be91b526aa30128dac5d909062df28c1c423262925d632e87b292d7071c2c749678cd24b8231bd3610c6d1a2e33491b48c6f18dc34581670be625d49c18967262225aa4b3d3830cd210344b39345254d259e9c1842326aa19a4044840d1042259c79c8649249614cc3019182a7074c449aa898c92eb18dc34f93831f5d25ae4a98949132e07344ba838f090625aa9c1c63727224e0a9cccae7271e28029c8c40d27214e5e0e686690d421cc407e82dca7071a7c8c8c9d3187918de3458167084617cc8c89383090a)))) (q (q (ReplayFast.packedGroup 6 0x58c2088be7184a2ba415e921f0d0639146104411882219ac5a98a0324062f445f0c74f24ea30a25e8d3e50cd617d49e4858f05762efe0e389b8975318146104ac18182030c1a493e2836f17ec4ba83a9076a4f7c0db4a2581fa4702208c14f026a19ac0b18a250eb61e6c6129319082129965dd93f51811295e13e831e88232f442088ba8944b1d7434f85fb13a523769ea93c08ebb058c0e592f90eba29c446e8a808ebb058c0e5875c9033495c51241cb82c6072c615866b11ba30120e5c16303921bfc29d88190392053c4bc8a570cd64f943fb91ef15d2241448382bd0666072c16b84fb059e0b440e38b8919be164252bc16317cd237627092188fe711ac21546ff829e1bfc29a41c982c6072497c87f314f6058c9848a648fe7058c0e487f314e225e45308a8125f2125c9d78a9691b3398451847f38392058c3aed2f90eba29cc27b91528ebb058c9848a668d6b03f492845018bea4f244ba82cf05a2337a0e4c16312f207242808bd9180e13840b1850118262f6456f8495057a19ac3fb91ef0d1621f41c29393181d1aa60ff85c28a0319ac3ad879b189e30ac4808bce839307242808bbf02c62f6a280c66b02c64c245e841c992f2140466e81c88adb0ccc574449d89ca0cca21dc5f524ed072e9ca801d238203c49fb41c982c6072421d81cb082a0c4224dc5f50b29072e0e58ad0887707240b18ac1039713ac19941c982c619ac1ef815f0af60c3446e88d913da2f845d484150eb61fdc3be879b23de2b3415e867b05b20b5c0e581c90ada18ec24d849d1af61aa4122875d073210ea2b6d18f0f6245fc0bd856d01b21ad2280c9790a02058c76d87f314c2295c5388a7b152e125c20a93ee8fe714044bc81631db64be43f98d5b144f39845134d5ba5f2288c6ad8e611441356e24b838b27de498c20a878723ca28ba53cc49707164fbc93184150dce29e46ad4a239cc2288a3f9c50102c63b6c97c87f322ee2892280c9790a014fbe1c584b1086e1dec3c251df8716477a9c9c56f272514060b1850127de4fec60c8bcf06322e929fdc4f706662b8427b833304ea2b241c58abea7df058c28093ef18551ad609e928d0d6914065f38c050a020ccc56b53f9a7ca1ecc9ca801d00660eec2c853f7815605ca664ccc9179e105462753f5892e45fa9f9c01d00660eea9f8c05104394fbe5c48c0927d613ec13a53ed83ce16529f5cbbb07162e229f4c58d27a315cc2b893c0a0b30e8c82c41b7a7ca17ec2c6858f074606dc9e05059a0b24f442c740a18bf6007c05083b526d54f9e5f385018a022df29f2c65d0ae64e529f1c32106464f6c167885a9db73b6c52b8a8109ea29c276dd3e31db6140452653e394a213ec53353e1817625229efc0bf091d4f7624a868aa7b7021401093c6a7b34eec18f41c38386216e42d93c0a7af021405d80bd06924f1a9eac1d71aa54f4e042802b27294f460eb93c0a79f3fc475f81251f354f36062848e90ab15c42c6485390aa214c9e0416382c60ec41d5869f119212429e4d39503860c929d6c4eb14f5481629e92050aaa10543d3878f2759376e99a853d1bb54eb65178a79093247a29a1c56b0c0a17c294ac555268614aa53cc53d14f1058e9b281629bc711ac2a748b98b8616f4100861682c7058c94a81630d3e3cdc45c84909ac714f453e48b98d3e3cdc2fd88b90212358c795848f018a378c2c651538cca454a9b3c0c50919216e061823682c7216c0b1810b23272a7c8bd9193153d2e6e9ca8173003a02aa42dc4c9098e128c250865b10e62e6c9e481630b22216c0ed81ef238a123242dca9f0ca2137c33292030fc6216c82c81d72759216e42d936715294f2e0d2818706414eb60f3917490b7079c42d93ac9ac717ec32d865f0942358c3d9816f26d54f260b185f50b1a165432d865d0ae615c426387b302060424085808510ce00d29e3c3210646021c9dd53c5810a021c19153c3817606929e0d3bb006a4efe0a59394a77b0af48e053bb859e0b4401a4de38bf615c46f1808326d54ec656f8ac715f64ebe29e918ea7271de49c6536f882a48129b5d36b08a13dee14b8350973717ec5cd84c726de3dec228536f8bf64ec2464c66f1191058e0b19365893e2004466814f0a6e11ac4a4854ea6c30dcc215416382c613b496bc66b24314ae63ad87a91f5d491e1039216a40b14f48c1cddb22d13ebe29e85549f4f140c90c41638cd630946048163070a0ec45dd8b298e921f9620a877b086d058e6128c0902c619ac34f87e51856126479b8c2916522eec3a486a10fe210543d087310f2614b46a48135184215bc2c881c70f660aec16b4f7b82de25d279bc5f513a51f966128c090cd61f94614897917761d2420a87a11a9230842b78c250cd61fc43c98fa70926197c8bf81350f6616423f2c66b0bea3dd461087f70cee1f9225dc651097647da6f1c65b0ae615c49b784c6965317ec228897502de2ca24bac58d12ea1652594c5fb11711f963f28b28983717d49b04b29a402137c6f149f18b8616fc4c5c4712395058e044816308d614bc2a68949818e06548f9416385aa058a403c5fb26c9058e40388cd23b2058c3358091081a27c44a4842d08da4d6c3a487f10f421e4c4c549f1900e2334335840d0fe21e4c8b48c1924ae2b824c5c9851a9245a46084985a2d2305a4aec2090b81201e048880702c5) (q (ReplayFast.packedGroup 6 0x47e46058bc3186e10548c1c53d230547e697c91f90dfe199c4fe8a7d039a1a84398938d15c147e697c91f8839f10540e7518389da460a97cc667256d4ae608582e8a56f14f42ac51f98592199c37f875b09da1bb41838ae105d20474078812ca2cf13b490c4ddb838e0b9a34bc3070d2d240633386a10e3a459c2f589009417480c3a792748f3b47e409a869f1a9e1bfc0508ddb16b230ec5058c0b266a1e743ab9274a4af0e142c24ddba3f2199c09a869f1a9e1bfc6ed92b724ad376e4fe84ed1bb54ade90187f10e9e1e4c93a9335182d495e4528b50975b07345d652278cce480a902d029043947e69e181a5018e061c8f948dd8ad217c237fc8dd1bc6197c37f4de3829e355c29b93e11bc51bfe0a783250dfe4f846e948dd91ba053c29b8d5708464f842a751e59db64a228f1c2bd1427073450951df8f4e1e3c0db503d821637ea7bec29722de2b041a84f7b8e521ba2619cc3309b53d8e23a80cc957b3d8c2f747fd80de1ff24dcc1cd1371295646f88cc886f105421b49df957a277c6298a549c170e3c13a4dbf8722138434547a181e212e235fc4150722498c8fc8785026a1e8435f832499bb0af47054ccd87224f72607c667181d332615e849905e1303e3c8875a97a304745674bcd8d3e4e54192802f006612a40e04bc9851208da208c01d005e10424bac2c9060a25d20b1c16323ed2dfe07e8f7c8ebb28d46b191e882c7100c8ed40a182c62dfc05046ff8a6a3e4c95b41638142053c0b186ff27c21d746e9865f1737378c29b475d82c61bfc3ae814f27c2153c05f80cb08d647cc29b835b0ca2485a5bfc2c9029e1ecc94486f106b64a241648eda95831b043a949af819212223ccc4fd14a114063329308863303a408f41cb834a0726064848c814325e418c80a10d0e07240e58501120a2dfa280c1630632028434381c9059219945f38c290a0248b45a945019406309414b87f10f26299409a89af25110c664bc80a102c60c6442b8bfe8633058c050831910ae2f6a18cc16301421a1c0e482c9130a4f4c18c8bb111d210549e8866515821f2a18cc4f70cca0c647308ac8863313dc9b740a1863230944bc8319189e30540b180a11736297c53684f924090c6618c8c1901422e6c53e4319863230ac0508b9b15050c664bc850106320724164922c8633140405081630f32358c539849714c628d420a83188f331a7c1648305242e0b9c17491b30d061ecc07884df026a3cdc99a87970f3247f43d0924f24ad14064bc81cb02c62f240e4893f16d224ec50e8c050cd21fc435087930eae332409a92890a020ca47bd8c50979302840b18bc9173629ca5e4c0a10cd2125c5cd8a631ac6463a5cdc2c917352dfe16493d3130a4f442fa850123b62dfc2c74b9b860e34225bfc14b26792b061c28a7983ca16420e5c979039525d63d982e68fa30a5c3e84901852e489a0e5c1cb1776058c0e58bb103962edc0e58b7309ea19a495c41cb82c6072c5f3890116fe0e2c6df4901892e2e241c584e30d15072e21981630142240416493f9026a25d40e58b7d09d2376a0e5c1630866028448082c927f204d44ba86690395284616493d3006a216c06183492589072e0e587f10f264fd24bac16317b625d45c24985820e07bc1754975871613d49ee4901950629f452c8a7309ea29e2050c16305aa25e4050814f0dfe24049ca8b9b003a00bc08a4901829e197c168853708d621f6215801f082304549fb4319a76a45a2050c16305aa1044050903c83970c645cf40a182c60b540e580a1082219ac3f887f70f2647f443e890127ca487c1848df10ca61ecc9ca83250b2206ec203821e920304d441d933517b521f60b1897910fa0b540e5869f1e6e04d4335816305aa072c050897912021fc43c08975252e495a4bac66b0fe21e4c3fb93f523fa477c5c2490182c60b540e580a112f22f244bc929717622edc3358497199923760a78cdc90fb19ac350873127ca4fe415d91c105ae03c40e3859110ab4fdc0e1c05702e506de24c853d23d102863ae81630d3e02840a786ff1e6e4f9429d93e11d5a06dc6e9865f05a214dc235842b003e0dcc60793f6814310440b18bd1275e028456081c315c218965128bda838719ac3ad879b24061d3c0e18901168a49d44f441c38cd61d6c3cd8bcd082a2612050d3af17a219ac0b180a124061fc43e6878124ae070c33592030e9e125c3128c47142249d45ae46258cd61fc43c08855057a189242ac7f10f0221f4312cb0123ca2b220e1cc17182227f45a886050c4902869d78bd1082217ec0508975010a051c46e83a910aa16340e1865d27a20c7c061834891bb058c0508975010a4f041c291e30746052c0a385fb11ba19749dd858f10f2071c4b848dd8bf602840e1831f0692030c46e51e38cd6480c3e692f9092e09d427a8abf23c62e6297ccbf9169a27d460192f916f94f0605085fb279a4fa29d7c75d27271a7c79b5059840e170a626c653242d2f46208866b17a2480c3a78b63142e49d46264ac18eba1a0c2b785fb0142201c2c693df20b125d62fd8975036e0e8c56052f98ba245ba5e8c66b0eb62f443cd8135266a305292bcbb117b62fe460191e5882a35228a9c3211db7061c6e9c3251ba60c82722c6051af70a5c31143af875e16426adc0fd12cd289615e8a2499bb197c9e54c0f9c921642208c66b0eba) (ReplayFast.packedGroup 6 0x488a3f0c2bb10ad1c7647881b905921c741258819135213ac3f048199032092c38e81b905920b1c43484eb1181206640c88f1a7661c7242bc6671371206638e81b90592199c27588571031092e12581b88faf15a420b471d8ad206e415d865f0cce0b1c6f1871d138a27ec25bc681096d1c76163866703720aec1648569039e197c6f192ef14661a0453d84b78a7a12643eb8bde882f199c97741b98e3a105c0dc80a1273506e649c871d082e15a447893650cce12dc4fb89bb093213cc0dc44b7927215a447893650e3a105c0e684b70cf2461c99d85d91852120c5c449498aea3cf249cc417058e23c49b28c070e3a15a424c8ba8924f199c0e687f723de1eac8f44903a73a2b32478c8f109e6073a354c5770d5123c60e7871d082e199c4d58a0290b7053c190471d90b613cc38e48d9a2ea22961d084c690b7398438ec417058e2a0420b82c7039e042c175890323ca4f4c49c44178e3a13ac20b43338666270220bc417149e1c7220bc71d09d6216c54c88a50e3a216c46084168fc3268429e84990fc245da460c6710cf2199c29e849919ea463c2ea8a23270e2362452c8a527661c72457c9271f71229620b871d10b60b1c9b289a910d34eb451347918cce07343fb87ab23de0b7416b80f10c7a495c263475d839a0af48e1471d90d20b1c42d87910eba04d438e475d8a3a199c3ae849926111d7631d88a48e3b0b1c42d88690f22199c19282250eba15a438e81cd199227123aeca150eba2bea38ec7910a3a073c33882c70ad2199c3fb87f126fa47bc3c085f10e3a4e344e2471d8cce1a8438e87f723de2eb4124863f057a187c9d8938726791e46163866714661d6c29e84990f2121a60e782c710b64d944fd8c1314f6073456f85690cce21a43fb485b882e042c174830310b521e60ea81e31421216e08582eb0f6604d442d88c110b613ac08582eb0f66053c8f293d3058e07540f188790cf622bc4788938915f042c90087e30f5e0bac3d98147038e47947dc8385098e1284508487990f224e2295cfb9082a1eb43c9852a90b7042c17483030cce042c17581e303aa0b1c8f293d312724f4c01388af10b60c7c19492069273078c0ea88cf22ea131c261839d0a31233e0ea81e30069105e20b81ce90af19943a4879f0d421cc490187e31f0a0ccc56289c6882f215c20b46b5869218c6147828b0b81105e33292030fc6233c56b41cf858e028461e82c7082e28040e7939f1501105e1638a1d039e105c16382bb0cce26e454f4417a2e2073c1638417029e0c941128a9f0eba2c0a29fca9f271e2c0a20bc6670fee47f454f86b51831092e32f8de2839f0b1c615824b039d0cbe1c8894d2485092e16491d70f6605ac18182e8839f0b1c50e82c722e22c0c627894925664a249628135044a0b24333815f127224f45b48c190eb6073c31886a10e921e1c3cd84170e3a1e7c8b5853f16c20cbc92882eb038e092c1248fb901a2011496c525181e249425b0c66716c14ace333832916c3481c5b4494985924f4c0a79289064a374c1948225129214d4206866725362d828b8c2c718092b1633381cd25662b148b84a278cce26ac513533d95364e3c57f46d38eb21b4a31ac6350b05188e33392030fe24df43e687810c46090446e4b61a40e2d8299ac10703c60baa0dcc67b0371229633393090ad2229460953098fee1d6c1c9879b266a2b7a5d4c66715ce2ea49cc5301892a15a43338cfaa4f31a0447e51e99f7212bc16e4e618cf2199c66a4c33823a407a5dacccd17691f868f4878b0fc12f863338e6091c71804353471f8d020af438f47918f2247a2294c499186614a237fc8e324850b1e37f82c714cb028460f497585b24edc26d46ff8dfe0b1c61246ff8dfe15a41638be114ca0b24182897502d60ba25f0c66718122f84501503d8dce48e225bc66718122eec24c87f1082a1e4c25b4a65858e299437f8c09207a280a8f2c02f277d12de29684b724f140f62b4866717c32ba49808a8294cb0b2481e82c70dfe0b245f086670eb61e6c532813523c929965328be697c30b1c50182c70d3e353c5a9866724062f82980c1cd057a12648e1c681111e4e3267dc3930fed2ea634082bd111d219626f91f68dff053c2b48667058e19b405086ff12ea3ce44328de30c02124c32d865f27a60c841929395067e0cf41128717004a033421192ad08e611bc9ba880b11ba2ba454183930f81202e5d48c2886b30af407e82d8858f0284163880b06b2302c5468af1093214f4335920317bf1e348f44869857a199c1c98493238521960a78de30cbe4e5424f869f1a9e10423aec1cd19f50b1e16383590eb9204694b8c108ebb199c90187f70f4a1d7429e879d89da15523aec9fd15c207345ef4393857a1a043d8438995c22f6c15e868126010d663ce814f1bc6194432f832106b6485a163c66706b228d41638a7d0932480c3c6875c858f1a0454c856910d22194333851d029e378c249865f093e0c949ca8a73044a06a4270868b25361fc48c5839107120e4c3c082c711ba1ac422c877108350d66333879d05920c144ba82e9029e03c4085835910222f6a405c79d01420c144ba92f9029e151c605880b15e14be6072811f005e47e61689394978701644e543598a8e1e74164830512ea0ba409a80e501e2042c29e93350f2e47f4701835915ad1e7605086ff0f3a))) (q (ReplayFast.packedGroup 6 0x1c7627389f2828f0e247308146825f0f9409741b98b9617545484147828e06e433888110eba4e1c3f0865f0576194c16784c3098203c4084838523ee07c4185906d247a1c749b8910b11e221a450a81cd152d21a620a8a7b10d227ea478c14f0a6d1f860dc875d1022051c4788a9f0fc20284338938710f20c2c26184c920da128402e8487077923c640881b9201221e405048d98ca2130243cc19902d6374a3aec69f037219c40a388110eba21e447148c19fe221f688684d7220521e643e830b10f121f632f84c10e7235041d0866327ae4eea43cc0a125f23fc40cc8dd302d613247cd83b3074e47240928ebe8ebb20440dc869f13a618043ae88538cbe20d622584c08ebb06e434f89d31022180429fc53f0eb9204640880a090670a2c10c481183324b723f0c1cd14391e260e382188ebb1d74050453f82d614fa38ec9e7039a298237fc37107b11a3623f8fb68c6b08848bc821a828f06e4164810b05d20c0c0a346238b9a31120a3c1b90c461a7c33886a70592042c17587b3028e0ba48f28307040e21e425084c70faa0dc434286290b81188e0dc856d8ce21a7c35386010592042c17587b3028e47949e993350ada009c43c456d83aa2364467453f88961322283c11d1fe110461408348837339840dc43338fee33d43d5863485b7233c17342758722188a0dcc1b904ea0b24163c6670fee47bc29f8a1c817302e471e42758666028432982db13060aec208850704ea0b1c3468b7f24c509d616d80a10666141c208865313060b2413a86fe8a0f2ffc2b480a10ca6260c208856d093227d438e8ad68847194c8fb433385920b6c1998a5f199a29b2199c2db08220b2415d856906661bfc24b866714c628d41c8927888230b24168865f0142053c6ab85370a8a21f2199c2c914e50bc600c811510e50b6e17880a10ca6260c5ff82c9092a0b6a178c0a10592194c15d83330822108c4c182f104eb1f8413a442394fa120421189fc84eb125c2b4866704ea1fdc1c78393136d0bc624b85690cce382c1788a2088474c0455b838f01fa21a2199c64b01424e1c1648653084627d42b48bdb14e60ccc8fb850f0962175c28346bf89321aea258c56909622ad2283cad30963126438e442381421046329865f125e355a199ca7323c62b5a16dc6670d160e3c4ef41b983720b6c2118333189e306435f8bce866706e416d8333029e1042211c1b905b63012208c7b3272a475c2084333980a108c5da8499179e1afc1994423829e454a16dc0a1033a454c0a784230962141c5ff8ae3142e2a6493181cd0f0a1e243cf87310b0a18f407e82da8a0f2ecc6668bd48963108c8a9814701424794283812107722ffc3468afd023a2042163cbd5058e4f72211d153029e1a7c4e9860108461bfc24c856922a604d405084b10d7e27a4531871d15911bfe5db89fd17b629f41c88495039a1bfa283c3070d35108e8f29153028e04840a7842322a604d4050869f13a6180424c84b10d7e2b2408e848707722dcc1c78810896327d45d8850722fe1e5c3d58fb9071a121c5be4423976e2f6c1c8849509621e143cf8423248506e605081b9090a313c0508c0518a2125441384811749108e0e3842290230c1c7f5452d8d06260a0dcc1b90713067405041b9871206e40508bff0902382c5cf41b98d3e02846a78389102206e42408e0b174506e640884970142209c2968683037212044f141b9837212045cc452d9022147433680a1179a04d44c18497104e278c24b8827090214b2413c38f0bae36ba296c4970cce2d043ad87870f3612cc29680f11202071c0e682eb14b1204634f8d4f1806204434189f503722fe2408c51d0cda2f3409a866713ea2d343ad84990f3614b44808507838e07345398423860e0b9a1c4c69f0142353c1c48423243e1a0c2408c15104e20446068b83092a141a408c9fd03722042413c9eb17ae06e494b8bd28847053c190833d067e108a1c4c7d7182a15a43eb88270cce20cc1c487f690671254333875b0f0e12cc0788dfb14f9108e9e980a1029e4e5401280cd08461514956482797b61f5e050814f0ebb06646e9471d8cce1d72311c38f16e115b65ea89eb15962e9c5ba81cd057a0e3445742c787220b1a283c38f0b9a36ba199cbfd140e2f1a163c38f16d506e62e486050c4502860dc80a114c9092e07884c2814302840e7c665104d028605081b9058e30f20dcc33303720b240e78a7f274e27fa0e7c33303720b4416782bb0cbe073c125856d09be130c26080f102120e1438e8869106620d401a8507073a277238ec1cf0372197c2b684df09860424260824b06660b2416788530a0e0e74528456d8e3a092c199856c84970b1c19981b905922a0432f81cf14020aec3eb41cf91e223040e783330496240c4f689bb13ee19ec24b8b6e9207249c48148f1839e15a419981b905920aec3338a2914ce19ec125930f14e923060e783330ada1c7619981b905922a0a199c1b905a20b3c32f82c70e3a23c419984df0986130408484eb125624a401a8503073a2e72199c1b90e3a230449c82bb0cce1a8439882d7039a0cca49cc8c10e3a0b1c50a88f10372197c3c848c18e3a06e416482c711822a5a478c71d03720b240e788f109ee3c8453648f1839e1c744788a17039a483c57e48f183720b2438e81cf11832f845174869839a4e2c7dc48198cce) (q (ReplayFast.packedGroup 6 0x241266bc0c5018617e430a4345920a335c49d86510d723ab487888f70a62274c1a2844126cd36ee037806d00d6400c7e485ad1ff136be08e88889ad701b403482b7044135061d591da9a6f01ac2798ff099eb38bc0394cd5858a0cac17e4ccd8bf20ad43174cc98152099264bc06f00da1702631c5fd1f52164a62ec0a5192d31162fe92f0808703440214c158bfa4ad25fdc66b17f5294634f8a509827476400145e98cd617a25ecc751061d2f5e90187f70e9e47bc9dc8356961f19a46dd4a3781f2370a503c05b23ba0442494c1e124ed249e33885171be51bf62c692ed19bd161e90d91f1061d13d60e38586896719942798cd4892f03dc44343bb892e03e425986fd24350ed606380c90c2d02c633785f50162079451b40b18bea0eec05880a503c22ce2058c3bb090a0eec1da85f525da02c41d8860d0b1a196c263810301d629b401a40eb8106022422840b1877602c4860851b07762f6405883b50bea4bb40758f750b1a196c2b8823b07b213d434988c1006a0534185834321f2443c861910321de0f8c82283131629230604280890a6d13d62fa83bb01d63dd42c6857107b216540e3851b01624dac814869309e91bd646d91a089eb0c2c87c910f1d7e0fc449440eb877602c41da85f525da03ac2b7858906162f5c156939681d703ac1dd85f525da0ed405883a31826129c0a6843f0a6d059e8af914b07d63b9a075c4f517b217d4976823b01d6163c1dd83b501620e8c60980d50a36057c46085970a8e0c2c1a19045218644348778b0f0dea4b6c92d908d040a08240b390dd1d7e442c03080d3140d23062fa92ed07760ed405883a31826146c337892707760e8c1ec85470162146c18588c0924f03a40738c1481d713d45ec85f525da0eec1da80b10746304c07680eb070a04d42fa858f038e146c337830b124e37d433a8660982b0c2c3428df50cc1304e9e1803497c3309429e8c14940f115c6314929940e24a24fbc6510ca603ba493c9f7124d0ed62fa83b527d902c62fa866f1b12479c353858d087e0ec400182f101612f661dd866f270d2ad605d80bd06924f6a51bcdb50b1d18362b883a50b190eee2fa866f07762f646038a370c5e18343078ab523922f82606c0cf24612f86353913f084128de5ec85f5181a2f842fa847f0cde26dc3538a37113d30362fa8bd91375301e2fa83b727d92f860ce89ba97b317d45ec9277042608442108d0297bf49b40014bd98bea19bc5ec8213042210843534bd9855a0adc1dd85f50b2a163c1db857317af080c1858811a392087a3f7c4f310210eee2fa83bb0fdd2c2605d854e924f277c49343bb97ae17d41dd847f0c5e306c58491dd1ad619bc19a819d06860c2c0018221044606cc146858905a6186c5e9c5b70cc10eee1568bd717a6079c1dd802d004e11fc68f4bd797ae17d44dd4bd7a3ba306c3378bd303ce075c109820504220eec169842106e21f54342862b0b812f4e15b82ad0bea19bc93b858f0caa1974327857318ba080c028830b043d28469dd8a1094db152446349f7a4021f8c37389f7241e29b24d4c3b7135128465088034979b060c9144bb780b60452513ca2716d12ed62168002976700d40a593c693ff07bc4ff4bb185760ba2124c22704912eb62768a0097533d242f846b3a6061aca5d3c94500052e0e120835096ff0e9425084c696eb0214043832496df17d42c74877a16221dc82d4b6ba18643741218f5094eb022453a4b61832a0c82584c167146e1fcc2fa8d6b259614c2571cae321723d2c122906895c72b8c12082471e812b8e796824320c52b7e359930300052b36640853495970cac51a4853829a214a562c27d04712ade2a78534956b28dc2154aa3a65a186a54bd06d1ea2091c86e4a91836a08ea540c2c905d129fe0c6922894eb0dcc01a4a6d95c2498c56b4a65862a310252fc287047927a64f489b294a300cc017869d245249840648a4f913e000a517c28f0c3528a60a2818501dd277e4ef8a1c944f2cfc1958b029447129c0a68a230fe614da511c5310a6610ac0a691c4942f126424a8bd89253151c4944a1182964f2a4ddc9bb0c5d27fe8cb89c113fd281e52c920f157d27fe08082e893f70dc44e049f794e6498c53e49eba1ba41b412090c293d328fc1138a9693bf313c1138b3e93bb163c32e85710ae60bac4edc1010069270616582cd006926a61d289a88fbf015c3ef49bb88ce12224dcc465091126de353862f244a000a4d5c149190126a60858da305d60b2c01a493982160bb247bc9050a7a23da3ebc4f30fad13de8ba80350206130a27ac4f509ee4f9a494d34b1855249e59f9329153d13d65d28c0509ea30aa27bc4fb09ee2e22481c1490a6d21a607080e30cc1219615f82bd1545214e2538532906b0cf458447e189ce13c45be47d789ce2d2a2b6c017004e01a403783c108150b1e1c482c68a7f139c43444ef89ce3002163c0a1090a0b1c279814685e300a4178442389ca13bc4ed42c78ada0b1c0a384df0d3e274c21188650ca220d2211c423028e139c4fa44238d3e274c0a384df0846214c34f853f13a512c61c78d36884715b40a384e709be108c3f08bff0fae2f6c53984f1096123c632f84c08adb051c2b687e111e1240627e8ba491e30b24050887905d20c1c408c4e7102121a62788b78902313c45bd47e1890202823aecce12589) (ReplayFast.packedGroup 6 0x23605e802b040602247648e8b1d56428417a8882801f02f405d8087010a003c046815d8ca63ba2046c00f017a02ec0438085011a05742de408d811a02fc05e861682bb1974774408d82ba3a5c046800f105202f405d801900561ad41a5889b1b264a5c8c381f109ae3a8a0aec00f017a02ec0448087010a14dc32f8ee8811b003c2cb8829017e02ec0448083005a0064042808d239e39a47458e970a3a20042a785370ca2196c2de815d1d0e0efc24391e682bb0da422a83e3086a35e41e5408da39e165c4148089010600b400c80851cfe39a47478e8b0a46116c0bd8369011a106c3b8877325924a341e58f8f099a0f7c1f18e751d1a3a1c0a0c4bf077d023674780891d16021473f8523011a207c47a408d8d06022474580831cd200b400c8433086a3a1c1de921d0781003e41480670112020c03c802d0032021c042893f239e2c244978cab02c239fc7348e811d1e3a2c291845b06d2003c3dc841b1d2610cc21a930f1d0e100c1de400f84e6148c18987750ee6057438c928d0dca35140a0808d001e1eea0b0c6831036473c5848597010600a4043808509ae39cc74c8eb5062609cc42e876525ca49ec7128e3d1d46057c0b091bd1cf921760448ee306d2115405f80bb005a00641e583df07c63b541df90a9091e21740d24b09925e3a1426b8ecc925f1a0c49780bf161121769e2885c99a34f146688330811f021c0428323011d364e04380851b2539b67368e9d048e3ac2414d32910523a2473888c11d2f02fc05d85509ce302f405d8087010a197c77480851d2e021c7598ec7064e39c2744c0851d2e022476c4e718626229a414c683242e1a0c94b83071052165c0428e97010e3acc05e80bb003200ac75485c3035e496c32e870925ca39c475081f1047e0c943dd90bc9ce3021c75981af010a3a5c0418e71017a02ec122926b0f760c3485e4829817600a40908e89010e3acc041820b040e3adc12e8ea1048204744145329a6564ca276cc5351db223d2995c0bf017a00ac30d82031dc33b842d08ea8a65302ec01481211d120474441530f817e02f4379861a9aa717ec6a95309806600c416953038bf2274a161c1dd04bd03ce16180f305b13c961c88f24951349fc92d4a858cda19c428b41b983722a142e78a88a6031c942df52f98c7a0b5a978c44308c2122a92cd2590b014bbe0f9821ca5b30fbc71641ab835609ac14a4447888e0f02963c40b1967113465952b587ee38b2959c567246d4ac6352862ea55b19b43388692a53b19bc33887dca0cf19bc336867117de30042eb8b7a97ef19bc33686710e992fd627f866f0ce2239c24389a70b962f724bdc97b01fa25523a6cbef180217245fb434f8e4e1d349c69067069d239e337867111ce173c2ea8be891cf19bc3388bed0b962fd243dc0f10cda19c4339887310f6239a4c9c9930b92266a71dc4d1099e38ea93cd0911fea0bd4879526d86064c52932c30919a10d46195916d06a20894963526386564662930c86900693eb629b8fad0a61495e118832493ab00744ea4b6183c217f42c74a8f8762130251cc18f16c10b0616082d8935b26b451c8227151d4956019802b004a00749ec5251809602aa921c0550155489652783730005486e02d84c0a3d3126492a49298bfa24a28f3c47322d547962fd8594a3c7110c02980aaa3bb037c0718532a1db43b42d29084a38b139c5fb41a9835208da8e1c45d25610e5e01f8367086a0e5c8d0c0cf00e5465e144823ca2bb118c1ed5149a2da0cac99550a98a1647da853d0a1214e451c2d6915ca1434524850859f215145262d285a12291461e4898841039a218a8b8c0390f8d45ae1478616a2a700bc087513f874a1802878c02d07793ede21f8fb69dbb21a4087413f81b604fa76ccedd0a463b6285cc24304d20a72858c3bd0062043a83bc6a708962c742455069860a46ca831c5a50d55416e1fb8aa6a0730da422a83caa01303242454fb788c24d827d4c01b1f513d260c992be84e309c47a44fa980620ef27c2c03300620b4c3ea40998bd602627b7c1850349330602681148e23047c00d91c888d311a41bc822880271684816870f0eee177a006ccc10796003400987109ecf0dcc3f94f4b8bea36227a4c8fb24c93d062fc825e9e7b03f483b4f2d81a643fc0394f21851a184a773c05d03e13ab618381e5189a0b9a730c5c107fe0882717c75706a90cce2ea86670665280634e89d293db27cc27c8a008a0b141427f89ec8e3b13cc38e47cf8f9e1602705c18703412efe3358bbe9bf745d42604df5856e10ec317859508ce186c14683350439378e2dc840a862f494c18b4dc380ba29d247bc443091923a62d685a1220d21be0c180852539219e0c18154900701849b14789881215744dc477f85261e2235dd08d05ea43ba2b2c0d300e50d161d585fd1e19073e0e7886710de200c1a2890500de01b4035866b111a1a0415e811d0a9224ec463850d11d2125407e90391ede3d9c3bf86bb0aca16a42e1892090df200c0118017022a24ec2868a6c90072414035806910de200c27693ce900721bc4338905018213b40d283091276200c3f187e90dce1ea481c88e91b3623da437c3450046005c07888671bc6370c087886f23ee24ea437c0c50182153c482867910de200c45487e9119a1ea447bc8f70aad378e01193369b8713b448241cf839e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc02745dd80163c143c48f070dc23bfc0098ef51e12003c03485a507c60d9422d83cb0ed2493492d8ef7051217747778185260d17760058f050f122792005cf090bba3c04009800f00d21b9406384d1001517761ff85dc8dcb119c36f829b1dde133c78345dd9dea004c6c58ef7035e3c2419a917923923bcc20d801f006e013e7d9859724b61c243818efb03a2085c3724013866a3c2477a8f0b1dfe35140278f0507da2384009404f9e1635147848ef50b42013c779841b002640b41ef870f0eee158c2ee86870a31013e02791ba9a8b3c2430f8d4480273bcc20d80129b330f7c1f883d706e23bfa6c5c47100d2021c14480cd053606247778f07099e3c1420091c9003e262a6bcc4d7157932863ea8e2a8f1332842af8789081246bc6a7851893db1694784417f82fe05ec4f68eee9a8b3be410b8efa853f090414f4cd18dc63c02660c07f24dd32ae0078f0891c3085477d400ba57e3bba000c00100162382606c18908de2f762b0854e957b04847774ab7840e3bea55ac175257d27b60728ef093a3263c5f88b310776302a49fc4ff17b90b0e2fc82b3058524d65ae8b3706562be2498caf116b20cac598492f93b2271c19589d0924b184c111491f923e09141208f12923f3c3c1218fbc8a0b14144f6491986ca3872489ce631c7e16b46ca48ff80ba0f02223c0570cde19c422348f380b6045a223c373088d0a663378671003a0a62293c52704c5231668e8e3b1c7122d645a85a10b4a390a45acd990b3e362a458c443271122b602b929c91570c940c6831e8a9b03f407c895680f3153403c80cc91472b5c593832b1699226607b9346912301448e4488b856e088a441c10b10e5218e162832b062920e624a92bc90630a5c8a4480d8bf6203209cc2270112020c043808501263cfc79184150272228a21dc1e5087502360e3808c8c7303dc31c480d876203aa368c89b0141149e00c802b0a4d1af628484c2801f1af43f1917b001d1af635e800e8b1f02f405d834b011d0cc66c98330801f003c49f4527856607c21a7c415157a149a03cc0bf017602240428ab6801f003c05f802d04524a5c03c93c282c309141218f8080f3003c05f802d127e472c2968228804300b400c8ab4801f00846c988ab00420d04406800f00e201e4458816111590d066c988fe80f3203405e802b040600846c991cf001e01c405d834d06821b440b0888b06560d3c03c85a5023a3fe21a7c0210176079448985c90b9a24d44628273890e06920b0c0bd0176364c1a0802b040602fc0448087010a0c1c10f923303ba0d3c90b82730aa2186c85381612136148c2c788308da302f405d80211b260d341a0880d0056080c0078071123e220c183832b043e1b440ee8839044e2462406c021127e1dc6183881a8da3020c0438f3b0072033c0448087219632a486445e58416097221ec0390bca46843bb86d085ff089c8a4415d812610f2010c00f02ba218c44580bb005200640908021104a043c07b8771011e0d6c08e8f6a8043003c0ae880d061622c444580bb0052048417f802090d704947ca4021804200b400c8085278e229c195811d1fd10bfe431888b057a0ca443980f105fe0b62406c15f001e057444580bb0052048403880bd0106021c015834d011e0d6c1ae82210406165c40690bf21b63d3c134824322e120360078089010604747f78c0d1e290d3e82485a520690bfe340811d05fd05760ae802d00322ad440691f70d0609cc45588b5069e0cac448434f817a00ac1018071112221ac49888f9124a19ac1a7856b093217ca406c0bb25b9057605e80bb010e021490f815d011d01e60308089010601e4043808520f640d479a90991f92425c82b81ad019e00e406d83eb06d233d239fc5fb27be0ea4075458f9132089c479416182c216842cf907c82c343542d29080801f003c0b0880d127d0586007873f02c2020c04380850b1e17f49738b61042e197432783251981163e1098217017a24bc15c85f50b1e19743278cab1983485c05e80bb068200ac101888b1162229c48f832b21d932ae05e80bb010e02141a48326961319ac8cc492f810e02141988325189a24fa39fc0bd0176021c042873f125e3ba4329921f127d24be05e80bb0691217692e8f4e908739b44218e6b048239ba421c243048a3a7a39fc73f001d05860b08924905317d43174161817a02fc30d802b04060584770480d817e02f49ad87730bea185a0b0c5a502c11dce2b786830b86491c93b473f901a20a4448873f0ee6210a39fc32b1262020c043822722da3cec859873f048e47bc82e938d03ca21aa414d3c51155203640688b4903f083c2e1480d8106021c9e2880d06611dce04180871019023e0478cd0801f003c3b9893e8f7702f405d833106811ee6329928a8ee700648e48773060e1dd23b9c01923921dcc3bac40923651dce00c91c900521dcc4398cc10a1a4874328840509811dce18487718176067a38cc11d1ec91b961208ef888373bcc2bf8efe84e7022404286510a6d0236159825c801f003c41480bd017609cc0b085a5123e246404693c5243e0d22046c0bd01760d2c0464313817a02fc30d4161817a02fc30d80bd0056080c0448eab010e0584757859f123109ce32980bd0176021c0428ee9126202368e780bd0056080c05f80870c3602340b085a51249058675285eb1d5d) (ReplayFast.packedGroup 6 0xe445264abd85ca392255bc32b168127b622b8e4a93af016402a8172934f17e445f49239a7a07ac27a48e181be055a054c053015122f662682e88ffb03dc0968f7b1109188e08e8ae8805300a461786230bb2174c6164623985e30e42bd8c2f0c451fee019823a8f8734f42c841e9820e07a23dec5f903be2ce237ec6fd25da34f466f93ec8eef164432e82ea8edf0ecc26343af8ade0eba3b4c5ff04c907a60f4800c8e9700c400f810e8e4b1184221842c8e1f13fc4d34709811211ac8c6422d845a3d3479782411e891b969e786e51ed604ac74146e58252049c73b46ab844e0f2485f4609856a0d82303c5f90bfe122a237c46f0839125e15e849682030b340808d8c8bbb18142e886208a5f0e9c26444f58bfa164a22ec38509e9107e2618403098d10760ca854e883707a408682ea86db0a3c8cd42f3809a3152116c22d21760914835422d848e090c832417f850618ac15c413b88864aac05540b586ce1072014cb8b172a2e3c5d0400d85920baa005c3df0dc5000617980b51e0201bc000817f1dea09ac0058e670dca0184006846300523c2400780cd05123bdc03f813b259a33043668597194a469477f413b805202d4780806f08c60034784800f019a0a3c4eb8efc8053117405a8f010bba106c7818f0b016a3c04231800d00de11741b6852f1c663bdc2f5817f1dea06bc179800104d600a492d87090e1e4b946ba874b045a1824186861d091610cc20f851d02762f4a1b6c41b1e06020405a8f0108c60bcc037800102fe3bd413586e5001a181c660836d11c1181e05a8f0108ba17762cb915c86db0bcc000817f1dea09ac3728029001a2af41b6452f9dfa118c006818117ba3c1a22ec0b50ede3c0220dc0b51e0211a40bf800d0016399c014841b25a61dda20dc0b519a10bce0058e670ed2394c22980b51e0201bc00685dd1e16106c78384571e060ff494f8dcb0c1e0bca20dc0b5181a3c0205ac029001a117405a8121083511760058e6700021b940bf8ef504d627b43558f08883700040bf8ef504d6002c73386e51dde106c2cb8f090d561f0c22d8f031e0e1584268852f1e0a05cc150441b9dde00040bf8ef504d61b9420d8f0b0b5a1174491811d06d9106e000817f1dea09ac0058e67001a3c2423385a507d6248c3e187bd1e063c1c2b0841b1dee496c93f86c9194a394c77f8403087e122220dcb11250a009c45e84830fe50cb603f8061007a09040d680730d921b3c97d929904564cc414f829d065a181c3b6417f82fe0a1477b828d1e160004372800b1cce3c2430f8ab71de61fec14f85eb0e463c0c3668fb7194a3bfa0bfc06d001a4a7c781841b02fe3c0220dc06d001a118c20d417f80da00340bf8f0708ca106e65580cc82ff01b478480010016399c006800f019a119c785859f04de05fc3e1429f84d20a7a000c0011df1019621f848a80033c2420d8001001e00342d085a51e163c0414187fc800300040058e6700d63512000ce3b1e16003c0058e67001a36643928ef50b8209e471e8b5f019a3bdc712828100fe496c77e92db00ca1da47778e5302fa0bd42ee800080cb002c73383f107e63bfc7828cb70bba01947834725801e002c733800d0e4a390c78082051de6362c6bc4e4384fe003c00685e69b33366420d4d798016399c01e8029001a32a4781846b1af23c1a6ccce3b1e16002c733800d04f238f45af8ef71c4a496c93f86c91b323c0422e86aa9b33002c7338d990016399c039803f0ed23bfc729837107f20f5a71ec279001e002c733800d0196114c71e86ab0bce3c02355c3eb0d5538f60058e249c77003c00681f8957b0bd455e4e2b86f6131a712ce671b171da43728ef91a8b003477d835f25ba394a5e9d2291de12ad61f58e1c93af05f455a8eee8eef048472940298eee3c043b48eef09a23c144eb8f07004600a436f80cb03e927962cb820293af1ddc780876909ae3bba4c5c27f0405238677e8e331ded1dde231803123961dbe3b4800b1cce0ff4729400180020db220dc41b1de91da600692be8c170c8411e42778b6616ec330424d8b622f4a0fcc283260d07de00f91c8802706d41268236801b182c784800d030a3bbc0c48f0709ae3c040698ef90192004c0fb8f0b07fa158c315848e801b1ddc3b48ef502ea1dbc78085a507d6003413b81f91df91dbe3b48ef50eee05d43b78f03010223840098f0b030e3bf44eb8eef131600c408f49d784ee0bd41b68597230923861fe81f68f13070411e477783123c1c22d8f0108ae3c0c3b7c27b03ed1da60ba800b030a060c0c481871cce394c7788f071dfa004c03e8f0b1df6082c1038f091df23bcc069826d007a1da478083eb08b6200a3b4c5b90e070ff48ae46e581a6182e0058e6683f306440ca89e51ddd07de0c28e52802707dc0098f0883ef117c2ee8f070326394a009c0c900263bd413c85a1030a3bbc7298189030e3c1c77e82f503f21c3c3a584d70c16158c780861d03ed004e00981851ddd177622e84591e023c0c13dc3fd0dc5004e0c3801304f601f40c18ef084f7399c77e827b02ea3bec105820703123be47848ef31e0e034c30f803d08be275c401876f07d60fc43058f011dfe165c8d2441b84163bea027c28d08e21852005c00b0027083c77d400b9e123bd4009800b1e0a1b842ee8f010802362c8e491791dee007c01b8ef30836)) (q (ReplayFast.packedGroup 6 0x19bc17a488794da121c8604875a272427c2d29128896719dc259486d86562e0c8b6485b8216132241ccf031ffd1dfe48d904b12111da62e789088eab17542e4891c8a0f196c328806f00da170a280c0a50ed10d563aa835489ff19e4606430d83ca087a17ac6b900de01a4013801708161204353858b078102e67c7806f00d601a4011801709fe02e425581150dca43042af850110be03f47b58f9909ae3e7205cc4ff018201ac0348023002e02e408a92dd0dc902e63bf84ff05ea22cc060806b00d21e0c372819f02e205ac0af850700d601a437280f110720c34422867909e63fc47a89045267e171405c809c90732114990830f10d91dfe27f82f51f1e23943bf87838a12073a3bfcf8f111201ac037811d1fda3fc42668b5b1fe51aee35d8ff08d870b2442d467b8f0648e227fcf8f0d8613fc472877f01e236bc273812d207a1ba227fc77f01e213fc279867b24021fa4376811d025913fe3bf80f10d863e3c33c88751de613fc900477f950222344598f8f127604748e988a88d870bd4060806b00d206940cf850902161b9227fc6c310710bd617a83851f1e198c2a488b30182067c27f88710fd64bdc279877e8fd7042c263865f05d113fe2a488b709fe21c42a491770efe34b43f192f706561b9c4498a8101e220e217ac549164222ec69b8f8f0cc61524438867b116603040358069033e1b9407882f502164bdc15e84f3110d0bd603580690dca19ec0368023002e22dc08a84ff1f7648047f8908d0fd60bd47174fbb80da01a414981e5043134de06092dc964315244388f8f0cc622cc013857b1f7634dc26f81410a921dfc97b8a811642224a3bfc67b24021f8c394806d00d20af416b877f267d34de2a48871023a3e3c69b86629f77152443880c3018201b4843806b1fd60bd41a490ea9f67143c0e74f958ace125433e838f24b13e3e0608a6d0d3606927c0c5f923d53df6037806d21553dee194806d00d649e2310c6050c413de606280c3192f185c64b4f6589ae40827a6cf031ff93d162b385c90b01070e02d81c29e7f199c9ab4b87970e175c61347899af244e2143c2870f113b4e2fd8ed29e770ea49d44d058ca214346824f3581f220e2797d139225a17ac8684f2ba226441c26b8ff4971b2e3461a931318953c8e042918894a7294c534838b14b9358e6b18a829e2719c4788c6931cb13c3e1fd88909e1717ec93b4f098cce19a45f74f078a121322782d175098d3c0e78184d7099e448a781d12509a244ba780c3cf0f913bfe77f900b08ae403a77fc45b08aa405a253c4a7094a00d2755c65b1d553bf65f184e1984e1384600486b90d63ae2611c0731d3200ec000480b9016308a5dec153094e03ba5d5c08725412db65b68bab071e2ef277dc0d321fe329277cc0cf238525a6064848e92cb25a44b24ef7812234ba77ac069009a4982779c4e709e62b520b0c16100013bc66248c510b9230f2777ca0f143217245044eb18bfa3ac460a8cde9dc7197c25084a3119e346a770c4cd099e3fe276cc18f08d648ac018889e9dab03240cf4ec99716171a763c4a3021d0d4e0e38a1a85fb0bf41a947999ef2493a27cc4f90f32299a27cc50309f2293275bc04325464b5275ac01921e13ace041825c9d633ac42c6454d8a9a25f407b8a729d6334f40f685949d53074c0ef803492d33aa44b44eafa0c2493a4bdc97b01f203dc5384acb95962902755c0ef12913aa619589609d4b1b7412e47898ca6192c32c865f0f113a8e32e86530cb2197c0e092df232e16fa750c68116053a7e9e291f29d3b034485c4b5b83122d6a6fac5f51be9288e0178a22858f15ec16341478af6051a744c45524812fde1fe8e88809f16e402746d1833a1b42473c8e717ed3a6601c91a091ef118447b4e9788da467a749c1710151382620492fc9827382434e8c1291fb19a447e4a238036288a1c9c66b07253a2e0698ca88feb006c3fa4e2b86e238aa744c463171d249649282209d0f0ffc97e4e4980b200d472481f1074a37ea032c46100c9062e068818b012924661f189189d0b042408189489d0317e46384e7f865639ba73ece4b014139d6795865124391e5629e88d10f2a1e943ce4e738d0649dc1039052917f17dc45f415983120562738c4f90aad39be16291fe81d3037407484c29cdb17fc6384e6b88e6185a3d0c3850f4139a62eb8f7c9ccf1a0c2b79277248e27c2729cdcf1f6e34ba725c5ff1e71390e33791a8946f12543348a369c7b119c1b6450789e6141a71dc50b1be13896913874e8f87075c3e14dcb851a088265ec391092a03e465e4d998bfa0ac49bf4d8b98aa1b7418f4d79989231443028c4e9a8b17ec21283a308a133ae00f8aa099a31454243851696ef13b427384f116ed2e3e2b184888283016c0a0491f971e247c7884cc1823a0c0265bc11d0ff932ae08e8ffc98ab0a2c1014271831a0d220d7c1af04e130be07b93bc85fb483417e4c2d8cf630363328cea8b0719ac3a486a10f3e1cc42c147af839a1ebc3948583a5f2160a5eec06300c204c25e9cba509d62e225d0c5d70baa2e922bcc74b0af247b400e810e8c83159c33e864093f70ea48f2445980de27ea0adc15502b6063c29840b588b202d25cac05b14760efa5c7c08b123e3eec1238fd4971731ac8e54b5f803a00bc0884b39805e00cc9f98d53077d294e5298a4b9496) (q (ReplayFast.packedGroup 6 0x29b2560c54f031e14da55bd21b09852abe02e93f09143127c4504a87832a033253ac227218529b60828034914319c434e91b51141290e16491d70606078c3d98a811423037c08848218f862082361c2c9060637b2037c14f05921b0c03781951ba527764ee8ba493ff42b46c449fb9c1649b245bc883116d276e085888313b5277655f84f31cc927264e48ba493b722dc26149c9957e30b45c98ba1174527064d48aaf13522adc58249a9962a0cac55f41c1838208ea4bac0e5251125267d480169277089c99249379d020282499c4ed196d248e48f81291085248608e8ff48c7318e412e491d893a130a48dc2a7019924565e6817292231464264490d821622cc26484c300ba3cc2443c681110d242e1958909a06e39ba482d3451a5d23be543850091cb07fc81848d3a6122e2a467c65b0cbe3b22465cb5f05d5005e00b8f04918f005c5d548c3802e3c8a253c017094d22ee00b8eaa916f005c77148a9802e3aa2449c0171d61223600b8e849113005c71e4881802e392228fc0170a3d21fe00b89228e13005c384486f802e2ce242fc0171291213600b8ca09097005c6e141f9802e07e21b6c01706d9211600b8d3c80f3005c03c4521802e148241fc0171bf520d600b8b109043005c9ec4813802e4c1a407c01710dd1bf600b86fc9013005c5d94805802e27723ffc01714211f8e00b8a748f9f005c4ff47c3802e20d227bc01709ed1e0e00b89c08eff005c4d4468d802e1a323b4c0171ec51d5600b88ce8e33005c9dd46e7802e354a36fc01719bd1ae600b8f1e8cc7005c7194639802e32e22b6c0171a3d152600b86de8a0f005c4e442af802e0aba066c017019912ae00b917c806b005c01a449d802e45d224bd23f028d11163fb91ef271a071c280829308890c3600b80a518ba21bc0b942db8ce62c5a154c1cd0b0509d62ff80a504c5073e5bd8275172101be0f4806e818b005c16d40c3a4ea2b046bd40c1a426156a05cc0170f8501be00b92a71aae08c4253406d830605ac0cf406b87421302034ce9302e2043c08980e30e71009e00b810713b5009600b80a50a020aa40b984791e45005e05c80170612005c05c8a6d004a3ecc6f84025911a047400b80b91036031406189211ad63ab43e789370c3224541ae85c91ef636ea011c4df1be1005e0128027002e02e40378e7b00d606740e740178172005c013802300de0454181806d00d20c32037c06f004e01ac05c8025033a030469881cf8a2a141a060c0b901820092037c025017219cc060402781720094013806f0fd603060ce81ce80df009c03580b900de01a418187830815009e338806b0172009c15882b70d720eac1d388e280d7009c05c82b7018a123c4498025804a19e401380170046030408781cf00d6202442284f30c7101ae2a4856d00d62014407849d0a12204a035d17b0fc61b9c27984971e6a21343c192f6804b005c01180c1021e009c05c82b1014e01ac41f882110be03dc000809311a6009433189fb111248f438c4025804e02e415886b9002e00940f8907f1a05030601380b9056e01bc036806b060612ac69882e90f7203044998889122204743aa835d1ef64002060c02701720c0c25582ed00da01bc17487b9038e34c433c80c106ba43cc7bd887f0ffe220231bc2791df112ae0118017022212ac05c8303004e0ac4053806f00d601a42a48d15107e20844448663023a3fb47418f1500723a6404986cb11a61d7c1d38feb06ca0e522b6c0b900d601a41af86e48a0f1ae403780690816319c2b640c183ca02e415b850701821da4283c5cb0baa246a060c0b9056e079448640278f9e009c44481cf00de01a4060806d043a071c283840b0c6e23941d589110f9e031406184871266325c42546378f9e289442f45078f9e217c060878311ca03f45219208804f03043e780270ac6073a013c1cf00de01a4205806d043a009c00b84810a0e0f04337858b1afd141e243806f00d2102c1c2806d043a071c0118017004a19c41d58ee71afe22a4449810f1b36130c33c85070efe335c31b90a7119623bc20a890a9127067405c48718e522252425c91d19ba217a060c0c10cc61f3c279854925ee21c42a4811d11251f3e05c806d00d20c0c11040c18172030418181ce8183030445b8519039e1f3c17444eb8bee31c2060c663120a22dc03680690a92086427581c70182212c90788708183030408581a0916f198c45d80b90a9222dc1818871093a212a45dc06d00d2088217ac10b05e922ce08587cf1a3522a606280270bfe10aa449c0b9033a1ff44074887823a0af44ba47cf8cbe130a313c10b098d12ce4218ae30252247a1abd0a90a163f4217acd1b0cbe131a139c5fd18e102e669b88871ef2248405c854904e60bd44638487215d0bd617a89150186165c062861906ae01b40358f7d096613447e985ad204d12ce037806d00d601a476f812924410d5e2e4893684e70bd4259891104e601a403780b90a92230c20583850ace165c0368357043a0774185435785260acc49987550f9e189a139c9110ace01a4459806d04e608741498e2506ad09ce488883f00d201bc2a488c308160e1445980c1038e16143db875724ea09cc49942f5896601bc0348a6d08160eac17a88e50cd20e1427392d085eb29b4443806900da030c037840b0752031424689830c9e2d8415c821d0756) (ReplayFast.packedGroup 6 0x194c32786f115021ecc3ae81d5097e29b447089d30c021094298846f070528369228a8f09620f6c4a649c38cba0e0a4ceca6d05d125364a6811d1fae3fb41e486c2929b2aa457a86ab13851b0e59a8a0c8283050426f90690fdd05060a08b6306061b0c0a08517124234b45478ff1129a175c4adc11d15dd25364a6811d15a9253608e895f129a2bba361c1410a2e0c0c4908c01133603e47cd8b5f0d86290c50c8b3b047629d20a0c305151e26740a0881b0c22482c7fb9117060a206c756811d1576172455c414182822672413cc5f17a2181408e8af882830c1454792971d5a46cc90b865305ce0ba40f18111006205041ec8b1f17a2125408e8827146e256a5e8cff51fd60f8c7f64b1f8c222c7c5e885d7264e445a58fc611264e3fda4a6c0f9129927be58f822713dd26764ce8ba2929b0e3c4a68f26933b2674601889d0f0a1e7c1828ead242e194c17381c725d230ea5bcca3717c92d8e4b68a3716f52bf608e8ae695f7089c4f94ad18a7a305a258c0cb260900260ca8009083902b633384b080472d8c01180ac875f0eac1d7897305ca3c2a011cc4f00460c145688a8f1fe2047457e4ad1860a143490f865305d203c44b38bfe932f442484985a5222d24866bc8ea283d7380c29e8bd4815b2d8c056937909be41a2056cb6315a20c0c0f580ad221d07ae5ce8c4b171a17446068d2d188102b628b80ad171a2bec5478920815b265c0f58a15181a37fc8f585fb178e024c0568f5295a30c1440d8305151e2b440ac91cd16f237dc1ed8d1109ae37a20f5cd9f097e07aa5bcd219184918ee33487490f3e0e3c2c0863b0d152b4618291b3252e0c142858a8f1e122b445bc811d17e60f248ae8fec9e130c1490f865305d203c44b34c639e12318a785c1db002d3c260f680169e0b021c04182628a4f17e404380830a4e09826edc0d9035d363624c85f2921f0aec6ed441b8ad249620f5c90f03d6106c6c68b7f076e1e0a582c033056622a42fc8b0490ff1dbc174445d88ba24e2422c48301611e860848103108907a6078935e820304040f4800d0f4221fa751c611222128a63398f38825f04bc26e43278c160c9a4c2c5f5234d04be09784b4916f048c80f48058bea26144024893921e04044494627916e189a0f7c1e503dd13d608f92bf01ce28a220dcda310fe13d432e841a9d430f641bd84c08edf197c3b74e259106389249bc69f126d36ee33c8ea090df192c751477f805621ba373c6650dcd07be3bf888303dd32864418dba98cf12f46334a238062288a332c57119410c6e3328f08850f0c6c14348a58942229277ccef9259d1356351826509aa098a77cc01b0db61a7c34e804b009a24525ebc66b17ad33d60308cf4865b09a41964ef387d6418a320c6670c8121be00e886e9dc713cc8e2427984f2470a2f9c66b0be521fe487887e8f9f1f3c0834eb9a0124afa696c3030ade079453c8d3100b62c1a547c431023e0b3417446c38d860ac41818ded03ba19cc5478eb884330c0c475810d0d860ac410c92df1a591ad645586b48eff220c3bf40f5915603d276ec2651dba098a76fc2750a023b76153823c843307748e482189d93465c2e04d2d83ba34b44764eb984463a8c65188ec9b1334f442c4cd7a62a0adc6c48cd6958b2b1410d445d88ba1faa758ca6d0eaa0bb23b7c2cb14da1dbc3c14eab8d2614548874ea98606197c25184a1018934f61d6839d14da127435e46b58d6a0c7a472c1ff11c92a3e2ff8a8e85eb2ffc5938b4d24d227d20f7c10b05ea131c0f78d3c9d0b197416582cd0dbe29e2741c257015503a6074811e951f0c0c33981dd05621b0c6f68ea304bd0ebe0f783ae91cb08c40e2476191ca12721ccc5fb151d005600a87610731172e57685cb15e939ee0788f0689cb13945f64e658ca2196c45c4e61801e1944354849c91cb08c44724e499fd204a475c4e3d88ce185a719c3ab093521a68f6868510d138be0878035073a005a6afcd5f063d332636e825e92bb0ffc4ae47bd813e1ef251cc151199214d432f8a389993054429b4b47803a074c6644acf963e2b3c5f589ef24d22d1a712c3031b7537ee9c48fb708151c3e38785cb127d377e0a991f8977b0b445de4dc3856e088c110861305160d826ddc10b0fd60ba45a2c3ad073a1e0a58dcb4506562c6a6d7c10703c607546d7410785ce0bb408387829b5f009c3c182e89b130adc98a81870696183c1008e6084e30b243788d7f04e21eca6bfc2c90de2338418f4d7b8c1e1702465c2cb119535ae19f92c492770b1449d4d57935e204a6a9c5f90586077415986dd240a0992681c0931a052db61c58b6c9a7b076c24e4c0d801e3034698922d1a6f0e941658a6c9a5b40a41114d1f8a7a302a2a7c18f0a9d340e07c800099d70794785418da58a1ecc0c686b48ebb031c19f875c99bf33ac8e44cdd8eaa003266bc34b1973080431a4cb785060882650c3a32751325e4348110981b079460641e78dbe16420ebc1e703ae00d2633c0e3176d30b62c8865b0981303600787778b221ddc2b8857314d92f36065848c951f0ec46ef8a8e8c1333344448608976711e406649b7a3da21a24a1c2b3247e17e434e8943136d2eae34f849697431a7c16d4b918a3e08725c5c39d09ed18ce31985849707119c4614b398af23b72590c49f1f592c4623e80cc960b08c412f4a6d821a)))) (q (q (ReplayFast.packedGroup 6 0x1c348864449844216ec20542878eba443209bc3031576004e1a081070026008c71282ab042607940ee8673026e37c434986d9032e1f3a11ac449070504de18181070046004c7128515242e19341a082ab03ca077433981970d4e1bd40114013820e0d04009875501be04dc1ae9288826f04dc0098303046a206c8e68228846b041c11a81370682004c3aa830303aa078c4ce82ab042619cc28a86930db2150414380df01c614dc38491dc850f1a4c28a91d90a8e3454627870d14e904de083834100260c0c0f281d503c6267410980230ce60a1c20583c1087e112c09b86a6850f056408381d50606078c1a08013133a07745218286868f0d1c46d85c91a3d236e29e8c10868f30842e48c1e850f0c0c08381d503c60d04009899d0a2a206c26f875501be038c0ee81e50fea473494185391e560a1c4e886670b92486461042878eba30ec33392231851004e083821306820b8c0f180230ce600c40888ea9073a004c6f883470815004e08382ab0026041c0f180310222008c286834105563aa433982e304260d1c18184df03ca0774143869f1ad61f3e35386f58ed218021a3c3cf08d20df434281370cc10a1e0188111073a08141558213163e1a141438e3d164221ac2a389171af21c348b2428787021084330410786061bc417382cb020e0adc93681870436335c62a4107820e0c0c17682e7068e1bd428082868e1b30ac29e8c188deb0c0c55d43478606041c01186f51c4a0b9c32992170d26145418186f104361c3433982ed05ce196432992171a2a0d1c5718a1c8deb0c0c55d810780461f3c712830305ce041c33982ed0cb2194c32e82cb06823bd437a92170a2a1a4c68a89209117184444547cf86060d04011810700ea0b9c1768b07168a197c3e784c09117458c48b8d788f9f008c18182e70ca6485c1a0810705da19cc32c865d05963bd437a8e850f9e21ae68a8ef08f9f008c18182e7020e19cc17686590ca6197416583411dea1bd490b84df0c22245c3e746f5879e34b2083c30311160c0c111802306060b9c1a082ab10d6389408386f50ca6485c1e787c90a2a102c1cd88b388ce1232435c02306060b9c329921706823a14435831b0d26345490c8b79131121ae18182ab0dea0b9c16582cd0682008c75883cf1c7a1f2242dc86b1fd11b5650485d7143104de00186d50d66081409b43bb955a258457083bb15ad1f3e6bc91168deb0b9c10f82cb0405176e25f8a0689d725b45b88b7b1a062782237c5231dc9108e37a88db1da22ae2182c42303b713f44f94167a2f22fca011c1670606008c8bc82ec82cf4bf4011c023033a008c237830502ce144c0ed87ea88df2f4c0b3d06909d6008c42d89ff060606740b383a30e7e1f3a0b3c303151e1b94459885b004627fc181887f033a11bc02e83bf06e60dc41ba84eb02d614dc88789dd0a8e059c55485db0eb921fe441810b10fd22ce42d802311661fbc36c89ff089647aa4ffc02309d60674248485b80460674011885b0fde13ac2478463188113ae4ff802309d62f4c69b830503b513ae83489ff004602c46bf810b116613ac2614d7f804602c44ff87ef07721b6416d49ff93fe008c5e983050fd634de0ce851297a7008c0ce851893ff2f4c011906906061fac3f786d923d60674231862913fd2f4e011830320d21fac3f78c4094eb455c8b085eb21ad008e181802289d7195c250805d09d60ef2426c5770b8207141d0c2891c79050632f84a114da0baa011c14114ea008a10cc6851099076e90b91b30ca612fc17440238282086401182e705da0cc432c82cb021a47ac4ce8bd3074234dc4458600818b158c26040238046031415b8221033649b40ea8c550516335c164868c818b08640a08bd300ba0cc40ed8219066205045e9805d1afe0754062899d0c020dcc8f5800306ba1aca6bfc4bf05d20cc432c8783129a44fc8f54bd3828208645e984c106623aa25e9c56300452f461d08490804705040118bd10a3211bc36c84eb17a52f465e8802297a74734244476fa2ba11041c140238282008c3b7446f89e22f4a0edc1db074a267210cc21902810a1e1b08e93050e0972011c5190d0e05041a6846f004526763c1899c9a5b08343dc4c5f8ca20e0a31bcc4b18be04a47f68f150c6e3fda62fcf51220618dc8884c4ba11a04a47e34c418dea2772606cc0d0b4216948844c0da112167c8494bd5891640242f384670b8125d6960897482832f540a0830317e74bf4176414197aa0504181888a97cb016c1df4bd5a2f20c0c0ee814124da0adc521822105164a425e8c81b1b85182644d8608933300cc8e5453f97fa0e2c5e34141828214fc5ff8a371331050668a814096c700c400f811096772c1c1764b35818e068258fc5750b824d741c14af5970a14f45c44ad584422b4662a83609577382c1b04ab991b63b5a554cc510bae30f253ad17923920434176494d897e21fe1d0887e8edf12449ef80c59d52130426183a1020a1dbc062482787621242237c82708de2532506d20b1745253641392970c222e8c9058305151e3fdc8e68159222a0f6c26b9108904f142c834446f860a46cc23792970c220c145479297239a0f6c90b865305ce0ba40f184bf2392209a3aecad1185111be10c9297060a11bc1b091cd05560f6c0d08d7f047206144a6446f84323ab494b8305242e0d0450686510c9a) (q (ReplayFast.packedGroup 6 0x2da209bc00911660d0c09b80030ce6348a45cc283057111b615c8924826f04dc08280891b5e00cc8cb82c31bda194c7b4846d1172184209bc105011236bc1b987eb0012257417382e903ca03c44b691b3038e1a4c09b496d806608ec1a184df12c20bd649087f124a6259c17a8ad69243199c490496192ce228a09bcd15026d257623686730cb2348c24648db98064c9c5ff486991b630823f4c17f04411e262e985d917d11a26014878889f7144434985470e1a44ba25cc931144e228c27d85d9071e12e43c287870f3e1fa46a3868889ff13fc4348bee927734544ef47ab9a2a199c3fb87ab189e30144358f25179d13ee51384fb114524863348da513de2faa48bc2231316087a475cd1518910b16386854713be433a13fcb2f15de30d4162827e8a7f446c866853f09fe27bc434c38b071e2f0227fc38d071e2eba18ac841044e229a13fcb2f062a2822082c4ff020a0b2443486f0820b04141dd84ff0d3609fc0ee88eb167601d400483431a2a289c21888678ac6238a13fc1050776121c13f433389be219a13fc00909fe09fc0e381e506660c6c68a88670e3a1f5c72f84ee90cf301451b899e86670c6c4b28931144e13cc199886691e334542a0c6110a81238e72490ee84ff002408284ff167601d400c83bb0446087c181827f095521a60f18a81142207743d94867a40628dc39a8b23169239fc56944ff820a13fc0ea81e30776216405d8009033d216624e8d8889ff041417388590de200243298697068623c45a2800f21e613fc5134859820a14241dd480b85660b0c96f821a820b059c0824783823a2bfa283c5eb1719041608291b30776041428382c915021bc40f18ded0a161e0a082c50705922a0437881e31bda04143c1c11101be1eca082c5070de207541648ded00121e0c28386f103c6364c0ea849d020a2a04536806b00123b542454105820a145a3fac0c706062492082c50705921bc40ea8ded001204143c1c271055a1e061108cb91b15041628383bb0aba2a040828d930de2075453682c91bda1a7c00486730d4e1e040ab8d2f084e39e23c0c0c704e11c4e89590cd0bd644ca347caa1084518de88d8ecb07e244c22c7ca270a8335e487a45078a0e00248d98d150686277451384f121dd141e2b183bb8012069a1a3c6830a310d0633392ea86631fd408f4303818e0ae20abc1571ba50b2e2e48a0e846b13b46134107a666302a009c3470eb900260098023090e0022009c3030012008c33980131a6223ac17486590902238a009c009033a002408381d5068208d40ee8a4300120c0c083801304260d840c3834b262e0d040ea823503ca008c34d81e3022219cc4348303020e004c1098361068212c41b6895d00450a460788136850f2f3c61e8c05197a267a009c107001207541a0823503ba290c08381e3001207541a082350222037c0ee830305c6004c1b08713030e3ba41458220802700241a080230556004a11ac0231a7a3aa442c41078012008c181867323ae1bc432f86590ca61974165858f1b12067464b8075020e0c0c11141078046002418186f10556163c009c19b095500260118303020e07540ee81e300260ba45408653242e002424182b7262a27ec0cb87131942335c0558dc308121a4c68a8b6b14390026011830300260ba43299217059a041c0ee833103c61e0c32e86590cbe2a040ea8673151e0a1c2588009052231541dd8ca10a2a141c11083ff04690f3668a8c50846b08d42988425091908d653f93f7122a1a9c1cd82348777382c14342918962197432983cf11710a1e1818013151e008c1748653242e0b3408381dd0662078c3c1865f150207541438ca10a2a0eec2a083cd047618442838197019a0a4410486e48a8314542838197047618442a082910412102c1cd8bcc8a8303343b480ab122a109c64085308777197432983cf065f1f2423388b8850f0c0c0098a8f00460ba43299217059a041c0ee833103c61e0c32f8a8103aa2cd4143832f0406219c0ac84c30a661a4c35d83ba8a0f084c372432f8cba194c1e791cd11710a1e1818013020e077401182e90ca6485c198865f0a2a2d142634137989e2f3c602832f187902662a385408027041c17181dd03aa008c181834d0ce60cc40098483056e4c547498187026e057c013810b014205ac38984b10696335c004836d262e370c2048df10d261a146c28acd013207ae68a870c826f0c0c0098e0b2629004e08381dd026e028408381dd0662075409b81e30026065c2538c930de9004e1818a8f026e042c08381dd06620754013815f0a0e004c17180f103ca008c1ef834d0ce6151c0f58df10d261a1414387fb06c2315425889cd0d5e31ac6c281710c6e1a3c04cd0e922ae3d848b0809921ad1a3e38683470d1e47ec3f442879be21a4c2a3828683d70c0c54781370216041c0ee833103aa009c283801301e207940e3802309be145490b8ad506c219443278675080e10042588383139a103440589171242206446d8d430f5a1ed43c087871a9207aa48bcc1f0cce2cb46128be715d2280c24a85691275202e2a3875d122e488c572880b023a4092490d1831815245e333866917d91b663028c308a0f041c09b81dd0142041c1a081370a0e1b64252819702d61bd65cd85328db3008c09b8e250606206c08386930a2a07742a38d1515221c344ef90d68a83) (ReplayFast.packedGroup 6 0xba475682cd10cd0ba651383430a810b8e0048d15016a0b8c34d8a27068604dc2a042cd926224d44e085cd059a243c17442e385c622f41718ead00120d0c09b810501e2042c97e83171bda0b9c0e382cd0b56274c30092170ca2193c225876e862f313417142e9914624c449a89c10cd23e52171c1370c22002468a82db8686163a166c8a3126227041c782da826f02d40828009026e0b2443c8a80858b032c8b592a4826f00243b88105026e041416282e9021637b41738d09066200241a187710ce6345451382cd078a0dec1e78c130fde145c13b86bb05e50b3600480b50ee2041468a82c505ce37b4174810b1a120cc416682e3144e0d0c18b87d70e3a13bc14b90d8862f3ff42b08f02859b00241628ded020a0b9c17180b50ee20ba468483310216345451382cd068619cc704802d0b56088410081990f9d0b8e10288b90b810b361a1851725fa238a162c771020a002416281379b5e02fc05e8d150c2e04da162c2cd023e1dc417182c5079e38ac28b81670dc90b1617182ed0ee21ee410482c485c7007c01680b5020a0b8c18b83cf07a62044100856c862f1f243dc82f5851a38f2179cd1516050b160048d15144e0b3408f834310b502d608280b5059237b4050427f81964da205ac105001202d41624137801e022404383431256289c79740b5816a04dc0ee880a826f02d413f8317020a328400482f3026e46cc90b84df0ca60ba40788343006608ec17a4317873e261209bc10500120d0c09b827f006608ec17983171a2a32844908c3d06ea0e141b98371073646b41bc8c490ace1d243cf85810b0a167c89090c91eae17ac1228a1486f30d0c2394375820a002405a827f1a2a328417980330476120c1a18921187a2cfc60287f124a60dd41c8893b218d0dd65a18ac713ce49a45e34317994200c41e78f010b820b9c104811f0a2a238a179c10504fe002468a8ca1144e46cc90b84df0ca6262c174427f816a09fc6f682c310de354a13fc009020a02d418b80b113ba04dc68a8a27005a0d0c179838506e20dd41bb837904fe0c6c61e8c490ace173491b427f8216130c4a682e910aa0aec09a8c3d167e199c13f85cd14ca283a1bed13922520fac7674379806217043e485bd05ce0d1c104811f11c50c5e90b93530ca64ae2179c0330476002468a83430fd626149a989dd144e30f43498511223643341c7846c84ff2cfc22e83170f5902d609b8009020a09fc1798665016a0e1443f839b06fa179c1bc8a0d096a175c2e68c4686fb24d4498837d0b9a27021bcc449187502d6004813704fe041401984010cca0d0c3f587fb06f2248417986330c761fc43c98d151af202d41fe91b2816b10cc25285470d2e449489a911d219e24642cf87651aea304461080b522d11a5e3ae88690c0a2f8231dc665068644e425280130a8e44da252c425094a14dc4d585308c6700241a186650c6630ec22490f48c671fac01984010ff600241a18633141a236c1c7911f218e17342eb86c3187d18ce00485e7868643d21bcc1050fd609fc33282f3001224d449888a30ace199c33e84e7092a259c1bc918a89f73e4c0fa44b5941a236c5bb863a88db2ff457d8b2488931b6461b440183ba3b7a1bec9310cce4acc49a42f384fe04dc082857506fa0e6c1e7869926a20bca1bec13704fe33ac08280091a2a0d0c3b889dd144e0df41b887eb0d2614446288c3d0bae44c21bec5c10f920b9c10284f10a32439489991310523187c628427f806600241a1827f06e20df453c82910922112423681dd080223c2236c27f05221244004802d07fe1fd45e685e6880310041734449820a00243f588a309ce1122200c653122e100434b4449926a19f43f588a3092a24c44b0884706f303c45d8429184fe0f3c248427f806604dc082849106f20a4413f84491bda07743298917080e1a5a224c49106f20a44004840508d90b6e45184e7096909fe0188033005a1b7c65080091a2a0d0c5138d7904fe077448b840705b50a460188033092200b41bc86df06ee04146508d15026e4d4478082e705d21a4c0e3829086f30de409b869909f611243198696889304141bc844905ce00242488ded026e1a6465081e509f60ba407881c709be25843d58c59070526762d0859f212d11b65e6846c8f570d0c019823b1242124c35087491b8e1d0c3cf8bf9159e350c60146998aea317c2de46338ca2193c1c144fb801234546bc8a2700660d0c2248ded047611ce4ef90d28893197c4e1437988c21232179c3730fd60e042e08f010b7a0b9c28a8209040a112216dc693226509fe513831b0f5609fa09bc105001204dc162d3c31b5d04de082813705b611c40198d3506f20b148d992170ca61a0c174861b05e632da162c033232e0b0c0048d1506f60d0c513847305890de609b80331a6a04141bc847109f60f3c8d58221080246ca27dc47107b60dc43f585130d310de6082813706e21fac1bd82db00120d0c68a8611144e0f3c23984fa85b702241bc8dae826f00241a18137133a000c16d8632895b1d24587868b0f3e12b24cec1370c6626746a7864d242d26760828009026e02246d78d1506e61fac5138633090617dc1a1851b0d26383c8f5463380120ed40d2454f9f262a8a239c5310a6e11cc2a744b59262228c49a84950ace18cc25a498b81e225824b6cb2d16a60cac574495d9a2a))) (q (ReplayFast.packedGroup 6 0x9c0048d15016a0c1c6bc814b0686289c308924b11d6172489c414b9a2a02d41838c51001202d41838027029602a41128d151af221ac6278c49187a23743df87cd0c4102a60ee800d0592002407a8325054e0cdc12e816f0151052e68a8c512496199c68a886b189e312450e8b69237e3912086cb3f16d22c0c082d2030d421d3c3a1835081db00340f181d50592364c00487551012052c76d40c583fa03d2013c009016a0c1c68a8027144e2cfc5b48909160501be96f8ec8804f03b40ee80091a2a031405a83071b260b24006897501e2067c0828d1b00de009c1e786b5044a043461e8481180a313c5e78c19247215a420a8d710f09043668a85150d26151c386839b2039041607681dd0592067c05a800d1b26002468a80c5060e0414536810d03b612741e7857507061ad4206822524964a6c6274105816a03b40ee800d0592002468a8307018a041435a822f034e0ccc5b18e3d0b82083c205805b09020f020cfc57711c9041606283cf01da077400680b505921a7c0048673020a082c2dd85b304ee325c8dc805304ca17fc9c48a39033d041606283d101da07740068e87018a03b40ee82c9001a364c0828673043a094479c4105864a22ac508891b065d03b600480b5060e0de405a826305be081c0f181d505ca071c06283070012364c3d9813501ca0dec16285c1079e1d545de80ed02964b4c9258d15020a14bc2628859070a1c3460c8bcf0a56313a082cd15034e1204082437b99c203d21bccd15143a2cfc6288b691606277c418432f80ea0872131c0091a2a02d4183818d2496199c513826285d70b141da935d1cd634bc0ab418d80120b24006818d058a38f20c6c2cd0b820634743821c85c32d7c9ca8a1100ea063410e42cd84021c5c07a426384c62c0a143c651098d098e90187351cde2cfa0edc39d14d9068e27984ee820b0a1c50e40c5816a0c1c00480c50052345430881051af20b240d1800d1f6208540ee87b304c63bb20d1c009018a02d418381050592068c0ed423b8d0a1f520edc0b5060e031401480091a2a18440828d7903b63bb410cc21506f1076e00480c5016a0c1c08282c91a2a2e946bc86110052076c8a18219111608ec0068fb103ba1ecc131c0e5024a409a11dc4bf059908661f491a522a9076e68a8d790c220f948ae9154826f3ea410c40c5816a031410a820f25fa0bac329865d2392007c4f840c5816a031409b81db03ba08ec439800d05d6194c32e886f04c611641974263803e027c2f289f08477076c0ee8137018a19cc0858be5077200cc2ff80a509aa1a9a0edc137016a0c1c00486731a2a08ec09b86730d3e076a11dca27068616ac0edc37b0d4d04de06280b5060e0024313813703ba08ec006834313ba34541314137818a189c09b80b5060e002468a82e10686277451381db0ac618da170cd15016a0c1c0a0c7ef028108ee06280091a2a189c05a830704760d0c4ee8263944e117211dc0c5016a0b8400481a390f204da0c6cc6d14ae0ae20a0c1471879031605a80c5196608ec0ee81a30282003443782ea828302d40628cb30476068c0ee82e10282416c0c641a383ba098c476844b04160a9c75a8bd4831b4b7c10e884d04a23b720a0c18d018a12fc08680b505c208ec0ee8da30012364c42f88e5028240240ab81a3120908ee0c6813707a608ec224c56309850dee22586008477031468a818d20b602d41838fb700122e9417284bf089207fc10087171c7a0dec1a18a270476313a1bdc0b505c20dec18f40c5826e063406283d38ca2196c2508aa11cca119c2de4233819609fc4ac41c586e20024339869f1b2608cc13b885f03890dee05a82e51b2600241bd8c6d02820dd60ff821c84e3247c0928842831b345405a83070012063423683b91966112c13881dd0efe3b72138c9c907a609c41a1851706360dd4898446d801206341a180b5060e11b44e441db83b613f45f78c011cd22d2a1bac3750da90f4e27e8c04831b04dc05a830700120b24252800d03ba078c10387b307a60ee43ee847725c606321e9c9c90a2e11cc21183d316aa230a1bac3751872397c5ab44a5816a0c1c4e48b63059a11ce28b868e86eb175c1ba446d84e2117628b87ef0c6d112610e817f0b81100632d8651119e118c2e3439f9a2a0e6a11dc23b09e21c4a1cdc11d160505060a0806b14d90dee13f848a86f34bf40064137816a0c1c09b8379077508ce6c98a6d19b907160e282330572087209bc0b5060e00241bd834313ba345461e8a2718a2175c09b437b892200243398e7d034d0de628c89da86eb481c5b243319a2a289a18bc62f1b962492174c4ff0f12174c5b642e7880e245a082c6111a2a0d0c08242cd96c62f92138c965114603e425c41c1965e089c5044167a6ee114209bc51b0d2644c2082ca270d1102d60048673016a04dc082938304e2121c16486f1055a07540b38780820b02d409b8485016a04dc2438009016a04140e081e503ba2a4419882cd0ac646ca166c3431a2a289c166810b0fd62434370885a85c702ac48a41c1820a02d409b80090ce634541a182e70cb22c5c4648653242e289c49c923f0cbe070424382cd8772277428b87ef0a7d04de09b82c9150204140048879016904de09b80b500120d0c68a8611059a1a6c2c742cd820a02d41718daf10e603c48e78883001234541a1813702ce) (q (ReplayFast.packedGroup 6 0x12a40a493f68db311f4146861a8d87126c2fa84031b551aee004875b096b199c25a410d8d3609c408646b58d1e1a2234dc68f00122a7c103869b0d6a002435d8b6f093615cc8f083b11666080a34dc0090d361aee54a80090d66173454646b38012296234dc271040e002454c86bb20be164424d865d0ae61a6c6c586690d6628f45188a4510c626c235dc2070efe080c146820b10521ad60048a9d0d672a542e88a588d3729ac53785d114991a6622c8a8a8d1f0024343830b04e33454347416184e2009e0b080268d2f00748a9468f86121a260048a9e8bc734542f146599a2a2bfa32ac51d0a8d18ee0148f9e894b12944d94639a0e243841238f548c6f29dc18744db981e136a2c3c0f70b0d18ce1138ba9061d18b618486088c4f133489e4621a146133c7e545b188b616c2251c06701021154966400d9b36130c26484a30019186605082388c2f3af42f9cec10a463a522f3c0090615179672185dd8caa2d822d9c1cd0b65174e1a180028b9f07345a745bb91a6472a2dbc66b25e516ce0048a328b63034c1358ef28b2700ec654458f84b607722c6cf93265a18622c2cee1107116066c292a88aef3e4c24445759f26123a0fbc1f707b115065488ac48a7f0ac40f085008a57422422d908e862b0c5449544ef833a1a4a275c3ab049216320f6cc15006a07b437341d98bfa15cc0ec859289ab313c4ef8c490ad648ba262c53b10a6358a25cc1f11dce3d1a25ac6690cd629a2256d1f102d112964f980ff1295059e0b3849082c300040b082471f15125e07b894a85970b2c50c42a78e9622920acc159054d11ce08481c3098d11b608483ad098d02d608480b488bb0e3c52d445995361724549443b93c6073452c4401892a19f447e43d38dc62a9c22843cf979e0e4460243bb893e1bd21dac05903e10ebe043808304c108c611892548707071c078802486f7006401683bf01d5077e06380c90c35027e0438eb280bf027c0ef8075075a042402f4379971620fa1a8c7391d8e14ba1a0d3391d310cce10585be865f20d4666432d8c9a322a18dd1270b5a4272183c5670be50bae4e5810e85c7159c0e6834085c31ae431c42df89862adc85884c0859f00ac58242c58aee0b1205cc01d017101ae250806a859b341490e42c980062f7c35942c5859e2392034c05300d102e601580b8858719b478942af81a60cb2153c183216d09de41691f484c70e441c68b7c84a34c246c2424d855e1f0c1b042498cb61e84263423b85621aba119c9c1079224d210cc18f019907be29793df093907962798bac83c7032421540c3a72a030c38541dd93ae4fda0edc0551d05075632e88ba839f1a0433e8af6838b1bb439b400d801a24520e0c61f0491067e3f38e7e831b1a7c7364157875630b20a5c4ff039d050633387f88273070461a413792562094453884111aa04e447a410189ce2fba076cea5043903169c08bee816b0eb46c740afa6d6014c053402782c23dfa00bcaed0b9e2baa006c05705c5002600480b5060e003468a8a27004e052c00b82250586277a00bcb3f16061cec8b6400d801a009c34f8f80801b0b246c98027002e00340f28804801b005c00682c90d3e02d41838673015e042c313823b01d902be01380170ce61a7c05080b5060e492c24b80a9890e1fba00bc027020200341648d93004e02d40048219002e07942fa92ed0151005e05a8027043200341648d930d3e0c1c3398ba1018a071c17281d503c602bc8ae8141026e005a0a0cd1509d60ee421184ff09be345418d8c05095a30f2062c027001a0b246c9869f001202a446580c518e218b410e40c58dba0312054cd8b0466030c5c8400d8d3e009c339923f004e19cc79c8629004e02a40508487004e002416482cd0b8202a405a83070876345400682e501da38ac0a0400d81420b2443c800c821b121c0d340a98152009c080c487077502a601382c91b261a7c33980a90202077415985f904ca00348148053043a16dc12685b10ec2325a080c0090592009c054860f01ea1a7c6708237119618a463840a9804e19cc9c180270592364c34f80090ce60b342e092af07762e840548c710bea1004080810d1ba606340ab88e1005e006c4a4418d8aba34ba086c0c91332030a080c4c1156e1fb2054c00905920b342e080a916aa0dea061c0c7046e22aa054c2c9001a232c5b182332395009e05a83071a2a314400480b5060e34540548a270686009c0f280c30c2235e470c83790bfa0432061c0a9004e02d4183800912520de2054cd15016a0c1c01382c90296030c0f780a9112604046bc8c49189e301450e856b0cd2397c70b922e8203009c0f28893031902a601380c303de052c68a81e5016a0c1c0cf8d791892313c6028ba51202071450e80a9044a4d0c72b8100838b174468a8c050cd21f420cfc02703ca07bc164800919d625cc49493f30466122a061cd93004e079406181db0012345405a8307189e0714624856b004e07946bc800d0592301446586691b1648bc17082250151030e0a580b5060e3454627819f174a35e462485d10ad6030c50e80a9044a17c43df87cd0bb9076e1d58776838b009c0f2800d0592364c05a800912520ebc16682e0833f009c0f2800d0592002467589731252016c50382cd1b460bac25e85c1239207120a5c009016a34541838b68804f02d41838d1518a2) (ReplayFast.packedGroup 6 0x30e42ea86bd1e0e14240ce84930bce1b941fd86411fda1b142d283008bab459c613459b989219fc00481b9057a17242cd8c1d09da002496b81b88b373124014874d024600245fd86bd1e0e14240ce84930bce1b941fd918b0b363fb22e5caef1892172457f4017802e175408e85ca802f047400b47d3932626323a6cd150e991f3e2ea8c4880b3037c649816b00b11efe33386a102821cc497c47b981fa25023d9cd1513891eb60048a6a8f57345442047a184d206b47274799857a1f4c442406780ce13223c9d2e10b9d1c7e3c3871e8f131e64442441b8cce106a36fc69d0dbd039e073811e827f05dc09f41cf8cf2073a167c02f059d0b160e982c4817300bc05c47859a2a2a6a0f7c1ef0985030e32f80c285d30f7c17440c5927e0312182c3df060907660ec8c628f0348743bbc64d1d011dc624c87b089d717d427544458cd611123b7c66b141515d62b185748ec728945f3476187ae1bfc2b891da8ebb1a0c90b86f30bea3dd473983f906e2399a3aacc990e8338fc1f28e2c8e7f033c71b8c228e7b26cc07e89f28e77273c48f8739823a2aaa34cc69914f51cde8ef8fae836f06dc51946998d322982389cbd702d116ce2d989c4801b0e24006470b893e14cc6c791b519e11bc634190a88d77143c6f84699a3d22a62347c33522f21652268d001224e134489842ed9f320bb44bd46778bea12146d385f50cde1a9c33b92ff17be18ba1afc35f0bcd0c5668a83148937126c19a82228cef19bc2fa930d090a11fc35d4607805e377a0dac1b512a116ce2d98aee8b6b1a4c7cd458f88620c6426344f588620c6427a4589a7560ec4406824882df014c06f816f021d0e8e32d8589098d09d605283a304e914fe019801f03e106e60dc86988457034c115803d0fb114ae73f873d24d1138628a8f10895319dc3474429800a23a44cb40ef8176063c077803487bb0a0c980431d863a297a150c56113710a1e2278607015505ee5608546822314743b140978a3a10a202cc11302220164378401581ba013429f4005802a3a9c3898563000a06841508185211e3f1c04b83fd09ae422204bc563000a06846c08d8312d22c5c4d7400582be158c0028f33002a3a9c01c80cf1b02360c0bd816b206616d4843925f050e0f7c1fe8e992122422436486cb06ca49c497a8e1d012e424c21988b2850f001479980151d4e00e406791af091e423c23084a882f7005439b8ea6802b0cd400a84091c12158c0bd89110a3505ee2b18513050e485a00ac0150ac2423c846817b211a4bf48e48f870036049c385417b87fe13348444015866a00547c392fd07fe42240bd908d23661a4a0bdd08d1b9e468c266908e80cf044c08780e309810056078908d024e3f1c8db800501ca05ca002c005089e1ce2002c3dd0e7605c47c38d811b060054753812b007642345fb9089000a1224248846108ce2c7484590932122420c2cf8e8a800b005400281db043d001639d81711f0e0054753812b211a2fdc8448403210e0d9484883df024a3f1c7a4852b02da40cc0bd8185007601f406c80832106034c67a8803000a099c4098c0c802b0f7439d816d206601f40b88f8701b240a4025833524a20f7c20483ff210e13248469091211212bc093806706ca3f1c00a8f6f2106182424684e108ce187c84943dd8e7605c47c3816d1b02360c2b183dd0d4e42342c7812b1d4e012c709821a8e771cfc75387410342158c8468c4b02563e1c74984810e751d0639f8ea700c232cc8438d8302ea060c0c48187030a40cc84790851f8e01f40928f8718ea3a4c84184330886034c136908b06ce115c71089ec8e7f40a40258ca308120024240908d06a2044c8db8f87024e3f1a0bdc17b1e92423a39dc05302e23a4401191d48e7336046c186a68e6f3e1c09281231f8d13865f191b309c11c4e8468c4b025610c47c3470b823e3f1a00ac213233a415483c80490afe06b400a44a98952422a29fc009022911de67f8cfd0d4d0ea694b862d24ca184411d43a382e608943a0437f801229a2149c50105262f620f6c0a50bfa19bc0f68009075200c400f83a31a8a3174353856306fe1a7c8158914875307b405285fd0cde11dc353927d149d07b6385853f1f260ea4332870b0e7e07b429f8f930ec614fc7c981b110a51c2e42285dd26051b7e34f892d24550ea662e83a9091d1b6633592068da70afc9d246c38cd61a843a18a1b038e2c245618293044a3d0235dcbb50d4d13ae27580b0895b03dc25688948d6b19ac917863d23811a6e68a897a8d1f19fc5814689842246ca2c2c5851e9912a61b3843513da1b4c04b42d188ca2a1a077c65b0cba03ba138c4bf176d079e1ef915c821b04340f380090951079e344827100121a6c007820703e6079c54a8a49146a29cc520867f0cd21f6c66a41e78dba1a3c6c5865d05a2079a347c1fd037a03d2344c10d0d361a3c0048689059a12a654a8a9d0b922a32086c69b0416083c10380090d6a120c36e8f41021a143490e8651156e02ac09184b31369043600482070d361ad4107820b09061b0c24382710dba04347a086bb0f0e1ea436c8a99014212a46fd86df0dcf139c53946df86861b7c3898931263a298a254c009040e082c35a86dd021a3d04138869b0906003c33686d90c5e1a8c34884a9018e4b7236fc55b14cd12a65888203003a00bc01981bf022a))))) (q (q (q (ReplayFast.packedGroup 6 0x11a405980b7047e165c2dc81c5007609ec7e7800b00e61b2493f925b03520a247ee41a9a4b60a540d48fdc838b08fc13d8f7323c63c6c04d8fe70486091c7ee8ce51f85070655e82e5178506f638d80479f8240142c8901907e2011a0ddc7df200a0ff4921901903760f5c019866500124aea09cc1391fb2339409d8fbf048e3c5a09cc23f0486090478b8fbf00aa04e2073c89701cd06ee65283f10d9e2e8c3b381ad8c3a165c2f14165823a1962098cefd0e1e03142e48c4880972a0c432804a822b119410c40af838218ca03fca6112aa024c4d9407d966a152203dc3b10bf616542c486650e1602ba013cd15004e01fc0988114804f01ec335802680f7340403f882300fa01ec0b241678a120de203fc07f1279055e07e8be68273110c0554081a16e06241dd407f82ae0454040807b00fe1a7c34e83d502ce32bc09c8cc482cf0f54528869d0d3e02940b3831d047a000c065842c82cf0f5491d808100fe342c6d893731db236da0abc08100f601fc08a83d52646315c65741158012045209cc97f0dbd04c636d83d4822b1b1c4e940278012218200bc017004e4c5419f833d03421b4449b8b1118362ecc28983b91be21a4c87c80eb9a2a052a013c017262a0cfc19e8677033a1a3423f84850ac6121c32f824d05be009a00bc017022a0adc1b080eb19720ffc3184115802e0adc110820101d74a441b040179b860adc07581150436102400b4115822a03ac475820907fe11f42148a2f262903ae08a88eb22f240a430480eb022a0adc1a6849b0436005c0988d150b3621dc09c85cd1626089c5ce4131a1be3d4c862881d1d3a1c8497a906f1a2a2824021809d13662784219815f01ee0e347cf85db21f9045615b834d103646cc90b862d09be19d46e180eb00e204540fb90290e22055c0b382bd023a3fd47f08fed1fae3c5474e872325b606b42d28130835b0af492d813082cf07dc075816720522a9457989bf044e45e443b4167a05203ac4e3885d07922afa0abca9902ae288450f8a2d0d5626820abc11d1fc23fb47eb8f15135a090c1e489a2822b206c3ba8dc281d71c5c2a040d78a1603a40f3900c81731a7c2e94099814a059a047d34904c9013601a871924ad012e16b8a82808f15fc5c9404184620282013c113001e213c7cf40179be2083c00b820d06c20a2c0c380270412182492887170082033423f91cd071212c2020c00f0389009e19a820f041a005c2fb8361030e0a2c0758bb2802f009c00b820d041e00241048df10082080419a89730992011c0ce869b1f363e0c7cb8f9f033615fc00783ed0ed22e4a023c4c91be2011c2648df1061a21cc0cb86190ed240a43498ae31a2a0132023c69b0b6901060138017041a083c00482091be208040ff8047008206740478d150095023e439808e809749443498f9b152e1cf2020c209004e012c68a820d041e002400b820103fe011c928802703fe005c10780091be20d3410682090e2e018c34d8041001e023a031cce719d21a9a025c209041a083c0048017004e08040ff80470c020cd44b940478172045404f808f033a37c4023826500961a4c3dd819d094e065c94386f4808f027c047819d02be165c6f883610d8e061c68a82e10922114c1ef807507a213d43498f9b21ba41b47f89103008e018c06b809906c60f2c3b292f50d5a02740d68f5104aa430a04cc0351446026208ac09f1be2328c68a836104ba023c35c869b1f22119c1488fa08173027c6f88f9f0172023c34d40b99be206740478eaa804f005c106820f041237c436e8115005e02e4013833704ba3664651811f033a06ec1fd815683773e6c34983350991055e7cf910f024e3fd205cc20f02ad009e68a80b9022a007436e8017041a083c00482091be20d3401381bb037a14bc0fe8f9f1f223e347c182411ddd07f61fd873d20de437c12090c4837b40a401480410c7506ee24191c8804f02e436e8017041a083c004820903e637c41a69251004e01041fd815782ae4c52020c22d1ea6437c8628041136609a407b87c682af04540fe802b003a061c58891c8804f31240138f9f0f6628244d9867f05964c541948798817304540fe802b003a1b7400b820d041e00241048df1017234541b08f0f1892061c06691c902ae06ec277897b05da119c7cf859f1f4106ee7cd89eb0e790456106820f15a1013639e804c81c7125c4d9408f8992014448e404d8a0a3e6a00bc1bd009a03c4106820f001208246f8843125fa01a43d5849301c6319c08a810f185a12840b58197011e00d40ff81fd03760334192825d08ce2c4400b85999a2a287200bc25d039e2fec48f822d0372005c39d8c490c720c3c15f8599111d1eae107804d04121eac5838059032e06746f884ef0deb37c437a87bb9a2a02623d5c33509811e0e68a8a18811f023c5ba809f0f7506f6026820d001208246f881bd01c2045408792fd02e20de4043800f013e071611687aa8263047409881c506010c663e1832081cf0c6407386608ec724cc3b1427784ee4e3a256c09309591d3647f882a8dcb002454e46c588961242320d2fd098d17562e485cd1745087e2f3821e8b97097496f821c8b3727842e68a0887f703c400481b901fa03dc68a8c4907f6166c2e4895a8b3703c400481b901ee03f468a878307f700a43a687d3189200240dc8bfb0b960af433f81230b36) (q (ReplayFast.packedGroup 6 0x36c05f83d3005a0f8c04140bf80b202b6337866d0ce203aa041cd73048a36e2016cd67048a36b200cc0590cde19c4339802b010e00640168083077e02fc0f880ad027a036c65d413d80b219c433786a506f619b407540db9aca09146d440ad817e19c402c866f001e005c41b883d015a20ba05fc0bf00b219c433786a506f60daa02cc0db00b2003c6fe40db80b2021c352864b16ea003c33682111b723c1418a4077869a179a02cc25503123454113805907a2119c4a3405984aa19b40c48dfd1a2a089c06583df189208b4002820d18fe2c4433786450cda19c4352867303720fec473806318f201642188113196a34e4689815f02ee036c74c81290d9201dc09e8eaf027d08b62d285a11bd611c470042278c8e190c290851f019a0f7411641898c9206240c18df90a66089c0cc823084ab19b41af424d8cda19c427042318cda07aa113c66d0ce21a943398113044d08b6325866d050209f4141831f144e35e470d42278d36018a082cc73191216b464e4017801229644ee8105044e005c34192970de247dc26f8b7d157e03f424a8359057a047444387890e4e1ff429d80130e6625bc98889c123fd011e0788046820b277400b92971682002452c8abf057a254c52c823112de04141268b93157e111421d410594b22e24118896f049a2e4c55f82bd0cd6089c5b98953038e10ec0828b15045a156429d88cd15e9093655f82bd002e089c5df9276846330bc55f40179732005c4ee823107520932118cb410462093434f8343135216ac77c91c8849b277411389d284631acc55f8c2f12dd005e4ee823101de2e8c00b89e3052e089c0048abf14b219ac9aa9263162908c65c986670d6609344f140179682008c52c8b4113c6008c4ee80170cd6089c4ee86a10e6208c45c98abf243e4e34327896a8463175417142278d66089c5a089dd0d4608c45c98f371746390c4f18b9f052e2afc131896f04aa0bfc58a4263852e226212ac23117261a8c72180a113ba4ef451280f106ae2df2118c23113c619ac126cc53157d08c6118866b22ce2e22118c5ff16e62774118850b157e28945be4231973e15a44ee86a326062afc116868104620e1426084930bd108c65d189dd0de23cfc5cc422d96fa098c3dc4227844e2e8c4ee92970612482c3088abf02464d32113c023002e27720fec5e7044507e6240837a83271e2c39982bd1b1a047418085a909b9063e29f874c82ff45648af852320a1058e4a780f914b503be004817f0cee32040fc817f0326063c05d85f525da19dc16684830dfa151c965801b0062129c481811301de27dc0b141f982fe0654064866f03f21994527852483f319dc24441db899a3d920dec1db10e905fe2fa81fd03f2089c0bf84030b2905fe0fe85e50bea089c24181bd07be05fc0fc86870af618741088213242e193c8ed83f91d76441c21e8f4e844f07f415b85f503f2089c10892170c9e19dc7c9851327561222113c6770bea16547c98513076212220bfc5f50cde05fc6da8b6e82ff17d40fe81f90422485c32791db080617d450081fd0bea07e410892170c9e19dc0bf93ab0a2508660c3841082ff07f410985f525da0ab43ae8203056e179434386770af618740de9393068608cc0bf41f98d1236aa0bfc3c503f205fc1be81db10d208620fccaf503f1086676683eb226907f62fa81fd04321024347421983fa08642fa83fd0c5e119c82d8f750ec108660fe85f50ee60c5c184862f03be4b720fec5f50c5e19dc3798df10a9d07e67ad8ecd087a44d20fbd173168e465a0f3c89b135e06ea00bc309002d076e4ce831a838b197c6e941bd83b646b42ca41bb90263332013c027100506a601385ec8273009c3b6412f804e1ac206bcbc713ce089c58c40b7873219dc2418518816707e42e040a794960e3422e405f839a21249c64055a6322f9a023c275242a23ba009c0b31812345460c8047170a029c16680551be22d44570800914fa23e42a380b7182e035c4fe811d1266242c27689811656017c27a8379203a407c162801281af345460c80551be22d440238b85014e0b34605800914fa2b8414b8751271d02de68a8c19016630240238b85014e0b34605800914fa2b8406b89fd039a286c5958937016d035e68a8c19014e01543bb91f6816f24cc4c040b39a2a30640238b85014e0b34605800914fa0154570852d182242a41ab865101e2130444283850e5a1e7c7a28487182d029e5ed8009263229f202ac00914fa2b8468a8c19008e2e142868624808f011c68a8c18808f011c0048a7d17b603f424a84f115c20af4340811d06b23cf439786e90f1a1e1c0974047801229f433580470de230441e484f115c2047406b40479f4e3022008c011048a091c6ce40119aaa090c6ac40078246001a005c1851069001e22b845b08be001c80d902104f6404a003c45708a614ec0058fef202a3bfc11f83fd000e3f94690804720320044144828f1fb63fec1218f190fbe06ec02a90050c3a029c14383f1091e067479c89c0802308fc1fe80071fca011c80c8ce11fb6090c78c87df0376401430e8011194a18547e686c90b2e2a22023c3fd047e3f0412382411e323f6c3ef81bc800f3484003821120ee327c2d780468017001c22d823f0112002c8068d1d1fda02cc7f181f90c5608447c48f692012100c35385910c0102ce11f81388017) (ReplayFast.packedGroup 6 0x32646ee8d731c2a36e41578e62808b00b400c866f0c9619b433886a50ce619242328045017602f4460809f16ea01e40fc82f11a2a04da022c4650a7600b400c8045009238b464c8ddd1ae63854069826d2362158424683df086601cc36486cb0d9a49c43ac92f50ebe010c66588f71c9a0d9c1ca807709be0ff471f84a320723a240be81790cfa14a203bc6a50ce63964257807180d211da024c217190a01246374045805a006464c8ddd1ae6034c01e91b10a9215841ef8bcd00e610cc22686cb19964bd4021402d805a011410386430c8e017403885c30cda3454624861100c722d44894045805a02540318045038e191c321866d00ee322410385c3017e31ca03bc0771c3e071c32386430cda081c2e18d87017f02fc045c5a5189101de0e3866f0cda19c433988970116081c1fd81b9017e312406a8abd0382037c11f807681ab33bc2d28cda817f19cc337866d03720fec33c85c480ef0d3400780190c9619b462488b508ce0c6403b8dcd0b4a35f203bc66f0cda034c65286cf25320a9414e85c904da09a431b8b2e80c7011404a8063005a0064337866d0ce20ff46488dd51c4e034c65286cf253201dc67b82070382364411f826b017d01de33686710ce61a6c27a81251a49011604a802d01aa32140228c65024e048c6344045803231ec337866d0ce219cc10381c1022631cc11f815f04d605c4630804500ee1f1a06ac0190cde19c409480d9040e2af40e080dd047e3434683826b01a9036609581290246334a06ac0d50e461b3465281291a310356069866d017f01dc14e409580c600b433886a5012a0ff464c8e59017e11dc55e80dd025234a205fc063012a0ff472c812b1931025603183df005a00643528c991bba38b471f803f06ca025423b81251a52081c05f86cb0ac902fe00c8ddd01a638fc6ca82791cc6002c6dc88fb01aa047a04ac0191bba034c33786710ce6081c0e081131b2a2af411f815f0aca035436588fb25ea36e404a82531995022e323864320b1018e00b806304623262031c063002e0fc41f68083950a3242031c0170cda19c46428263017d0166337867106e610fc1e0402d805a31fc6f3805d00b237f40388deb00c6165c2cf8f211c01018e6f3805d00e237ac00c8dc101a619bc33886a50ce6020c47f83731bde164c51d8062810700646e080d31bce10fc10892311bdd01c6337867107ee1f7202cc019044100de3368d78805b00b400c866f0d4a19cc6e08c7f1c0209bc01f82211bfa06cc30f8ca507e23cb43648017047e49c41da891900c637ac1fe812b1be500b600c8221005a119c146803700e2016430a4071870a4bc447b8563081500de14681b3005a0e1400c866f0cda19c435286730106022c0f88ce5076a00dc6e08c7f196a368403180710486005c39f840b02be137c42884a4811700643528e9704c1020e10180598b2e37f400c8dc118fe37ac6f7803f1d1500b600c804f0441006602c866d0ce20064041801701b2022c016847113f209ec642408b8116036401680590cde191c321866d0b8618ac014408b8032022a06cc019027d00b600c802d011708341058c7e805b022c02c915d011600b402c80170cde19b406c8029116a0acc62485d91409036609e8d150116006402c866d18924574082408b8c8e190c2df89470d4a016400c866f0cda19c41068205193a32646378d1501160f4c1dc814b1909022e68a801900b21b8c646866f0cda22b47bb8c8518ee15fc2f58c3480330164323864302ee457400c833300b2005c06c83ef0311006602c801701b20fc40bb86a50dc609541e988ad154200c4324808b18ba0064231891b0c96093c455815b04ae085c338801f0ce6045c1b1915d0b2e16e46ca84771a9a376c6dc40d982ee016435286e304aa0f4c4568aa1006219240458c5d0032118c48d864b049e22ac0ad8257042e19c400f8673022e0d8c8ae859704fa36a46768d3f0b7203640d78d86811705dc02c86a504aa0f4c045827484fb05dc02c86a504aa0f4c45686e31c46022c337866d1c6209f47bb8e2d04ea36a4159850684fb05dc02c915d0c8e190c2df42558cde19c402c83b904a908466f3844d1969062602c866d124d05de02c80170cda19c40c48e3f07d205da0c4c67100b2005c33683f307d6145c71c407180e203ac3a0402d80b2005c33786470c8619c4339823f005a14fc10986f9040a27c41ec8188805b08fc01680830422416c13a8c8500b2005c3368671193209ee1f68517192109d6108905b04a9098e1f992d884ab016400b82318cda19c43f78517045b389c113c3f11cb1085e01f803d1ac908460418059002e036e06d87df03131d54075c0eb216a3222075c3e307d6321206dcccb197e0fac6304083841a085c04186430c8e170c02c866f0cda03ac6fe408380b2337a016c02d047e036c1088059002e19bc32386430cda19c40c480831c3e0fc41f68c891c72083428885c300521214174421181b638fc0c4c27d00b225dc55041778a2e396206dc059002e036c1f583e5010638b206dc0db027f326409ec2171bf9036e02c801707ce0f8c3368671010602fe71385630a21020e13e80590ce21dfc11b402d8116016400b866f0c8e190c33686710d4a02fc1dc83d3005a020c1f580db041a170c075c0291a2a312431588b481b731dc1228c6e817f022c02c80170d4a))) (q (ReplayFast.packedGroup 6 0x19bc4738673037200f4005804500af359425785b6809f17243e74045805619b433788e70ce606e401e803701d6002c205804500ae013c7184057895e1c52022c02d01d60f7c005804901a601cc36492fb0f421b7404f8dbc807b03ac1ef802d00160124069802b00e61b3c3b39299006e102c6b68e270afe011401e80570c3e013c72d4057853e1b746d9403d87be165c6f185df0c3e396a005c03700163edc72380eb07be00dc0058c91003237540168d6d007a1594364927107ee38e4022802b06d23a2c55a8597013e396a005c02d005603ac1fb8045010e003c00c80db00ae016414c800b0176152404a8dd880170064352802d00f21f7c12f802b01d60fdc01b92c70cde19c402c82f700ae036c0228087001e191c321866d013a00f408b8125118a0a6c005847b0b7a04c2092c465025502761fb86710ce6359c08b803b176e336203cc0590532015c06d802d005603ac1fb8079017602746b38ca70072045a04ec6a500320994337867105ee0f7c3368673007a159436592f5022e32fc123809d02be23cc68a84a519dd045e745859709ce239a05dc02d0056011404380191b9a356401e89e51951016602b80db005a00ac07583f7008a021c1ef800f003219bc33686710866120423a844d0ed201e40ba80591b9a356401e8ca91dfa1724062405980f201646b38ca708aa00e40138e8b04de09b42cb84cd1aee358456e8d6e80b300f42b286cb25ea010c65f8e8b0b2e167c30a8cce80af036c07583df005a006402b8433087e11346b48dd10176330a02bc0db005a00ac07583f7008a021c1ef8037001e0064337867100b24b1c22380571c6a35a46e883c1007a15941b186c924e22ad4728846702550166337867105ee036c016802b01d60fdc022808707be19cc02c88f31a2a3edc352801904ca19b433886731ad237446618cf3048e129202cc0790032057c02c8d691ba2330c64193390139016608b805881b700b401580eb07ee011404380db191a111c21f8059024a045e40781c2810f191c321828d0b7a021a06dc117005603ac01b83f701b6003c09392c7025715b42464127805a31bc00c8c7b0cda19c4352826518c2091c38e412598de006463d8c61048e1a94132866f0ce20bdc336867311e634542528c64822f03ac1fb8c8906d200dc06d802d18de006463d804507be00ac219844d18c2010c36b92c91c3a40e464e8597051a1852082c3ed07e23242075c66f002e00dc33880eb0772108c231848a81d700b400c802b0cda19bc10e80290446225c00b86710ce6045c23385b901d62e54082869b033a123a08bc02b0cde19b40148017006e00b400c86470c861a942de8d1520ce045c27e8265192222b41164117802e00dc015802d003219bc33690670daa13f46b68c911baa091c116844d198d00de01b8a84820b33bc1f58c6481ab31bc2bf8c84806f011417a8036802300640088cb1194e0904656409f851a326a01bc3fd008a00b400c86470c861a942de8cc9005a00ac1fe80450c86191c2de80190cde19b468a8717006d021e336866f00321a94142825f1a2a00de77780371bc235dc1208dbc808b00b404f402b81aa0f7c0158c99005a100c02480191bba15943649271008a19b433880870aba1452043c3fd1c7e100c716836507be19b433886a51cba116c1e584d71a52064426c8477010e0a3c68a887b09561452043c1910b2e192c031828b01ca1b74774402b81aa19b4324802b08c2119423d85311a2a1c3472e402b9cb2326406a802d0056021c1ef80191bba35cc2058e3f01a600f403986c924e240e47db8e4c810f00ac64c80d507be0114016801907ee37746b9804901a601cc36486cb24fe4bd40d58d95010e36e4115804f020a398c2f58e4c810f0a2c04382d1170202fa082c0191bba37ec45884330086332a015cc9901aa0f7c022802d00321a942cb802b07ee4ad46ee804901a601cc365875f08d208a4726801f06c6041423b84af072a10cc21a8ccb0156061c331825e820b19c43398a3a805703540168597008a102c00c821d18aa0a2c0158299030e1da206dcc89192211942668c9481ab00b45428c991ae6396403b80d4819f157428840459932033c02285970032191c32180db020a0f7c1fe84030b8638fc4a38e2d1bba0a341b280d319061b2493883cb2072116c72687091cb9041654280ce81b700b46b940d987be0064339807300f204ac0348ce281ab005c00c866f0cda19c435283ef07d2387c6e683b9089a099465f82470609033e64c8e59049a1a94067812b08ed033e2b08431017f397405ec4cf1a5101de231801713f2098a022c0770ac601140168e5d1c2a060464c8d73007a00646ee826d01a6396405f8e3f234a098c30880bc817f0fa422d8026812b006406984cd1b9901de022802d00ee12445e683df193602f203bc02d00321a9403b8265089a025400b848f08c61d5204ac0450c2200b405f4077808a00b432286a5012a01dc6af9281091e02fe1ef80bd803232646ee8d731c2a397473180d3007a09b40c0845f004d02ee1a0804280f3006406980cf196101de04a802d00f2123c1ef8077050a027e00c821c80ef1844016807680f3025411c8078812b10cc022802d0032114c2318475002e036c64c8ddd1ae6385472e803901a2091c030826d0302168a03cc611005a123c1ef80778032) (q (ReplayFast.packedGroup 6 0x1a140048d8f0d2e127c34e8059136e15e433082d300c205440d040618002002434e8685074e363c02c89b70d2e127c2bc866105a6375c28490b70a6e0eec235841d018e3a7a02cc3a71bae14240048d8f100201f403d4053800200246c7869d00a605bc59c83bb188a48d202bd3bd0b6501261d391e4808f2a6454589e9253501162b4830f0e5a106415f81cd015e284a01ec45108124dea01dc937092100de196921e805b1254334871f107500ae2e88016804f140c00b401d88da059a00cc1cd0f7d00561c68487002d0046023829280170e3c00b40078002392a002c00915190006005800700020ffc4a380190d4a18bc002866d0ce2068c7718063041e38046e0861f1bf9002e00080070cde19b433880110016005402887dd128e083c68a8063189100560088001000e19bc32386430cda007400a8028803b00440038017000a000432386431c5a0f8471f915d002b083c2df4011802e00140088deb07ce37f2008c017000a00ac6f383ed1bf9001600080190d4a18bc0028001000e19bc32386430cda19c4008801d1cb200546f98cf7041e16fc1fd401d8812001a008c66d0ce2145c00080070cde191c321866d0039001600080070cde191c321866d000a0044005801d9cb200a42df820f1be5002e000800a8023001400383ff1cb2000472d866d1c72251c2cf88ea800b0014000800700321a94317855d18b50016003800508122a12002c0071a4a395401383ff19bd00060038005042a00740038409003a001c1ff8001006e004468a80190cde19b433886a50ce625ec34984e714e22fbc6b9803b039a0664016873c806f3964008cd15000a001c0088037041e00f201bc011000a001c3238643103e0004337866d006e0fea008c01d07fe001a000c01d1a2a00140038001041e00441ff803d9b22396432386430cda38e42e1808a8023001c204801c8003006433686710d4a19cc01e82650002044c349871d033220d400840018d4a006401e82650cda19c4000871c807b19b468a866f0ce2011401e804900ae33642bf810080af137c00e867300d1012626f801d0d4a19cc0384045866a001a01ec4df003a19cc0348cec8003006466c8ce3048e000200ecd15000a001c00c866d0ce21a94339821525fa4724814801d00a2099401e873d1792004201ec6a500320994337866d08ee33646718ced000215fc1238a088077397472c84cd1c7d00163368671000a14549568df2800b001c32386430cda00ec20483ff1bfa37cc6f5803d000a170c2d28bf5189100f6003803b1bfa10146f384091be619bc33686710ce608246ae857f09e62fbc98c8a8a8077001c01d83351bcd00ee336803b0cde37f4014801700320f8c6f585b90c6900ee337866d0ce2121c24280170772379c68a84fe8017006495840078076002c243800708ca06c201dc03b009201140058485007900ee01d807700890126956803a808b00ec26f8017008a32140828c98808b00ec005866f0cda19c41dc84850d2500ee0418007007601240228ad91c4d012600b800b015a12149248226807700ec01ec0170cde19c41dc803d1f550116338803d800e19b4067403b800e19b4338803b019e38e201dc00b090a19c400b83eb22823962003c00b0cde19b43388045000e005c01d803d1f560ee424286931c720fac161403d8076001c00b804520b6098c116403b950a001e005866d0ce233440058037007a001c005848307be011403080190cde19c43398e551baa383471c80d304da060422d81390d92102c72c82f70b6201cc6c8803b09ae2edc17d8cd2807b001c00580190d4a00f43178e3f1cba012426b8d28807b001c00580190d4a003c3178543007a349472a802789ae38e2003c00b000e009c02b80bf1cb1015e00c86a50c5e11f4007836c804f002c01380371c19009e00583f7004e00dc71340278016001c02b8027017a3962013c00b000e015c00c80271a1a133c6ea4027808a00fc005805703021924241848707be187433786710ce6034c1368ca51df6009c367823f08ae1d9c0d6818f08d235a4298857f020d015e01b8e54800f002c00c86a50c5e0fdc24380450c3a01240038dd91c52397470880d304da3294367929905460d347b74049a39e150a003c00b0c3a0114243801907ee11f40038e051b8a38540698ca5030a003c36781a5019a4a641a682670545001e005861d008a121c00c811b07be0604024803f00ae3754069826d1e5a001c01340578016121c956404987ee19b433886931c4d0116005866d0ce200f46688c90807b002c01bc66d0ce202a4349402d918e097a015c6710cde0ee435288ad07a5002e00c866f0cda19c4016802b006e03ac005803d18f6324406a821d008a378c64e861f09ca30e2022c02d003200ac005803d18f6035410e866f0cda345461c861f013e327201ec037005603ac005840b005a012400c803d1baa35646e4857f01b21b3c3b3821d008a00646ac857f08c60f7c337866d0ce21a942348229018a374400f8481072e32c436e825f015501161ef859700b100f60168019043a00f407583df005a002c02480d3005601cc3678767006e01142cb8de300ae187c6bb8e310afe016627985e080af165c1ef85e2808b00f407583df005a002c024802b0cde19b433981b911ce3454022861f04de30e479681cd00ad0116015802d0cda) (ReplayFast.packedGroup 6 0x79e2eb801683b714742a841cf8a3a10b20e0c51d085d06fe28e9266802714cc00941bb8a6a004a0d9c5370025067e213801283371514009415382a6004a0a7c14f0025064e34e8012831f2ccc6ab40b781de02da03ec56100f905de1ae8218822b021408a416781de13aa0a4c25d032501ee0ce807a827b10e447541378012464a014c1710c2200a48aa4131826e04f40989220827b167c313413783b64884267914e8263188426785a1229904ae871903f0a46439a082c38d002d040615f82bd0209033e0678104818f04ac09880eb10c604da062c0eb277a1eca05ac681033d023e0a581cd02a102069038148804717e4011819d11360ad4666848522e611fc144819b0199008e2fc808f0102008c00186930a3617e434d811319f20112001c0b5134e020401182b50bf20314740806700061abc24281f68007000c4a28461054e293a062c0b51136031459a81ba818b020406380c52722079a062c081016a269c0098023018a464c2c380f8818b008c0988b2d020a24cc080408181b2120c6668081056a17e423e808f05de45ca047c08f008902062f2924b0ad2121c66684830c06031405a8081002607ac0bb834f024903162fc8ccd0c1e226c23e8603056a120c24385e5249615a48b981f7044a17c45c1854914521f1418c80910f361ea432f853903d6004c3ce81b2803f03642f2924b02ce06345fd875b0f52149c2b480330062007c0c78ef71c5e14ec00b81bf018a04f20dfc5f9071a34ec7dc418f8eb61e6c0f5818f002603643ad879b0fee12648f4839302b106ce8f4813c82cf24dc0d985e517f6059c0df811a829b053400941bf8022464a0b3c0b5026e059c395869507060c3a0d9c0b5036625740dbc0b50662464c361811a836704942f28bfb022e295406c801303d61c1a0d7c5fd00ad06b646680128357394c00940639a2a018a030cd1500c101a668a80688347345411a40d79a2a035a03fcd1500fd065e68a84d48327345439d41919a2a16ca0c7cd150d31062668a82ca830f345422c41819a2a0f3a0becd15092d05de68a8a1682eb34545c341719a2a35e20b3cd151619056668a8ac682a334544f3414b9a2a29820a4cd15168504fe68a8bca827b34545dc41399a2a266a09bcd15148d04c668a8a3e8257345451941279a2a309a092cd15179d046e68a8b3e822f345461541079a2a3012082cd151555040668a896281f334544cf40eb9a2a26ca071cd1512a9036e68a895e81b3345462740d59a2a0b1c4bc8c3c81a7173400b40cf9a2a0af442b8c3c818b13a42ab40c3a09a44d4291912c817f214c00940bd893e004a05dcd8f002502d60478e80815f14c400940ada16e004a04cc38b002d023e04786a30562097c9a0850104361a741ad8ba6811f1a8c0478213075e08541b088890475023e210869d06b6000c15880ad0e4a0ac40cb80030d3a1a8c34f819d011e09840fd897f0196212c216832f013102b634e89450d3a1a7c01e80a51a1e25fc55e89148157138c00b40a981ee1c4a051c0f9113a139c377401186a6004204fc02f1291027690186a114361d3c3a1886c810317e40404095a1f643dc2919040811707343c9400180020942043c0010b75020e000858081030004986407b8002250a03cc001175501de000923e80eb000458b407380023e12038c0012301019e000938280af000479c4053800206fa024c0011639011e000825a808b0004353403d9cea00f201fc681198100f668a8009008a00f42fd803f074e130429780670cb63dc201ec045100e31240e7803d0026011c01f848100ae137c024898715ce225424c81930e4d012626f8045007a004c023803f0902015c29e80490aaa3b4c0e388d70f49011601e8013008e00fc240805717f60a9c1d380450bfe4dac38680530146137c1a84057950625543ca8a3e808b011402b80e301ee4e744af405780ae16da034c5b30afa0e4a031ca8312aa234451f4061953e0afc59f403f890216241d3803f098e124c26484df007a07ac68a8dbb187a0e6c26d403f8b12345400083a7007e042c01e81eb17f6151c078858f008e004c0308d270d4d00fe1d3810b007a07ac5fd854701e2163c023801307be345461e80611fe6401c01f82151f8a15fc811403f82be10cc7479007007e4a3c2278f1c80c31ce457e87f70e2a1e3c0db4059800239f2023c001008e120473e4047890234549b685fb007a1c3461e866700a6137c023852e80a7480c3d285571855011e9b6803d074e17fc26080c300121a5a022ca8b15de3074499898c807b011401e8807074e363c24f805300b22c842068d15187a28740048791008d01661d38d8f007a201c022805300b246d400482ea80b30e9c6c7804500a6375c284803d0c0e0024087805900ea0874100880102b21da202cc0531bae1424022880108ea069c29082ab0f86054474f40538d3a39b2022c0010d3a460468a8dd70a1222fc05083a71b1e042c01e880701e2314459f8a9f187a28740228c4e807b00f42c486851bae0024284848300a60284450805900020e9c6c78103016a375c284849f10021a7423a84090102052464085211a5e087421281bf006901663088d150bce0b6a029c0010d3a460201ec0010d0a00246eb8509074e363c400869d054e1a5c0298059188a17fc4db803d11524c6c2f3891680b300046eb8509074e)))) (q (q (ReplayFast.packedGroup 6 0x6c00f83ad239a07fc1bc401f801a008c24881ff076607ba00dc4030a310036006801b019211fc0d0401b803e014402e800d1966006c03382b30b95006e011801f20b6031c031805b00a2017400d800d196603b408f806f04160102037c71700d305842cc4063803e0ecc0768488803f018c0068cb301da0024011838520b6398400f867724962fec7d489d50fc603640348067024206cc0578115040235ea034c0d902b601bc04681b2803f008c82d8e6100c6003465980ed00120e144d78b331902007c1a5806924962fec7d489d50fc60b4c0aa80af0c160364046c56900120484046814080d30034115401f80c603b44d78c810046416c730800d1966007c9258069001e063c7a54069801a069a00fc009070a15ec7d489d5077a1f8c05780d90cce1d24090879f003d018e006800900460e141d8843f08f212149258bfb01b215a482d8e6102f602bc0a087f70eb61fc43cd8063031a1264034919280c736ec03181010d7d003607a87bd0046003c82d80c7040200340ae80a0818f17043158aae801b03b407a80510046003482d80d9001e1ef402e8009018e194432d85bd0c5607f2006c7bd02120ecc0ce8519001903d6007816701da00240118127040207fc24e814b0c9a194c06c80770fbe12e411b80f5056e048c19a819d068e12cc2cc40f581ea031e0b38bfb018e492a0aec47f0ad9031e2b480c70202105c2cc414b8046049c0ff80ed0012003c82d814b00e60ddc2de407388ce18a49b6807325fe48920a5c167077a13dc2428518824f416c01185c108ce183c314930b008903b61d5803d01da008c1d683f71cc200245fd924b08fa121c1c28127027f3edc11d412781b204862b481410e921f9404740ed880a0acc00181fd090e000c1d68403001e074c1bc81a6818b199c3a487bf0ef6052c075815d01c502c6075817d018901062b181f68047010409f8023045a02c410d803d039502c60208023027e08b4925804f024e086c01e81c911d6159c1d68403080a00245fd81b9001e0e1405883790cb20fec01782bd011604840c482b1034605940768fb7096e3dcc0b780bd036502c60278127027224cc32c402380120104475813f232606dc0118599043a086c1d880b1024a03e425682f2843b00248c980230b320e1401e83ab024a492c0e685cf0f6a1edc3be873102ba089c07c41b7801201048c988eb001e0e144ae823502ce086c9258403075a159c0db821d0b3106de1bc8009036d08d6020895d0012464c33588eb070a08ac92582f3132247442cc8067023508c6369811a845703e400491930cd60e141d885e5024a3b142cc4227926e040416b421d839a0502076c1d301d906de16781b6808308c41158041044e04fc1c2821d1842002454189910f02280a10ec231008208ac201921d0c9a37c425d8385046a2d740048a491d02107c10e89d8846b08c43338041045612ec113813f001208d449b841f01e21cac442890b148108ee0bd80ae846b0024118866704560eb425d92b7083e043c06f88df015908c6020822b080637c4113813f01de00245468b59183e242c4998234845701040778227027e002419a822b04622a3408e81f116b21ff44858235931e24dc598423181a62d7454a8c21121624cc59b89371329010609f822d008230ec3339167185108b61d58826844f01041138b0084570c246e1422781de2bc457c83850976034c201921d0c9a3a0426180f1044e022c4e34227801228d210ec0f101150106020821d0b922be210ec041043a0eac578421d8082187409f802b09220ec457540418c3a04fc02084910762079c0158c30808304fc8d28385007a100c1d683ab073a010433385c9178a002454a8c430f964ef420a81bd81e2061e05e84c2808337c40028b59186200f430e8bcd193607246f88349001e061c4988c2f131e010427b41878cfe0af40de81f305f904fe8d28385027e101420183ab043a061c11380050b92002454a4227890e1b920c3c487030e19ac1ab80f124e5061e475924b0012061c15e822701d20fec2f3811d05b23fc47f6872709960c1a113c0092496061c15e804f11d60fec0458189033a0ac406c8139112a1c9c8e38733038e4bbc01f421d827e0eac2438af915e21724580413fa34a04fc1ab92fd215210c4078864d0976142c71d8009001e087433b848505be3ea44ea930311021f7c33b822103e2089c5168aeb137e01e40e68343126a41ca113c0d303d628ac55889bd17ae3d7210ec13f06ae10c497e850b234a087457c822183e2047480682091d19087609f8e3b06ae42a421886530a16469401580d3043a1584036848b04fe0c845b38b3d16020cac2c2421d876230ea09fc563234a23ac10d802b0cee0e6409f80090f0a0e941db800f043a4bb424e8035123a037c0f881eb01b23edc8a284150365087633b88eb234a162c2fe80d91f6e1f7c3c181f103d6451483a8f5d082a091405e824b02e21ad210dc8eb01a6492a102c67707623ae20fbc335043607dc75f820920b6440a0fbc335043607dc102905b1d75086e19a8ec30ac6443c106905b220d08667da85231fe5085e8858ebd025231f210ac53d022d084e05e80ae802f0fd400b4211878e005a107c3e5002d08361f4801684130fac00b420587ce005a0fdc387002d07e61f1801683ef0fcc00b41f189e2005a0f5c3c9002d) (q (ReplayFast.packedGroup 6 0x8540d54029810200f428c802880d700248c981710c22003c06c88eb010201ac29d8215042611a4003856b0102085429d8213081a17bc3e080ad01ca19ac25481010f620e7c269901280d700248c9866b001e156408b402991d6020401e806b07320f640f5802880ff464c08b80f912660bca026c0d91e8601347af405180fe014424c932e813f03640e082150caa456c20a8124813b459c08b409b806a054c0094065817a019204cd1930ede166202ec0ff00b9020609b808105e5024e4ae83310db204da047c66b013902260e6859880cb0194009401783d600ac00b4053a20a410c2919100802706cc3f98012800f00248c980070cd61fdc8f7805301f1020e0a7801281032894083407d85aa0564047897080e7199c6cb87f680a3014406d406581be056c0f18118809f0264345404d882a035a00ac007002a0282023c0890365005600491932496011c0e6802f024a01341e680150f7d01369258047039a00bc2c187bf0b6e079c1c28e7b0301011e0038598806702f405681b30982066c9b0402f800e0352010c14f0641007605080078012464c032819d12ba001c19486d8800f00740a78499003a053c09a81af249600bc18f82bb1b76001c06c86670ad21ec43cb8020805f00740a78135035e492c11280d90ad2001c04987c50f3600868bf8124803b1a7c0d7924b0cce013c00e83230642089415d80d90ad201c404987c11b761dc200ec065033a00740ca804f04fe076a00ec065033a00840d7924b00e601f4239818d005e0134019801d01b2011c0828124808f0194039807d033a008423981af031a00bc0268033003a0024027804725fa0c2c13f8125039e105410b82710129011e34f806500e601f40ce802108e606bc0c6802f009a00cc00e8009010605cc8148057008e09641a4830b106500be0178103003a027a03ec69f00e20ca4032819d035e492c333807d0102481c5a6408180ca06bc0ce924b0cce0e44040407d80ca0674041804f00421a7c03b81af2496374c13f83490bce0aec329865d06da0a2c06c81cf012a070c1e083711b7612642e3841b07f601f2049d2110249020e0cc806480fb06bc9258009232606044a0810680e701940cc865f00ca06746e9404f8d3e001c02780630026194432f8082809f01940ce802100e6066402781c5036501ce1918321045e197c2b6819b0025013e032819d004206bc003869f00ee492c333819b0fe6479c0ca9389070203346e9828b0ca60f342e3804f02e234ca032c07300ca0164092811700fa06cc009808d88d606c203ec1af2496124c05e8dbf020d01ce02c8067822e03640928415062204da032c14f026a016409280d9082a045c10a84ed2529018e0a781ba80bb02ac4b34053912a0bca028c7b301260562020d2fd0841007e08082d8801f002400f9193003e003c9de82f2804b00248c980238202470200fc19d0d7638ec94b83090012003c0898f9f003e3e5c37f8f990412224473b401f83f245747cc400f833a0024007854c80373bac2378e9a801f38ec0ce8009232603dc07c400d8046003434190a9001e03bc116400f801a008c34190a920b6003c06492970349003e006801f0036014401186832152003c012885f111a107c04f80530082123a029c85f028a06140ea4025801a007c00d805100461a0c19a90a9001e16f42e1828d00a6002494b805d242e01cc30e921d23ee18ac10387ff006a3edc11e817b077a12fc01280b9015e10cc226804101ce05141a18161125e04ac031806500ce01be76682092249019e0af84c501f6148c8658f5904d2062a032d02f20763ca41348eb680c73db47d284d71f45017602e839d17a1017627b850d0ae9014e0198053113e026c56f405180460034341800f093a416c354401f801a008c341921f003d010622593a11765007e00680230d0642a40d3401b801a0eb4011868321520ecc94b8576801b008c006801b003e0eb41d983b72012492c82d800903ce1e1402881f30cb2010415e819d007e04e4438873480a3003c0598aae803f002400f40418036179c020401f801a007c1d883ab2012008c49487df074a006c00780650916119423184671cc217045cb87c9015e07fc38b8035040a0cd4028831f00ba06740df89f701e212fc0fb820b040e0524259871501d5017619885e710cd0146011846308ce170438b87c9003600341d583b1191e402477480df0891007e7db80512496007c0f383f700460e1402e924b03ce398420f80f1001200f4062924b0cce023c0c893bd01d63b14071405d87ee0e74201801b080a008c00784f703fe17040ce85e70fd10146925801f03ce008c00d839d08061014007805100ba13da028d24b070a002402881c70f7e464a028c0230036492c00f81e707ee014473086bc80a3006c925801f03ce11ec1fb80091966100c20284bd021e037c07080dd0366003c028821700fa08642f9812910f9014600785e70562014202ec19d03fe074c10f40518632172a00fc00d0799006e00d800d003e12441d9843f045a492c0ba802320b63984013823b0a7a2064925401f87ee0eb40118e61070a0034116801b027e492c06c803d024a199c594401b88c60324006822d24960cd400d84bf09b2007c0f382210cb1007e1ce80c9003612fc02d802308c6119c2e0800f03fe13dc0d0401b8046118c23385c1001e) (ReplayFast.packedGroup 6 0x31c49b6896d068613d468b403b8006001c0778c1f17ce002c0048042802f2f9c541802701562692003c009000e0e1400b8c1f1852079c9d18c24800f003c6148017183e079c5a98a83000e280c3d787cd22dd001e003849126ee317200bc00f1852001c01d8b53150619ac3a486a10ed61b043988049070a07c400b8c21125200348b78a028093241c124877915060b7402580f103b2028201dc007150630a45f3803b00860e149f581ed0bf6280c7868c210056003c6148b530cd61f443028c2480872f9c541866b0fee47f4055919480772f9c5418c1f00161ee2003ca831312001c02e8014800f003c4c4800716a500e637f8ea0800f001c0f880f7007200ec39786ed0c4604b201dc89515d100e60f880f70ab6030489d8de50f4a1e9c3d1826d02f21bec39486eb02d2225407982dd05b20b041878bdd0266034401c833b048e18f431f87470e8a4d64382812f24f64bd40d481d103f608441b78143081e010a003c007009200ec001800f152a07ac54e802b03e2069c76a850b07b6453201dc003001e012454a8007153a0b3454685c9034e000c1668a8d0a1a00ec4c1838511b101260018049059a14b4546806715050126001800700921a0c8548490809301243788002809307c4541855b08721e949138a8c808f003c524403ba7462a62003c003000e2a0c07780671519001e001850b090a121c003800280530d5c001401595ae002453982bd0a9a4702007c003005237c426f8d5b000600540078be7005219ac01d4041811a19540a783210cbe06ca017c00b134900a6001802f0cd2002401486bb150600ee6f884df243100de0538a528067028c51a402f801200545394029800600546f8800f0a25009e0ab8a828047206c00140158006008c00180151be2143471d802703420adc4b44027800637c400a8e3b166a487c3289297061214343208924802b000c1848014804b016401d40158006009c6f8850d1c7600546a78049126e2ccc4d78814802b000c40d8df10e06009490b8651098e3824196850d1c7612444b484411902084c0b580150129009e00180251be2143432b8041098d00960018023806e000c18480031c7637c4286881b1122370c362401982d6069a00ac617041e014a009c4ed09ce2f9a008d1b30005001e077929305bd000e04080070006177413940038012000c4ae8007002219dc0124011802a004400980250032464c08b866b003b009c90c4019810202f401180071a8238cc2b985710746464404d80648027005404080070032004c0b5818701760eac28c4019810200540098011003a00646498186803302040098015017a03940088003003a001c01181670032157c0b5816d042602ec5bf842b0dc2032c11c82b900d1004e00a8011010202f405681b30026067c7b381f509810076040801d035a053c2af803280330204003801916fe03c40e385b7232500660408015017a00640c38029029a02fc0d9846b03e900a60408007002a02f401181d68033020400a80bd0032008e04280468033020408181d7000d005600880250932001c33b8215232619ac0268124802300440178019002a02c200cc007016e020200ac011003200543c2866b005e008c09c4015802a020401e8051000d006600c802880a300ac09e402987861e1200cc75324e90056360916e8023166408d9193011e0bca003d24b0cce027400c8487002203e400a8599000e002408d86d323250056014801180a200540408019002201ac08b800900c2464c09283c323821dec0788f07070a10dc06c4051802a020400c806b022e00248c9850900a2046c0de830f0e4e1ccc73f82f280d7492c033d2270f4a13b42ad4035832601da00fc1931d01006600c8003066200248c98067006a0144008924b024a04143df86c3003d019e08d80198012464c9258067000e004403e81050031019e0038598806b00d40038015001200a4075817d00cd00a6014805080cf0044925878302a2079c08280728023020401e8011022e009c925866724310046033800923260044003806a80cf0024001895d090a0092008c13700a2005416a924b0236018400888570b310146001895c806b000c0494029801203e492586670045009604c83cc80471a843ab870124ea02a43c2401f8b32492c0e681368007003c00f8003042a00248c98117004e205a00fc081007a019c001c0510012020405e801f000603648c98101004603c426383850756492c04488ae8007020400f80bd004a03c4263839d070a00a40049193037a101c439803d00060d149258051020211b406c8013029a00d445781c705620dd2012c051004901ae11880f8803f002400f866b2325007e04080bd00a2002435091930e6207a400f4051803a00a2026d18f01b100a6004807e8007020401480030b32022c0358029056e0204001800f01b223ac0048c070bea37d47a58da70c1a06d4921831303be26ec23e8c8102ce2084109821500a20132045c00f0012492c045801d2326073450d80ce81170024007807e80d700a42418081016e086c92593910006036400491930202284c2cc40298052003c08b40298012003c014806b0116137c96b9192811718440b884910166079404584ed1505022e04088eb0cd6022c04f8197073a3f7c00e874a8117020405e81bd09820e141d5808b249502ce0408d5122c2))) (q (ReplayFast.packedGroup 6 0xc01380130049005e00b8007006e000c01683290a9a033c51a8a83004b1cdc0124037946a000c00b8329000e153406784f500322a7408e8001152a0074045807f0ca6407c18f801107423f3c2d09020803b00ac2b188b6802f005c00cc0030dcd005e51a8019002e2a74000801d014e05dc4e6807f024630cc03f8123023a3f9c30f9020803b006400b807f146a048c6554017946a048c0008a83005a005c0598a9d008e00dc00e811d200100de091811d200500b60018012803328d40918001153a2a54015811d03d6400406b9010800f001c00480188053000c53940258042197c0208082803b187c021401b800600da00cc0030cf629ca003c003277a001c56b400f80061f840458012800f139c9c24003800e0064001804900d60092001c001001e000a00cc001001e0064001c4c10986000c37f801a80330124030400f800e1944049807d00d600940304007805a001c2a9808d036202e4091800f0002019c1ed8585003214f4056880f042500660149125226a1b840fc911c801f001c00480cf0cd6003c04e80a10039003e00080070aa600240678019001e00f4063809b01a602341ed8e4100e20aa404c4019800e154c2198039011a00640358b8e8033001c27680010aa602342a581b10006006406380cb229500e621980070aa600ec060402980de44d2006c0090095001e00380a30092003400080070146012401c807d0052194400d84c0805b01ac006c0030059001e033800700d603a4035807d0ca213041fb800d09a1001e02280068097118c043404580ce0112016c02d0981011602480010ac203a42c284630191010e1aa855a807701ac46c80848017002c2b380ab080100c633587da8007000c261802d8ca201f2001c001234a10140014011821a0042011c0770021000e001808f00da02b2001c01b073a00f40e080110006082c03684310002023c03e8c9f0ca603340bb83208007006c01e8e93004602842188001001a023c036817f005a11f42438061017224dc00b810b0006186c061809901a208e4491402d807a01f4329808f014202d400480010c2201b4218802d013e1a5c05f8203064e0332016c011000218447498431008a066430080810b96081c06640238c9a01f200dc05b001200b400d83b125fa00c41508097004500c604780ac805b05ac678401b805a4bf425e843f001a023c036801b036500b697e8009097a4c7c16f816b03660a84011c00d003705fc00d820d0045000602180bb0086158c01d80c10076010c289808d017201cc02c802d0bee06c402588c3015a00040529029008a04ec16440018012114420681110062229400083390b4e1bdc0fc86b6809702340168017244a01d2016c02d0077010c01d806b09be0134004806b0095013600484b5243100ee062856f0076022479d80b480770314016c0b7008500660c380190159008e8a391510a46413a008c1230022193c02e401180120144011801100d6071c26f802d01e216dc4b38a72805b00b406a805103c200ec9d4806103ba060c058403b805a01442c5803a8047008c016805103c2031406a8053269e0132029d17900a300b4011805100a64bb42ca8891122d014e028802d01aa03142fd849080a300b406280d5002201442fe805d0c9e16442038223015202c2028c02d0046004497682e70b290136032892480970154541403b865a0172016c02d0076008c06a81eb009a2bc4069804b220d01360f5811d1fda012e04683da805b00ec01680d500220024035804b15062a3451a8a731216047406c803314823fd429d853d12ae172403180911539012e008806b00964c6456b404b8012004403584b501aa00b401d82bd0ec628944be8be717e2242c2b3805d164e12dc3298017004100ee0118011001200ec0358bf915f2289454a403b805a008c06a8af9000e002454a8011023a242c4998513166e265401d8ff3019606b2016c05300460354004811d1a220044026804b008e014415e8567096e00b4034806b017a07ac0578fec81b312548238e7081af029c1ed40d58ac60042057c6e315b602ba068c53f0c2608a4066c0670199033e5658046819b161404d81312149003e0078ac8819714f400340c98452152c25084c0801f003c58d40038f02000a063c00f0465031607780028183003c2bb40bf801e2c2a05dc00f05f102e6007932c816f003c2ba40b5801e072a059c00f0b1902c600781a48153003c18140a7801e09fa051c00f12d901b6007806c81430b34001409f801e2d5204ec00f1261026e00789348133003c4974095801e228a049d0a90005023e0078b5a811b003c7c9408b9306000a044c52d0005021690e80028103003c6e9407f8a1e000a03ed1f7000501de348800280e71a0c001406b8a1a000a034c00f1699019e007834280cb003c15c4061801e069a02ed2170005014e0078ab280a3003c5ac404d801e2d72025c00f16a50126285800280871bcc001403b801e13ea00fc14f064500660078018802f003c6434007801e000c5a9800701de307c333803b01a63084379800909be30945748a830ad20af400b811d0ffa262449b8b2d0a5602d45018499003d005e5f3800b002d00ee001800701de307c021810517760e1401d8ae90b1e04746958d4e808700ec0048a83000e07c45748003001e03bc60f8277023a280c3fe85f91312) (q (ReplayFast.packedGroup 4 0x3c00980d30016000c2b382bd000e165c335805f002e27d401a807b096e2f9a00ac0fd01560af401740138006001c00884870025004600680050022000c003800f000a003415e8069002e005481b91fe802b000c03c8094801f000c006801d000a003c5f8801181fa0af408e8f3d0dd204b2007c00309ce2fc2006c00315ae4c64002c003000a003454184f90052156c6a587a4801b000c00380c5000a07c400680150022006c00c800f02c500660018b0f002900462428006801b001c2428003000a07c400380c5001a01e41bf800f14b900360018007018a001400d83b903e2033c033911f1c0e446c01180010022425400691190b4a4f743d64005803a000c0238007003e2a0c0028a73146a0064019890b0e6e255c5208035028d007e2438006803b0314003401780060052007c4950156013a003c009002e00c40018007002e03f456b811d057a153460180690cd603c473f91ff007e2c9c194802500ae13d400f8499003a0c7c007808917f20e840108413204d008624c866b0b3a33ea007c003000e005c07e8ad7023a300c3f0800f00e6008c5fc802b116d003e00180070a9a005c07e8ad700d239fc59382bd23fe0ca4601800f00490076329800f8006022c0078ad7023a000400e8bf8803f008400f814f0cbe05cc96181b2804b) (ReplayFast.packedGroup 1 0x1c001802d090e0002001c00900210006004801d000200140058002800b00140058c31002a2be2001c00317f1002e002800d057a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39068 : (runProg 6 (evenMask 217) (s39068,get4 s39068 0) p39068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h63 h64 h76 h80 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39068 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3966,(R Z7263 u116 116),(R u1 Z4 1)⟩,⟨(R u84 Z950 84),Z5296,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1853,Z5786,Z1853,Z1853⟩,⟨(R Z2821 u117 117),(R Z6566 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4350 u91 91),Z7577,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),Z5401,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2067 104),(R Z5992 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6752,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z472,Z4664,(R Z7748 u28 28),Z472⟩,⟨(R Z1365 u28 28),(R (R (R Z5507 u63 63) u91 91) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2259,Z6168,Z2259,Z2259⟩,⟨Z3458,Z6894,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5035 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z5683 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2581 u54 54),(R Z6410 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3708,Z7084,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4114,Z7289,(R u65 Z24 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5315 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1897,(R (R Z5846 u63 63) u127 127),Z1897,Z1897⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6604,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z291,(R Z4406 u117 117),Z7612,Z291⟩,⟨Z1206,(R Z5423 u91 91),Z1206,Z1206⟩,⟨(R u121 Z2117 121),Z6032,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6799,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4706 u63 63) u127 127),Z7776,(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1496 u94 94),(R Z5547 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2308,Z6210,Z2308,Z2308⟩,⟨Z3546,Z6919,Z3546,Z3546⟩⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R Z5193 u91 91),(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨Z1743,Z5705,Z1743,Z1743⟩,⟨Z2620,(R Z6454 u28 28),Z2620,Z2620⟩,⟨Z3756,(R Z7136 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,(R Z7354 u28 28),(R u1 Z40 1)⟩,⟨Z1077,(R (R Z5339 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u104 Z1953 104),(R Z5864 u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6648 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4504,(R Z7646 u28 28),(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),(R Z5454 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2183 u110 110),Z6076,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3335,(R Z6845 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z623,Z4921,(R Z7815 u116 116),Z623⟩,⟨(R Z1600 u91 91),(R (R Z5597 u63 63) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u43 Z2412 43),Z6264,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3595,Z6978,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5218 u91 91) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5741,Z1763,Z1763⟩,⟨(R Z2662 u116 116),(R Z6494 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3805,Z7209,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4307,Z7506,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),Z5371,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5954,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2964 121),Z6708,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4576 u117 117),(R Z7696 u28 28),(R u65 Z421 65)⟩,⟨Z1317,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1317,Z1317⟩,⟨(R u43 Z2243 43),Z6124,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3386,Z6868,Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R (R Z4965 u63 63) u91 91) u127 127),Z7850,Z657⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5648 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u104 (R u80 Z2489 80) 104),Z6366,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3641,Z7031,Z3641,Z3641⟩⟩,⟨⟨(R u84 Z903 84),Z5256,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1820,(R Z5770 u117 117),Z1820,Z1820⟩,⟨(R Z2690 u20 20),Z6530,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3858,(R Z7238 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4062 u91 91),(R Z7270 u116 116),(R u1 Z10 1)⟩,⟨(R u84 Z999 84),Z5301,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1862 104),(R (R Z5822 u63 63) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2848,Z6576,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4362 u91 91),(R Z7590 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),Z5405,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R Z2078 u72 72) 104),Z6002,(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨(R Z3092 u64 64),Z6757,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z484,Z4674,(R Z7753 u28 28),Z484⟩,⟨(R u84 Z1438 84),Z5513,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2279,Z6184,Z2279,Z2279⟩,⟨Z3500,(R Z6899 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5041 u63 63) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1720,(R (R Z5692 u63 63) u127 127),Z1720,Z1720⟩,⟨Z2596,Z6420,Z2596,Z2596⟩,⟨Z3715,Z7104,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4196 u91 91),Z7308,(R u65 Z28 65)⟩,⟨Z1044,(R Z5320 u91 91),Z1044,Z1044⟩,⟨Z1919,(R (R Z5851 u63 63) u127 127),Z1919,Z1919⟩,⟨(R u104 Z2907 104),Z6618,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4418 u63 63) u127 127),Z7622,(R Z295 u72 72)⟩,⟨Z1212,(R Z5428 u91 91),Z1212,Z1212⟩,⟨(R Z2131 u107 107),Z6048,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3317,Z6811,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z555 12),(R Z4714 u117 117),Z7781,(R u12 Z555 12)⟩,⟨Z1553,(R Z5562 u117 117),Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6226 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3564,Z6923,Z3564,Z3564⟩⟩,⟨⟨Z811,Z5200,Z811,Z811⟩,⟨Z1750,Z5710,Z1750,Z1750⟩,⟨Z2629,Z6462,Z2629,Z2629⟩,⟨Z3762,Z7155,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4260,Z7363,(R u1 Z45 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5351 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1960,(R (R Z5868 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u121 Z2952 121),Z6660,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4528,Z7653,(R u71 Z331 71)⟩,⟨(R u121 Z1268 121),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2188 u110 110),Z6092,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3351,Z6850,Z3351,Z3351⟩⟩,⟨⟨Z629,(R Z4933 u117 117),Z7822,Z629⟩,⟨(R (R Z1604 u91 91) u127 127),Z5614,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2449 u107 107),Z6281,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3610,Z6983,Z3610,Z3610⟩⟩,⟨⟨Z869,Z5223,Z869,Z869⟩,⟨(R u43 Z1773 43),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2667,Z6502,Z2667,Z2667⟩,⟨Z3824,Z7218,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4311 u63 63) u127 127),Z7518,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),Z5376,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z5962,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6714,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4586 u63 63) u127 127),Z7727,(R u65 Z428 65)⟩,⟨(R Z1337 u94 94),(R (R (R Z5493 u63 63) u91 91) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u43 Z2247 43),(R Z6132 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3433,(R Z6879 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4990 u63 63) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R Z5652 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6378,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,Z7041,Z3649,Z3649⟩⟩,⟨⟨Z907,(R (R Z5267 u63 63) u127 127),Z907,Z907⟩,⟨Z1827,Z5774,Z1827,Z1827⟩,⟨Z2732,(R Z6541 u28 28),Z2732,Z2732⟩,⟨Z3863,(R Z7248 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4080,(R Z7276 u116 116),(R u1 Z16 1)⟩,⟨(R u84 Z1007 84),(R (R Z5306 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1874,(R (R Z5831 u63 63) u127 127),Z1874,Z1874⟩,⟨(R (R Z2872 u117 117) u127 127),Z6590,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z265,(R (R (R Z4368 u63 63) u91 91) u127 127),(R (R Z7595 u28 28) u116 116),Z265⟩,⟨Z1177,Z5409,Z1177,Z1177⟩,⟨(R u104 (R Z2082 u72 72) 104),Z6014,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z3107,(R Z6762 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R Z488 u76 76),Z4686,(R Z7765 u28 28),(R Z488 u76 76)⟩,⟨Z1459,(R Z5528 u117 117),Z1459,Z1459⟩,⟨(R Z2289 u107 107),(R Z6193 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3517,Z6905,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z748 71),(R Z5047 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z5696,Z1729,Z1729⟩,⟨(R Z2610 u116 116),Z6434,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3722,(R Z7118 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4224,Z7320,(R u65 Z32 65)⟩,⟨Z1054,(R Z5324 u91 91),Z1054,Z1054⟩,⟨(R Z1923 u117 117),(R (R Z5856 u63 63) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2935 57),Z6626,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4464,(R Z7633 u28 28),(R u7 Z305 7)⟩,⟨(R u84 Z1219 84),(R Z5437 u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2157 u46 46),Z6058,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3321,Z6818,Z3321,Z3321⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7792 u116 116),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨Z1564,(R (R Z5576 u63 63) u127 127),Z1564,Z1564⟩,⟨(R Z2342 u110 110),Z6244,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3570,Z6959,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z827 1),Z5205,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1755,(R (R Z5716 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2652,Z6472,Z2652,Z2652⟩,⟨Z3778,(R Z7172 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4284,(R Z7393 u116 116),(R u65 Z65 65)⟩,⟨Z1106,Z5356,Z1106,Z1106⟩,⟨(R Z1975 u110 110),(R (R Z5872 u63 63) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2956 121),Z6670,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4544,(R Z7658 u116 116),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R (R Z5469 u91 91) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2198 43),Z6100,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3359,Z6856,Z3359,Z3359⟩⟩,⟨⟨Z641,Z4946,(R Z7830 u116 116),Z641⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5631 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6292,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3616,(R Z6997 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5234 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1797,Z5761,Z1797,Z1797⟩,⟨Z2672,Z6510,Z2672,Z2672⟩,⟨Z3829,Z7224,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,(R Z4322 u91 91),(R Z7530 u28 28),Z141⟩,⟨(R u7 Z1141 7),Z5380,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z5976,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6724,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,(R Z4634 u117 117),(R Z7738 u28 28),Z440⟩,⟨Z1353,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1353,Z1353⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6144,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3441,Z6885,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z689 80),Z5006,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1689 65),Z5661,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z6392,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,Z7047,Z3665,Z3665⟩⟩,⟨⟨Z915,(R Z5273 u117 117),Z915,Z915⟩,⟨Z1834,(R (R Z5778 u63 63) u127 127),Z1834,Z1834⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6548 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3873,(R Z7253 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4096,(R Z7281 u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z1017 84),Z5310,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1888,(R (R Z5837 u63 63) u127 127),Z1888,Z1888⟩,⟨(R Z2876 u127 127),Z6597,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z270,Z4392,Z7599,Z270⟩,⟨Z1198,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1198,Z1198⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6022 u116 116),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R Z3121 u116 116),Z6776,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4696 u117 117),Z7769,(R Z492 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5540,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6202,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3524,Z6911,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1736,(R (R Z5701 u63 63) u127 127),Z1736,Z1736⟩,⟨Z2614,Z6446,Z2614,Z2614⟩,⟨Z3738,(R Z7130 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4236,(R Z7333 u28 28),(R u1 Z36 1)⟩,⟨(R Z1073 u117 117),Z5335,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5860,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z6638,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4486,Z7639,(R u7 Z317 7)⟩,⟨(R Z1232 u72 72),(R Z5448 u91 91),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R Z2162 u46 46),Z6068,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3326,(R Z6839 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z609,(R (R Z4729 u63 63) u127 127),(R Z7796 u116 116),Z609⟩,⟨(R Z1578 u63 63),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2347,(R Z6254 u28 28),Z2347,Z2347⟩,⟨Z3579,(R Z6972 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z847 65),(R Z5214 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,Z5736,Z1759,Z1759⟩,⟨Z2658,(R Z6486 u116 116),Z2658,Z2658⟩,⟨Z3799,Z7185,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4300 u117 117),Z7501,(R u65 Z69 65)⟩,⟨Z1118,(R (R Z5362 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R Z5914 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),(R Z6694 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4561,(R Z7688 u28 28),(R u1 Z392 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5482 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u43 Z2208 43),Z6114,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3378,Z6863,Z3378,Z3378⟩⟩,⟨⟨Z649,(R Z4956 u91 91),(R Z7838 u116 116),Z649⟩,⟨Z1637,(R (R Z5642 u63 63) u127 127),Z1637,Z1637⟩,⟨(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),Z6358,(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3620,Z7003,Z3620,Z3620⟩⟩,⟨⟨Z897,(R (R Z5246 u63 63) u127 127),Z897,Z897⟩,⟨(R Z1815 u107 107),Z5766,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2680,Z6522,Z2680,Z2680⟩,⟨Z3837,Z7231,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z194,(R Z4338 u91 91),(R Z7568 u28 28),Z194⟩,⟨(R u7 Z1148 7),(R Z5393 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2059 104),Z5984,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6741,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4648 u63 63) u127 127),(R Z7744 u28 28),(R u12 Z453 12)⟩,⟨Z1360,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1360,Z1360⟩,⟨(R u12 Z2255 12),Z6156,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3447,Z6890,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R Z5017 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z5668 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u117 117),Z6400,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3674,Z7056,Z3674,Z3674⟩⟩,⟨⟨(R Z942 u20 20),Z5286,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1846,(R (R Z5782 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u126 Z2813 126),(R Z6558 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3877,Z7258,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,Z7264,(R u1 Z5 1)⟩,⟨(R Z969 u91 91),(R (R Z5297 u63 63) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z1855 104),(R (R Z5787 u63 63) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2825,(R Z6568 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4352 u91 91),(R Z7578 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5402 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2068 104),Z5996,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z3046 121),(R Z6754 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,Z4666,(R Z7750 u28 28),Z473⟩,⟨(R u84 Z1431 84),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u12 Z2260 12),Z6172,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3489,Z6895,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5036,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1706,Z5684,Z1706,Z1706⟩,⟨(R Z2582 u54 54),(R Z6412 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3710,(R Z7085 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4115,(R Z7290 u116 116),(R u65 Z25 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5316 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1899,(R Z5847 u117 117),Z1899,Z1899⟩,⟨(R (R Z2900 u54 54) u64 64),Z6606,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z292,(R Z4408 u117 117),Z7614,Z292⟩,⟨(R Z1207 u20 20),(R Z5424 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2119 121),Z6036,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3197 126),Z6803,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4707 u63 63) u127 127),Z7778,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1497 u94 94),Z5548,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2310,Z6212,Z2310,Z2310⟩,⟨Z3547,Z6920,Z3547,Z3547⟩⟩,⟨⟨(R u80 (R Z808 u72 72) 80),Z5196,(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1744,(R (R Z5706 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2622,(R Z6456 u28 28),Z2622,Z2622⟩,⟨Z3758,Z7138,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4252 u63 63) u127 127),(R Z7355 u28 28),(R u1 Z41 1)⟩,⟨Z1079,Z5340,Z1079,Z1079⟩,⟨(R u104 Z1954 104),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2949 121),Z6650,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4506,(R Z7648 u28 28),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),(R Z5459 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2185 u110 110),Z6078,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3337,(R (R Z6846 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z625,Z4926,(R Z7817 u116 116),Z625⟩,⟨(R (R Z1601 u91 91) u127 127),Z5606,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2425 u63 63),Z6268,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3596,Z6979,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z856 65),(R Z5219 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,(R (R Z5742 u63 63) u127 127),Z1764,Z1764⟩,⟨(R Z2663 u116 116),(R Z6496 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3806,Z7211,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4308,Z7508,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5372 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5956,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2965,(R Z6710 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z422 65),Z4580,Z7699,(R u65 Z422 65)⟩,⟨Z1322,(R (R Z5490 u91 91) u117 117),Z1322,Z1322⟩,⟨(R u43 Z2244 43),Z6126,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3388,Z6871,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4977,(R Z7851 u116 116),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1659,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1659,Z1659⟩,⟨(R u104 (R u80 Z2498 80) 104),Z6368,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3642,Z7037,Z3642,Z3642⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5257 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1821,Z5771,Z1821,Z1821⟩,⟨(R Z2691 u20 20),Z6532,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3859,Z7241,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4064 u91 91),Z7272,(R u1 Z13 1)⟩,⟨(R u84 Z1001 84),(R (R Z5302 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1868 u116 116),(R (R Z5827 u63 63) u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2850 u63 63),Z6580,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z247,(R Z4364 u91 91),(R Z7591 u28 28),Z247⟩,⟨(R u71 Z1172 71),Z5406,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R Z2079 u72 72) 104),Z6004,(R u104 (R Z2079 u72 72) 104),(R u104 (R Z2079 u72 72) 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6758,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z485,(R Z4678 u117 117),(R Z7755 u28 28),Z485⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5517 u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2280,Z6188,Z2280,Z2280⟩,⟨Z3501,Z6900,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),(R Z5043 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,Z5693,Z1723,Z1723⟩,⟨Z2605,Z6422,Z2605,Z2605⟩,⟨Z3716,Z7107,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4197,Z7309,(R u65 Z29 65)⟩,⟨Z1046,(R Z5321 u91 91),Z1046,Z1046⟩,⟨(R Z1920 u117 117),(R (R Z5852 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u104 Z2914 104),Z6620,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4420 u63 63) u127 127),(R Z7628 u116 116),(R Z296 u72 72)⟩,⟨(R u84 Z1213 84),(R Z5429 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,Z6052,Z2136,Z2136⟩,⟨Z3318,Z6812,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z561 12),(R Z4716 u117 117),Z7783,(R u12 Z561 12)⟩,⟨Z1554,(R (R Z5565 u63 63) u127 127),Z1554,Z1554⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6228 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3566,Z6947,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),Z5202,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,Z5712,Z1752,Z1752⟩,⟨Z2631,Z6464,Z2631,Z2631⟩,⟨Z3763,(R Z7156 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4266,Z7367,(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5352,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1962 104),(R Z5869 u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2953 121),Z6664,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4530,Z7654,(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),(R Z5465 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2191 43),(R Z6094 u116 116),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3352,Z6852,Z3352,Z3352⟩⟩,⟨⟨Z631,Z4935,Z7827,Z631⟩,⟨(R (R Z1605 u91 91) u127 127),Z5615,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6284,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3613,Z6988,Z3613,Z3613⟩⟩,⟨⟨Z881,Z5227,Z881,Z881⟩,⟨Z1788,Z5750,Z1788,Z1788⟩,⟨Z2668,Z6504,Z2668,Z2668⟩,⟨Z3825,Z7220,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4312 u63 63) u127 127),(R Z7520 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),Z5377,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z5964,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6717,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4588 u63 63) u127 127),(R Z7733 u28 28),(R u65 Z430 65)⟩,⟨(R Z1339 u94 94),(R Z5494 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u43 Z2248 43),Z6136,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3434,(R Z6881 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u80 Z679 80),(R Z4998 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1677 1),Z5655,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2518 57),Z6380,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3656,(R Z7043 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z908,Z5269,Z908,Z908⟩,⟨Z1828,(R Z5775 u117 117),Z1828,Z1828⟩,⟨Z2735,(R Z6542 u28 28),Z2735,Z2735⟩,⟨Z3864,(R Z7249 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4082,Z7277,(R u1 Z17 1)⟩,⟨(R u84 Z1008 84),(R Z5307 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1876,(R Z5833 u117 117),Z1876,Z1876⟩,⟨(R (R Z2873 u117 117) u127 127),Z6592,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z267,Z4374,(R Z7596 u28 28),Z267⟩,⟨Z1182,Z5410,Z1182,Z1182⟩,⟨Z2083,Z6016,Z2083,Z2083⟩,⟨(R (R Z3118 u116 116) u128 128),Z6763,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),Z4688,(R (R Z7766 u28 28) u116 116),(R Z489 u76 76)⟩,⟨Z1461,Z5530,Z1461,Z1461⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6194 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3519,Z6906,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),Z5049,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,(R (R Z5697 u63 63) u127 127),Z1732,Z1732⟩,⟨Z2611,Z6440,Z2611,Z2611⟩,⟨Z3733,Z7119,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4226,(R Z7322 u28 28),(R u65 Z33 65)⟩,⟨Z1060,(R Z5325 u91 91),Z1060,Z1060⟩,⟨Z1924,(R Z5857 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2936 57),Z6628,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4466 u63 63) u127 127),Z7634,(R u7 Z306 7)⟩,⟨(R u84 Z1221 84),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2159 u46 46),Z6060,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3322,Z6822,Z3322,Z3322⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z4722,Z7793,(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1565,(R Z5577 u117 117),Z1565,Z1565⟩,⟨(R Z2344 u110 110),Z6245,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3572,(R Z6961 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z840 65),Z5206,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R Z5728 u117 117),Z1756,Z1756⟩,⟨Z2655,Z6478,Z2655,Z2655⟩,⟨Z3780,Z7176,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4286,Z7489,(R u65 Z66 65)⟩,⟨Z1108,Z5357,Z1108,Z1108⟩,⟨Z1977,Z5878,Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6672,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4546,Z7659,(R u7 Z340 7)⟩,⟨(R Z1282 u91 91),(R Z5470 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u43 Z2200 43),Z6102,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3372,Z6859,Z3372,Z3372⟩⟩,⟨⟨Z644,(R Z4948 u117 117),Z7831,Z644⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5637 u63 63) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6352,Z2454,Z2454⟩,⟨Z3617,(R (R Z6999 u28 28) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u84 Z891 84),Z5239,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1803,Z5763,Z1803,Z1803⟩,⟨Z2674,Z6512,Z2674,Z2674⟩,⟨Z3830,(R Z7225 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4328 u91 91),Z7535,(R Z164 u20 20)⟩,⟨(R u7 Z1143 7),(R (R Z5381 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z5978,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6728,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z446,(R Z4636 u117 117),(R (R Z7739 u28 28) u116 116),Z446⟩,⟨Z1355,(R (R Z5499 u91 91) u117 117),Z1355,Z1355⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6146,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3443,Z6887,Z3443,Z3443⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5008 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1692 65),(R (R Z5662 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z6394 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3666,Z7049,Z3666,Z3666⟩⟩,⟨⟨Z917,Z5275,Z917,Z917⟩,⟨Z1838,(R Z5779 u117 117),Z1838,Z1838⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6554 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3874,(R Z7254 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4100,Z7282,(R u65 Z21 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5311 u63 63) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1893,(R Z5839 u117 117),Z1893,Z1893⟩,⟨(R (R Z2877 u117 117) u127 127),Z6598,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z271,Z4396,Z7602,Z271⟩,⟨Z1202,Z5415,Z1202,Z1202⟩,⟨(R u57 Z2100 57),(R Z6024 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6777 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z493,Z4698,Z7772,Z493⟩,⟨Z1484,(R (R Z5541 u63 63) u127 127),Z1484,Z1484⟩,⟨(R Z2294 u76 76),Z6204,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3531,Z6913,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z794 80),Z5054,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1739,(R Z5702 u117 117),Z1739,Z1739⟩,⟨Z2616,Z6448,Z2616,Z2616⟩,⟨Z3739,(R Z7133 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4239 u117 117),Z7334,(R u1 Z37 1)⟩,⟨(R Z1074 u117 117),(R Z5336 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5861 u63 63) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6642,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4490,(R Z7641 u116 116),(R u71 Z324 71)⟩,⟨Z1235,(R Z5449 u91 91),Z1235,Z1235⟩,⟨Z2164,Z6070,Z2164,Z2164⟩,⟨Z3327,(R Z6841 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z615,(R (R Z4730 u63 63) u127 127),Z7799,Z615⟩,⟨(R Z1579 u63 63),Z5584,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2401,(R Z6256 u28 28),Z2401,Z2401⟩,⟨Z3589,Z6973,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z849 65),(R Z5215 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,(R (R Z5737 u63 63) u127 127),Z1760,Z1760⟩,⟨Z2659,(R Z6488 u116 116),Z2659,Z2659⟩,⟨Z3800,Z7203,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4302,(R Z7502 u28 28),(R u65 Z70 65)⟩,⟨Z1121,Z5363,Z1121,Z1121⟩,⟨(R u7 Z1995 7),Z5918,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6698,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4562,(R Z7690 u28 28),(R u1 Z398 1)⟩,⟨(R Z1312 u28 28),(R Z5483 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u43 Z2212 43),Z6118,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3382,Z6865,Z3382,Z3382⟩⟩,⟨⟨Z650,(R Z4960 u91 91),Z7841,Z650⟩,⟨(R u80 Z1638 80),(R Z5643 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),Z6360,(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3621,Z7006,Z3621,Z3621⟩⟩,⟨⟨Z899,Z5248,Z899,Z899⟩,⟨(R Z1816 u107 107),(R (R Z5767 u63 63) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2683,Z6524,Z2683,Z2683⟩,⟨Z3840,Z7232,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4340 u91 91),Z7569,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5395,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2061 104),Z5986,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z3022 57),Z6744,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z454 12),Z4650,(R Z7745 u28 28),(R u12 Z454 12)⟩,⟨Z1361,(R (R Z5504 u91 91) u117 117),Z1361,Z1361⟩,⟨Z2256,Z6160,Z2256,Z2256⟩,⟨Z3452,(R Z6891 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),Z5019,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z5670,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6404,Z2560,Z2560⟩,⟨Z3675,Z7057,Z3675,Z3675⟩⟩,⟨⟨Z943,Z5290,Z943,Z943⟩,⟨Z1848,(R Z5783 u117 117),Z1848,Z1848⟩,⟨(R u126 Z2815 126),(R Z6560 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3878,Z7259,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4058,Z7266,(R u1 Z6 1)⟩,⟨(R u84 Z997 84),Z5298,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z1857 104),(R (R Z5788 u63 63) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2826,Z6570,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4356 u91 91) u117 117),(R Z7588 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z5403,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2070 104),Z5998,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6755,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z476,(R (R Z4670 u63 63) u127 127),(R Z7751 u28 28),Z476⟩,⟨Z1433,Z5509,Z1433,Z1433⟩,⟨(R u12 Z2261 12),Z6180,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3491,Z6897,Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5038 u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1712,(R (R Z5686 u63 63) u127 127),Z1712,Z1712⟩,⟨(R Z2585 u54 54),Z6416,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3712,Z7095,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4116,Z7291,(R u65 Z26 65)⟩,⟨Z1023,(R Z5317 u91 91),Z1023,Z1023⟩,⟨Z1902,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1902,Z1902⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6608,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z293,Z4412,Z7615,Z293⟩,⟨(R Z1208 u20 20),(R Z5426 u91 91),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2126 121),Z6040,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z6806,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4708 u63 63) u127 127),Z7779,(R u12 Z548 12)⟩,⟨(R Z1498 u94 94),Z5549,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2313,Z6218,Z2313,Z2313⟩,⟨Z3550,Z6921,Z3550,Z3550⟩⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),Z5197,(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨Z1746,(R (R Z5707 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2623,Z6457,Z2623,Z2623⟩,⟨Z3759,Z7142,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4254 u91 91),(R Z7358 u28 28),(R u1 Z42 1)⟩,⟨Z1082,Z5349,Z1082,Z1082⟩,⟨Z1956,Z5866,Z1956,Z1956⟩,⟨(R u121 Z2950 121),Z6652,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4508,(R (R Z7650 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R Z5460 u91 91) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,Z6080,Z2186,Z2186⟩,⟨Z3339,(R Z6847 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z626,Z4927,Z7819,Z626⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5607 u63 63) u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2429,Z6272,Z2429,Z2429⟩,⟨Z3608,(R Z6980 u116 116),Z3608,Z3608⟩⟩,⟨⟨Z859,(R Z5220 u91 91),Z859,Z859⟩,⟨Z1765,(R (R Z5746 u63 63) u127 127),Z1765,Z1765⟩,⟨(R Z2664 u116 116),Z6498,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3808,Z7212,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4309 u63 63) u127 127),(R Z7510 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),Z5374,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5958,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6712 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4582,Z7701,(R u65 Z424 65)⟩,⟨Z1328,(R Z5491 u91 91),Z1328,Z1328⟩,⟨(R u43 Z2245 43),Z6128,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3390,(R Z6872 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4978 u63 63) u127 127),(R Z7852 u116 116),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5650,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6370,Z2507,Z2507⟩,⟨Z3644,Z7039,Z3644,Z3644⟩⟩,⟨⟨(R u84 Z905 84),(R Z5264 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1822,Z5772,Z1822,Z1822⟩,⟨(R Z2692 u20 20),(R Z6536 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3860,Z7242,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4068,Z7274,(R u1 Z14 1)⟩,⟨(R u84 Z1002 84),Z5304,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,Z5829,Z1871,Z1871⟩,⟨Z2857,Z6586,Z2857,Z2857⟩⟩,⟨⟨Z261,(R (R (R Z4366 u63 63) u91 91) u127 127),(R Z7593 u28 28),Z261⟩,⟨(R u71 Z1174 71),(R (R Z5407 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R Z2080 u72 72) 104),Z6006,(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6760,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z486,Z4682,(R Z7763 u28 28),Z486⟩,⟨Z1447,Z5519,Z1447,Z1447⟩,⟨Z2282,Z6190,Z2282,Z2282⟩,⟨Z3505,Z6901,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),Z5045,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,(R Z5694 u117 117),Z1724,Z1724⟩,⟨(R Z2607 u116 116),Z6424,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3718,(R Z7108 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4200,(R Z7310 u28 28),(R u65 Z30 65)⟩,⟨Z1049,(R Z5322 u91 91),Z1049,Z1049⟩,⟨(R Z1921 u117 117),Z5854,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u104 Z2920 104),(R Z6622 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R Z297 u72 72),Z4452,(R Z7630 u116 116),(R Z297 u72 72)⟩,⟨(R u84 Z1215 84),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2145,Z6054,Z2145,Z2145⟩,⟨Z3319,Z6815,Z3319,Z3319⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7785 u116 116),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1556,(R (R Z5571 u63 63) u127 127),Z1556,Z1556⟩,⟨(R (R Z2320 u46 46) u61 61),Z6232,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3568,Z6955,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z817 1),Z5203,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R Z5713 u117 117),Z1753,Z1753⟩,⟨Z2632,Z6466,Z2632,Z2632⟩,⟨Z3775,(R Z7168 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4274,(R Z7368 u116 116),(R u65 Z63 65)⟩,⟨Z1103,Z5353,Z1103,Z1103⟩,⟨(R u104 Z1963 104),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2954 121),(R Z6666 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4539 u117 117),Z7656,(R (R u71 Z333 71) u72 72)⟩,⟨(R u121 Z1271 121),(R Z5466 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2194 43),(R Z6096 u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3353,Z6853,Z3353,Z3353⟩⟩,⟨⟨Z632,(R (R Z4936 u63 63) u127 127),(R Z7828 u116 116),Z632⟩,⟨Z1606,(R (R Z5616 u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2451 u127 127),(R Z6286 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3614,(R Z6990 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z882,(R Z5231 u117 117),Z882,Z882⟩,⟨Z1792,(R (R Z5751 u63 63) u127 127),Z1792,Z1792⟩,⟨Z2669,Z6506,Z2669,Z2669⟩,⟨Z3827,Z7221,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4314 u91 91),(R Z7527 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5378 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z5968,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6719,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4624,(R Z7734 u28 28),(R u65 Z431 65)⟩,⟨(R Z1340 u94 94),(R Z5496 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6138,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3437,(R Z6883 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u80 Z680 80),Z5000,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1678 1),Z5658,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2524 57),Z6386,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3661,Z7044,Z3661,Z3661⟩⟩,⟨⟨Z909,Z5270,Z909,Z909⟩,⟨Z1832,Z5776,Z1832,Z1832⟩,⟨Z2738,(R Z6544 u28 28),Z2738,Z2738⟩,⟨Z3866,(R Z7250 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4084,Z7279,(R u1 Z18 1)⟩,⟨(R u84 Z1010 84),(R Z5308 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1879,Z1879⟩,⟨(R Z2874 u117 117),(R Z6594 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z268,Z4384,Z7597,Z268⟩,⟨Z1196,(R (R Z5411 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6018,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6769 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4690 u63 63) u127 127),(R Z7767 u28 28),(R Z490 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5531 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6196 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3521,(R Z6907 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5050 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,Z5699,Z1734,Z1734⟩,⟨(R Z2612 u116 116),(R Z6442 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3735,(R Z7128 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4228,Z7323,(R u65 Z34 65)⟩,⟨Z1070,(R (R (R Z5326 u63 63) u91 91) u127 127),Z1070,Z1070⟩,⟨Z1931,(R Z5858 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6630,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4468 u63 63) u127 127),Z7636,(R u7 Z315 7)⟩,⟨Z1223,(R Z5444 u91 91),Z1223,Z1223⟩,⟨Z2160,(R Z6062 u28 28),Z2160,Z2160⟩,⟨Z3323,Z6826,Z3323,Z3323⟩⟩,⟨⟨Z599,Z4724,(R Z7794 u116 116),Z599⟩,⟨Z1574,Z5578,Z1574,Z1574⟩,⟨(R Z2345 u110 110),Z6248,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3574,Z6962,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5207 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5730,Z1757,Z1757⟩,⟨Z2656,Z6480,Z2656,Z2656⟩,⟨Z3782,(R Z7178 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4288,(R Z7491 u28 28),(R u65 Z67 65)⟩,⟨Z1112,(R Z5359 u117 117),Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z5890,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),Z6690,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,Z4548,Z7672,Z387⟩,⟨Z1288,(R Z5471 u91 91),Z1288,Z1288⟩,⟨(R u43 Z2202 43),Z6104,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3373,Z6860,Z3373,Z3373⟩⟩,⟨⟨Z646,Z4950,(R Z7832 u116 116),Z646⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5639 u117 117),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6354,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3618,(R Z7000 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u84 Z892 84),Z5241,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1813 u107 107),(R Z5764 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2677,Z6518,Z2677,Z2677⟩,⟨Z3833,Z7227,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4330 u91 91),Z7548,(R u84 Z183 84)⟩,⟨(R u7 Z1145 7),Z5390,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2057 104),Z5980,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3018,Z6731,Z3018,Z3018⟩⟩,⟨⟨Z450,Z4644,(R Z7740 u28 28),Z450⟩,⟨Z1358,(R Z5500 u91 91),Z1358,Z1358⟩,⟨Z2253,Z6148,Z2253,Z2253⟩,⟨Z3445,Z6888,Z3445,Z3445⟩⟩,⟨⟨Z705,(R (R Z5011 u63 63) u127 127),Z705,Z705⟩,⟨(R u65 Z1694 65),Z5664,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z6396 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,(R Z7051 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5276 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1839 u40 40),Z5780,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u126 Z2809 126),(R Z6556 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3875,(R (R Z7255 u28 28) u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4108 u117 117),Z7287,(R u65 Z22 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5312 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1894,Z5841,Z1894,Z1894⟩,⟨Z2878,Z6600,Z2878,Z2878⟩⟩,⟨⟨Z272,Z4400,(R Z7603 u116 116),Z272⟩,⟨(R Z1203 u20 20),(R (R Z5416 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2102 57),Z6026,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6794,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z4702,Z7773,(R u43 (R u12 Z503 12) 43)⟩,⟨Z1487,Z5543,Z1487,Z1487⟩,⟨Z2295,Z6206,Z2295,Z2295⟩,⟨Z3534,Z6914,Z3534,Z3534⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5055 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1740,(R Z5703 u117 117),Z1740,Z1740⟩,⟨Z2617,Z6450,Z2617,Z2617⟩,⟨Z3741,(R Z7134 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4240 u117 117),(R Z7343 u28 28),(R u1 Z38 1)⟩,⟨(R Z1075 u117 117),Z5337,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5862 u63 63) u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z6644,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4494,Z7642,(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R (R Z5450 u91 91) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,Z6072,Z2171,Z2171⟩,⟨Z3331,(R Z6842 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z620,(R (R Z4731 u63 63) u127 127),(R Z7801 u116 116),Z620⟩,⟨Z1581,(R (R Z5585 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u43 Z2402 43),Z6260,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3591,Z6975,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),(R Z5216 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,Z5738,Z1761,Z1761⟩,⟨(R Z2660 u116 116),Z6490,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3801,Z7204,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4304,Z7503,(R u65 Z71 65)⟩,⟨(R Z1123 u94 94),Z5367,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1996 7),Z5930,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z6702 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4563,(R Z7693 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5485 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u43 Z2213 43),Z6120,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3384,Z6866,Z3384,Z3384⟩⟩,⟨⟨Z651,(R (R Z4962 u91 91) u117 117),(R Z7842 u116 116),Z651⟩,⟨(R u80 Z1640 80),(R (R Z5646 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u104 Z2485 104),(R Z6362 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3632,Z7018,Z3632,Z3632⟩⟩,⟨⟨(R u84 Z901 84),Z5251,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1817 u107 107),Z5768,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2688 u20 20),(R Z6526 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3841,Z7234,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4344 u91 91),Z7571,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5396 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2062 104),Z5988,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6745,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u12 Z456 12),Z4652,(R (R Z7746 u28 28) u116 116),(R u12 Z456 12)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u12 Z2257 12),(R Z6162 u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3454,Z6892,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5020 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R (R Z5671 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2564,Z6406,Z2564,Z2564⟩,⟨Z3677,Z7062,Z3677,Z3677⟩⟩,⟨⟨(R u84 Z944 84),(R (R Z5291 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 Z1849 104),(R Z5784 u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 Z2816 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3879,Z7261,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4060,Z7269,(R u1 Z7 1)⟩,⟨(R u84 Z998 84),(R Z5299 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1859,Z5821,Z1859,Z1859⟩,⟨Z2828,Z6572,Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4360 u91 91),(R Z7589 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5404 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2073 104),Z6000,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3071,Z6756,Z3071,Z3071⟩⟩,⟨⟨Z483,(R (R Z4672 u63 63) u127 127),(R (R Z7752 u28 28) u116 116),Z483⟩,⟨(R u84 Z1435 84),Z5510,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u12 Z2262 12),Z6182,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3498,Z6898,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5040,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1715,Z5691,Z1715,Z1715⟩,⟨(R Z2586 u54 54),Z6418,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3713,(R Z7097 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4192,(R Z7292 u116 116),(R u65 Z27 65)⟩,⟨Z1032,(R Z5319 u91 91),Z1032,Z1032⟩,⟨Z1908,Z5850,Z1908,Z1908⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6614,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z294 u72 72),Z4416,(R Z7621 u116 116),(R Z294 u72 72)⟩,⟨(R u84 Z1209 84),(R (R Z5427 u91 91) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),Z6046,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6808 u28 28),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4712 u117 117),(R Z7780 u116 116),(R u12 Z550 12)⟩,⟨Z1499,(R (R Z5550 u63 63) u127 127),Z1499,Z1499⟩,⟨(R (R Z2316 u46 46) u61 61),Z6224,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3563,(R Z6922 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),Z5198,(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z1749,Z5709,Z1749,Z1749⟩,⟨Z2626,Z6460,Z2626,Z2626⟩,⟨Z3760,Z7154,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4256 u91 91),(R Z7359 u28 28),(R u1 Z43 1)⟩,⟨Z1088,Z5350,Z1088,Z1088⟩,⟨Z1957,(R (R Z5867 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z6658,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4510 u63 63) u127 127),Z7652,(R u71 Z330 71)⟩,⟨(R u57 Z1251 57),(R Z5462 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2187 u110 110),Z6086,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3341,Z6849,Z3341,Z3341⟩⟩,⟨⟨Z628,Z4931,(R Z7821 u116 116),Z628⟩,⟨(R Z1603 u127 127),Z5611,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6280,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3609,Z6981,Z3609,Z3609⟩⟩,⟨⟨Z864,(R (R (R Z5221 u63 63) u91 91) u127 127),Z864,Z864⟩,⟨(R u43 Z1767 43),(R Z5748 u117 117),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2665,Z6500,Z2665,Z2665⟩,⟨Z3823,(R Z7217 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4310 u63 63) u127 127),Z7511,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,Z5375,Z1129,Z1129⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5960,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6713,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4584,Z7702,(R u65 Z427 65)⟩,⟨(R Z1336 u94 94),(R Z5492 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6130 u28 28),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3432,Z6878,Z3432,Z3432⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4989,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R (R Z5651 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6374,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z7040,Z3645,Z3645⟩⟩,⟨⟨(R u84 Z906 84),Z5266,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1826,(R (R Z5773 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2731,(R Z6538 u28 28),Z2731,Z2731⟩,⟨Z3861,Z7244,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4074,Z7275,(R u1 Z15 1)⟩,⟨(R u84 Z1004 84),Z5305,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1873,Z5830,Z1873,Z1873⟩,⟨Z2858,Z6588,Z2858,Z2858⟩⟩,⟨⟨Z262,(R (R (R Z4367 u63 63) u91 91) u127 127),(R Z7594 u28 28),Z262⟩,⟨(R u71 Z1175 71),(R Z5408 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R Z2081 u72 72) 104),Z6008,(R u104 (R Z2081 u72 72) 104),(R u104 (R Z2081 u72 72) 104)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6761,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),Z4684,(R (R Z7764 u28 28) u116 116),(R Z487 u76 76)⟩,⟨Z1458,(R (R Z5520 u63 63) u127 127),Z1458,Z1458⟩,⟨Z2285,Z6192,Z2285,Z2285⟩,⟨Z3506,Z6903,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5046 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z5695,Z1726,Z1726⟩,⟨(R Z2608 u116 116),Z6428,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3719,Z7109,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4216,Z7311,(R u65 Z31 65)⟩,⟨Z1051,(R (R Z5323 u91 91) u117 117),Z1051,Z1051⟩,⟨(R Z1922 u117 117),Z5855,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6624 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z298,Z4462,Z7631,Z298⟩,⟨Z1217,(R Z5431 u91 91),Z1217,Z1217⟩,⟨Z2151,Z6056,Z2151,Z2151⟩,⟨Z3320,Z6817,Z3320,Z3320⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R (R Z4719 u63 63) u117 117) u127 127),Z7791,(R (R u12 Z570 12) u28 28)⟩,⟨Z1558,Z5575,Z1558,Z1558⟩,⟨Z2336,Z6240,Z2336,Z2336⟩,⟨Z3569,(R Z6957 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z823 1),(R Z5204 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,Z5715,Z1754,Z1754⟩,⟨Z2651,Z6468,Z2651,Z2651⟩,⟨Z3776,(R Z7170 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4276,(R Z7381 u116 116),(R u65 Z64 65)⟩,⟨Z1105,Z5355,Z1105,Z1105⟩,⟨(R u104 Z1966 104),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2955 121),(R Z6668 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4540 u117 117),Z7657,(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R Z5467 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2196 43),Z6098,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3357,Z6855,Z3357,Z3357⟩⟩,⟨⟨Z635,Z4941,Z7829,Z635⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5628 u117 117),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6288 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3615,(R Z6994 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z885 u20 20),Z5233,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1794,(R (R Z5752 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2671,Z6508,Z2671,Z2671⟩,⟨Z3828,Z7223,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4316 u91 91),(R (R Z7529 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z5379,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z5974,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6720,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z436,Z4626,(R Z7737 u28 28),Z436⟩,⟨Z1352,(R Z5497 u91 91),Z1352,Z1352⟩,⟨(R u43 Z2250 43),Z6142,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3439,Z6884,Z3439,Z3439⟩⟩,⟨⟨Z683,(R (R Z5001 u63 63) u127 127),Z683,Z683⟩,⟨Z1680,(R Z5659 u117 117),Z1680,Z1680⟩,⟨(R u121 Z2535 121),Z6390,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,Z7046,Z3663,Z3663⟩⟩,⟨⟨Z910,Z5271,Z910,Z910⟩,⟨Z1833,Z5777,Z1833,Z1833⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6546 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3868,(R Z7251 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4092,Z7280,(R u65 Z19 65)⟩,⟨(R u84 Z1013 84),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1885,(R (R Z5836 u63 63) u127 127),Z1885,Z1885⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6596 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z269,Z4390,Z7598,Z269⟩,⟨Z1197,(R Z5413 u117 117),Z1197,Z1197⟩,⟨(R u57 Z2089 57),Z6020,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u128 128),Z6772,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z491,(R (R Z4691 u63 63) u127 127),(R (R Z7768 u28 28) u116 116),Z491⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5538 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6200,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3522,Z6910,Z3522,Z3522⟩⟩,⟨⟨(R u80 Z787 80),(R Z5052 u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1735,Z5700,Z1735,Z1735⟩,⟨Z2613,(R Z6444 u116 116),Z2613,Z2613⟩,⟨Z3737,(R Z7129 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,Z4232,Z7332,Z35⟩,⟨(R Z1072 u117 117),Z5334,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z6632,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4474,Z7637,(R u7 Z316 7)⟩,⟨(R u84 Z1226 84),(R Z5446 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2161 u46 46),(R Z6064 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3325,Z6832,Z3325,Z3325⟩⟩,⟨⟨Z606,(R (R Z4726 u63 63) u127 127),Z7795,Z606⟩,⟨(R Z1577 u63 63),(R (R Z5580 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2346 u110 110),Z6252,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3578,Z6971,Z3578,Z3578⟩⟩,⟨⟨(R u65 Z845 65),(R Z5210 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R (R Z5731 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2657,Z6484,Z2657,Z2657⟩,⟨Z3783,Z7179,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4292,Z7492,(R u65 Z68 65)⟩,⟨Z1114,Z5361,Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5906,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z6692,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4551 u63 63) u127 127),Z7682,(R u1 Z389 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5472 u63 63) u91 91) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u43 Z2207 43),Z6108,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3375,(R Z6861 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z647,(R (R Z4951 u63 63) u127 127),Z7837,Z647⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5641,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6356,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3619,Z7002,Z3619,Z3619⟩⟩,⟨⟨(R u84 Z894 84),(R Z5243 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1814,Z5765,Z1814,Z1814⟩,⟨Z2678,Z6520,Z2678,Z2678⟩,⟨Z3835,(R Z7228 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4332 u91 91),Z7567,(R (R Z189 u72 72) u76 76)⟩,⟨(R u7 Z1146 7),Z5391,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2058 104),Z5982,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z3020 57),(R Z6738 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4646 u63 63) u127 127),(R Z7742 u28 28),(R u12 Z452 12)⟩,⟨Z1359,(R Z5501 u91 91),Z1359,Z1359⟩,⟨Z2254,Z6154,Z2254,Z2254⟩,⟨Z3446,Z6889,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),Z5015,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z5665,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6398,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,Z7054,Z3670,Z3670⟩⟩,⟨⟨(R Z940 u20 20),Z5285,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1845 104),Z5781,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z2812 126),(R Z6557 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3876,(R Z7256 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4112,(R Z7288 u116 116),(R u65 Z23 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5313 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1895,(R (R Z5842 u63 63) u127 127),Z1895,Z1895⟩,⟨Z2885,Z6602,Z2885,Z2885⟩⟩,⟨⟨Z290,Z4402,Z7604,Z290⟩,⟨(R Z1205 u20 20),(R (R Z5417 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2115 121),Z6028,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6795,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4704,(R Z7774 u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1495 u94 94),Z5545,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2306,Z6208,Z2306,Z2306⟩,⟨Z3545,Z6918,Z3545,Z3545⟩⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),(R (R Z5056 u63 63) u127 127),(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨Z1741,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1741,Z1741⟩,⟨Z2619,Z6452,Z2619,Z2619⟩,⟨Z3754,(R (R Z7135 u28 28) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4246,Z7344,(R u1 Z39 1)⟩,⟨Z1076,Z5338,Z1076,Z1076⟩,⟨(R u104 Z1951 104),(R Z5863 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2947 57),(R Z6646 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4498 u117 117),(R Z7645 u28 28),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2177,Z6074,Z2177,Z2177⟩,⟨Z3333,(R Z6844 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z621,(R (R Z4732 u63 63) u127 127),(R Z7813 u116 116),Z621⟩,⟨Z1582,(R (R Z5586 u63 63) u127 127),Z1582,Z1582⟩,⟨Z2405,Z6262,Z2405,Z2405⟩,⟨Z3593,Z6976,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z853 65),(R Z5217 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,(R Z5739 u117 117),Z1762,Z1762⟩,⟨(R Z2661 u116 116),Z6492,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3803,Z7208,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z87,Z4306,Z7505,Z87⟩,⟨(R Z1124 u94 94),(R Z5369 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1997 7),Z5942,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z6704 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4564,(R (R Z7695 u28 28) u116 116),(R u65 Z418 65)⟩,⟨Z1316,(R Z5486 u91 91),Z1316,Z1316⟩,⟨Z2242,Z6122,Z2242,Z2242⟩,⟨Z3385,(R Z6867 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z652,(R Z4964 u91 91),(R Z7849 u116 116),Z652⟩,⟨(R u80 Z1649 80),(R Z5647 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2487 80),(R Z6364 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3633,Z7024,Z3633,Z3633⟩⟩,⟨⟨(R u84 Z902 84),(R Z5254 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1818,Z5769,Z1818,Z1818⟩,⟨(R Z2689 u20 20),(R Z6528 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3854,Z7235,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4346 u91 91),Z7572,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5399 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2064 104),(R Z5990 u28 28),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z3033 57),Z6748,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z459,(R Z4660 u117 117),(R Z7747 u28 28),Z459⟩,⟨(R Z1364 u28 28),(R Z5506 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2258 12),(R Z6164 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3456,Z6893,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),(R Z5032 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5680,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6408,Z2576,Z2576⟩,⟨Z3707,Z7083,Z3707,Z3707⟩⟩,⟨⟨(R u84 Z947 84),(R Z5294 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z1851 104),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2818 126),(R (R Z6564 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,Z7262,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39068 ok39068)
