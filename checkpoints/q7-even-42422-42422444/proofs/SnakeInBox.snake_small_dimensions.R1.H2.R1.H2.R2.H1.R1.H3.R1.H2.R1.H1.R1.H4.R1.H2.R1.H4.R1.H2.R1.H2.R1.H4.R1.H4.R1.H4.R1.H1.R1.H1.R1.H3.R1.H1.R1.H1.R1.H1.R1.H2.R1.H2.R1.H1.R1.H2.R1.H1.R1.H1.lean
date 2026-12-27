import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s38011 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035913683047514123) (lf 7305676355290286866468) (lf 90117)) (node (lf 15235113123) (lf 981879282807259180) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 1103492969447112726) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243913) (lf 999917870841004040) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1663115) (lf 1035933476472012864) (lf 8781559999676346351658) (lf 1663115)) (node (lf 26941055082509) (lf 7114244154) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336164282380) (lf 1130507971483648042) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023603) (lf 7305793435686459179020) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 1026943869403299936) (lf 972886378143219782) (lf 1220629)) (node (lf 132503030833297) (lf 9150593979034708475980) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 138002266128458) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 101165002719252) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 1080980466318344216) (lf 88521223397517) (lf 88521223397517)) (node (lf 34088820228122) (lf 138000118136840) (lf 34088820228122) (lf 34088820228122)) (node (lf 123160269373646) (lf 747685501624123400) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244363) (lf 828750302701420570) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597573) (lf 1035922481624170540) (lf 7969903257133114802212) (lf 1597573)) (node (lf 15369347237) (lf 98963160514612) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 1130512368456482842) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676941) (lf 7453151215494289850380) (lf 15906676941) (lf 15906676941))) (node (node (lf 139275) (lf 125353386082376) (lf 7969903263730184568880) (lf 139275)) (node (lf 130303739076749) (lf 105558888218688) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 1103492971191943216) (lf 7449731147) (lf 7449731147)) (node (lf 974951) (lf 7305586274501646270484) (lf 974951) (lf 974951))) (node (node (lf 117110136348821) (lf 126450951569419) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 1117009263874359380) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 792710503452475400) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277079) (lf 972858890352525332) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 131948912394264) (lf 4228128799) (lf 4228128799)) (node (lf 12953575599) (lf 134706147213320) (lf 12953575599) (lf 12953575599)) (node (lf 123709958062240) (lf 90166933094408) (lf 123709958062240) (lf 123709958062240)) (node (lf 3219847) (lf 882806692369694746) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 1035926879402246196) (lf 7453376409769309945894) (lf 4630585349)) (node (lf 15503581351) (lf 1008905279020646452) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 1130514567882424352) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192058031) (lf 7305604284502109274124) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695879) (lf 1080976070084001868) (lf 999907981276201030) (lf 1695879)) (node (lf 7449468967) (lf 1116998268758081600) (lf 7449468967) (lf 7449468967)) (node (lf 16175079631) (lf 134706147819630) (lf 16175079631) (lf 16175079631)) (node (lf 2056411) (lf 6051252713483388846100) (lf 2056411) (lf 2056411))) (node (node (lf 18143619768329) (lf 918828887084204056) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416606359) (lf 8855473103149164445786) (lf 12416606359) (lf 12416606359)) (node (lf 15034163412) (lf 891794094777597960) (lf 15034163412) (lf 15034163412)) (node (lf 3227941) (lf 6493992586751244533782) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293661) (lf 9150503880653881835548) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288670369) (lf 1130525561656688652) (lf 106115288670369) (lf 106115288670369)) (node (lf 57181383196708) (lf 1071950177184858120) (lf 57181383196708) (lf 57181383196708)) (node (lf 116557292929048) (lf 7453223284083444187168) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 1237127) (lf 126450682773515) (lf 909828291207708714) (lf 1237127)) (node (lf 58827831877675) (lf 981890277923356730) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 138001058676774) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507124990128) (lf 828755799320117260) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1204243) (lf 125353654517846) (lf 909831585313407038) (lf 1204243)) (node (lf 62126769446957) (lf 1117012562409111624) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 1130525565414785092) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 7453232284685629177876) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603027) (lf 105558888153112) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107989974287171734) (lf 9150666050922397696102) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1126021967331803290) (lf 972859988789870600) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309873) (lf 7453367393773962166294) (lf 3309873) (lf 3309873))) (node (node (lf 1008911880453062800) (lf 94562832302124) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13624729795) (lf 1130514567077117972) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 909831583300042760) (lf 61029808136231) (lf 61029808136231)) (node (lf 136348770959384) (lf 7453367399271520305184) (lf 136348770959384) (lf 136348770959384))))) (node (node (node (node (lf 286727) (lf 1080949681804935196) (lf 7453277329477995986980) (lf 286727)) (node (lf 55528894275619) (lf 8486484153190006341676) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276964839618) (lf 137998776467478) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66527500738633) (lf 130849266532360) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 80999653353768227677749252) (lf 105562445267008) (lf 972878686393663536) (lf 80999653353768227677749252)) (node (lf 26391299260428) (lf 119853881704506) (lf 26391299260428) (lf 26391299260428)) (node (lf 13758980237) (lf 1103492970789290026) (lf 13758980237) (lf 13758980237)) (node (lf 1859795) (lf 7453376395475658784780) (lf 1859795) (lf 1859795))) (node (node (lf 46731190542357) (lf 1035951068926492768) (lf 8191327257303536304202) (lf 46731190542357)) (node (lf 8855301943827497320592) (lf 9150621000632472748108) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 65426780905495) (lf 1130534362850115672) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 855765300040679444) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186381) (lf 125351037157400) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559197) (lf 138001460477960) (lf 12953559197) (lf 12953559197)) (node (lf 14967062734) (lf 891800691847462920) (lf 14967062734) (lf 14967062734)) (node (lf 3227993) (lf 7969714100451206758426) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597575) (lf 1116987274648551468) (lf 7305676356389798494246) (lf 1597575)) (node (lf 125906229502117) (lf 918833285130944564) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 134700510019610) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 126453166161992) (lf 882809992917844030) (lf 253963)) (node (lf 8707709976289488486540) (lf 9150539929242110165056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695947) (lf 138000521297968) (lf 1695947) (lf 1695947)) (node (lf 2040055) (lf 675621314945531924) (lf 2040055) (lf 2040055))) (node (node (lf 954862087519248530) (lf 1117019160485757030) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3557064724) (lf 1117015860944044118) (lf 3557064724) (lf 3557064724)) (node (lf 53332287332377) (lf 909804095508938760) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195163) (lf 7305604289999667413014) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 9150359765465805717532) (lf 6375596059) (lf 6375596059)) (node (lf 4362584112) (lf 1130488178260787212) (lf 4362584112) (lf 4362584112)) (node (lf 15504023779) (lf 891803990382395400) (lf 15504023779) (lf 15504023779)) (node (lf 131950724382727) (lf 101165405372442) (lf 131950724382727) (lf 131950724382727)))) (node (node (node (lf 4630814725) (lf 1080962875944468532) (lf 7969903258232626429990) (lf 4630814725)) (node (lf 12416508069) (lf 1116991671688151092) (lf 12416508069) (lf 12416508069)) (node (lf 48933166948361) (lf 1130534359092019232) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957436039342) (lf 6272613637970259607564) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1140957193) (lf 1008922873824018516) (lf 111063023288394) (lf 1140957193)) (node (lf 12819243183) (lf 1008922871206674504) (lf 12819243183) (lf 12819243183)) (node (lf 16175079569) (lf 1103492972131467326) (lf 16175079569) (lf 16175079569)) (node (lf 2007229) (lf 7231844334202947633172) (lf 2007229) (lf 2007229))) (node (node (lf 48930482233365) (lf 94565113888792) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416508055) (lf 9150666044325327929434) (lf 12416508055) (lf 12416508055)) (node (lf 136354476007636) (lf 81370839941128) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260711) (lf 7453250300183650320406) (lf 3260711) (lf 3260711))) (node (node (lf 87045020344130017658339344) (lf 8486484144393913319452) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 869299194036617376) (lf 1130485979774369812) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1099008066820260004) (lf 909823886718533640) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 119855827861528) (lf 7453250305681208459296) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 9739988966106397196292) (lf 7114014731) (lf 7453340383171314171946) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 116553870278714) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813212455107) (lf 1103490771497566246) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 828759097855049740) (lf 811091) (lf 811091))) (node (node (lf 3422773267) (lf 131950724382806) (lf 8191246189211708604484) (lf 3422773267)) (node (lf 11216124826914795126800) (lf 125351439925320) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48384216547396) (lf 1130534361507938372) (lf 48384216547396) (lf 48384216547396)) (node (lf 3252619) (lf 7305676346494193844244) (lf 3252619) (lf 3252619))) (node (node (lf 981870491076804746) (lf 112155286896664) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 16711622837) (lf 134700106678280) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034767) (lf 720660604922314760) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277119) (lf 7969885235038023893014) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 1116987273641410604) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1130534358286712852) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 999906875724562440) (lf 135805726941383) (lf 135805726941383)) (node (lf 85771235573788) (lf 7969885240535582031904) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 286739) (lf 94567328596012) (lf 101166076461092) (lf 286739)) (node (lf 10773348923200854310916) (lf 1026915280154820652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 1130494776270176282) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 58830516477995) (lf 6051198665889813790732) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293082253) (lf 112159514787912) (lf 7453340386469849055280) (lf 95118293082253)) (node (lf 103915460059301) (lf 125351439925306) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906480325) (lf 134701583761450) (lf 15906480325) (lf 15906480325)) (node (lf 2040053) (lf 909804097522712588) (lf 2040053) (lf 2040053))) (node (node (lf 83417800140907063963435012) (lf 1035953267681312868) (lf 999917871512141912) (lf 83417800140907063963435012)) (node (lf 3557187603) (lf 1035944469373567060) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348821) (lf 134706147213416) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293455) (lf 7453376399873705295892) (lf 3293455) (lf 3293455))) (node (node (lf 103914386137229) (lf 136347495612440) (lf 103914386137229) (lf 103914386137229)) (node (lf 864795044384964764) (lf 138001997414408) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332622901280) (lf 87967909806088) (lf 53332622901280) (lf 53332622901280)) (node (lf 3318163) (lf 7305658335394219212826) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 98965375221812) (lf 909828290939273254) (lf 1335443)) (node (lf 1368103) (lf 1035926877187407924) (lf 1368103) (lf 1368103)) (node (lf 113263053914246) (lf 1130496975696117792) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129856897103) (lf 7305586270103599759372) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 81605370723245044590002182) (lf 136348770959432) (lf 891820490707484740) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 9150566950839874437184) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 134703463465030) (lf 13893198023) (lf 13893198023)) (node (lf 8121139304) (lf 828747003763834900) (lf 8121139304) (lf 8121139304))) (node (node (lf 1237015) (lf 131950724382826) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 1080990361923141718) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 693635708220506120) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326235) (lf 693636812966674454) (lf 3326235) (lf 3326235))) (node (node (lf 1318945) (lf 85766739279900) (lf 1318945) (lf 1318945)) (node (lf 106115691421873) (lf 1130500272888872972) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 792726996127137800) (lf 15504007331) (lf 15504007331)) (node (lf 98965106622488) (lf 7305793443383040573466) (lf 98965106622488) (lf 98965106622488)))) (node (node (node (lf 11074183301) (lf 105562444922938) (lf 8191327237512327004198) (lf 11074183301)) (node (lf 101166882275492) (lf 1035926877456089140) (lf 101166882275492) (lf 101166882275492)) (node (lf 396356904081195016) (lf 1130507971080994852) (lf 396356904081195016) (lf 396356904081195016)) (node (lf 62129856913457) (lf 7453205258689818394636) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473609) (lf 1035944469373550603) (lf 1071975470918910040) (lf 3288473609)) (node (lf 16040452267) (lf 123151745466440) (lf 16040452267) (lf 16040452267)) (node (lf 131956429406352) (lf 138001460822078) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986864191) (lf 8191075026037589147668) (lf 7986864191) (lf 7986864191))) (node (node (lf 50029725442067) (lf 98961818288152) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819161239) (lf 1035953265735155812) (lf 12819161239) (lf 12819161239)) (node (lf 51683154083914) (lf 738672804676943880) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195179) (lf 891813891356016662) (lf 3195179) (lf 3195179))) (node (node (lf 87046201075363972785569808) (lf 1035913683316555804) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5033730115) (lf 1130496974890811412) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 107764488110088) (lf 1892455) (lf 1892455)) (node (lf 125353386082328) (lf 882806692772347936) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 9740205143287027277830) (lf 136347495383051) (lf 7969876238833885413418) (lf 9740205143287027277830)) (node (lf 783720904639398026) (lf 981896874993221690) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982156300426) (lf 1130522264866586662) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023669) (lf 882806691430170636) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 1035947770123173978) (lf 909834883848290372) (lf 12013707411)) (node (lf 11879702701) (lf 1080990361923141704) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 1130525565549002822) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 7453277320681902964756) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 125351037042712) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 137999044263944) (lf 12953526453) (lf 12953526453)) (node (lf 52232909938767) (lf 101165404733448) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162439) (lf 8191264178321450680342) (lf 3162439) (lf 3162439))) (node (node (lf 3422904355) (lf 1035922479140896812) (lf 3422904355) (lf 3422904355)) (node (lf 46734412161093) (lf 1130496975025029142) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071983720075411622) (lf 972886377069330440) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 954848891969896476) (lf 909815092638990368) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 1106053) (lf 981879286095626284) (lf 7453376408669798318116) (lf 1106053)) (node (lf 125905692565667) (lf 9150620983040286703660) (lf 125905692565667) (lf 125905692565667)) (node (lf 47833655337027) (lf 1130507970409906202) (lf 47833655337027) (lf 47833655337027)) (node (lf 58830449360938) (lf 828743704692031500) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 7526974222789667537028) (lf 9328836680) (lf 882802290967740464) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 1117019159478976570) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 138001058758704) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 5682272796012252938260) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 1080989264223535204) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 9150566961834990714964) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348809) (lf 693631310173929480) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227925) (lf 7969903248337021779988) (lf 3227925) (lf 3227925))) (node (node (lf 846763051944411276) (lf 1080989262411497496) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 138003205521416) (lf 4362592303) (lf 4362592303)) (node (lf 15101321433) (lf 882795691481792520) (lf 15101321433) (lf 15101321433)) (node (lf 3309935) (lf 828759098794573850) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1089541) (lf 98965106901044) (lf 7453340380972290916390) (lf 1089541)) (node (lf 1324114368627269638) (lf 954862082821095476) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1035941177349128326) (lf 1103489671583268896) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960495) (lf 6051225687487578062860) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695889) (lf 1026932874287022156) (lf 107764488405060) (lf 1695889)) (node (lf 3154468903) (lf 1035933474525855808) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 134704671424600) (lf 16040714439) (lf 16040714439)) (node (lf 136905708437720) (lf 7969687075554907602964) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10134634630) (lf 85767678558232) (lf 10134634630) (lf 10134634630)) (node (lf 9002839869819446395028) (lf 1008926170412744794) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 792714901499052040) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3277089) (lf 7453205264187376533526) (lf 3277089) (lf 3277089))) (node (node (lf 18143888220177) (lf 9150449837458353291292) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115691323553) (lf 1103490769752735756) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139018789) (lf 909820588183601160) (lf 57731139018789) (lf 57731139018789)) (node (lf 9060286488) (lf 7969903251635556663322) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 73735) (lf 119855827861562) (lf 7969786166841337839658) (lf 73735)) (node (lf 12349472932) (lf 1116991671688314932) (lf 12349472932) (lf 12349472932)) (node (lf 50032947060803) (lf 134701181108260) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584153648) (lf 7969732107153134878732) (lf 7584153648) (lf 7584153648))) (node (node (lf 1187981) (lf 119855827861590) (lf 7969885257028256448574) (lf 1187981)) (node (lf 8781505959783715651750) (lf 131948912230472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 1103492972534120516) (lf 6107603027) (lf 6107603027)) (node (lf 7919747134) (lf 6493992585651732906004) (lf 7919747134) (lf 7919747134))) (node (node (lf 85231410240267290920763402) (lf 1116991671687872536) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855785096216887446) (lf 1117018059967381604) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610245066907) (lf 101165136265224) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178801) (lf 7305766419586253045782) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454609) (lf 9150666010240467468316) (lf 123708011454609) (lf 123708011454609)) (node (lf 13356277955) (lf 1130507970007253012) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 122058139484168) (lf 57731273252903) (lf 57731273252903)) (node (lf 9329000472) (lf 101165808025632) (lf 9329000472) (lf 9329000472)))) (node (node (node (lf 614411) (lf 954868683447631936) (lf 8781541985277836836906) (lf 614411)) (node (lf 1417261) (lf 1008922871206674490) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1103512761730449446) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 101164465848332) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 119855827992666) (lf 1071964470836527172) (lf 14161207443)) (node (lf 12953460909) (lf 1117024657037197384) (lf 12953460909) (lf 12953460909)) (node (lf 1098997070630109380) (lf 1130534361642156102) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3260681) (lf 891813891221798932) (lf 3260681) (lf 3260681))) (node (node (lf 17594132414476) (lf 136347495497752) (lf 17594132414476) (lf 17594132414476)) (node (lf 34638576050203) (lf 137999715434504) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376054863) (lf 972862187813158920) (lf 6376054863) (lf 6376054863)) (node (lf 3293511) (lf 972859989864153110) (lf 3293511) (lf 3293511))) (node (node (lf 12013838499) (lf 8486421102795223040044) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1130507970141470742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 972888576092618760) (lf 62129454243941) (lf 62129454243941)) (node (lf 981870490002604060) (lf 999887085186564128) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 155653) (lf 1035913685531148316) (lf 7453250307880231714852) (lf 155653)) (node (lf 8338730055520019054755) (lf 1035922479141011500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 1130514567211335702) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755017) (lf 118754235842568) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 1035933474257109003) (lf 8191327239711350259754) (lf 1155085)) (node (lf 26391299309604) (lf 136347495612474) (lf 26391299309604) (lf 26391299309604)) (node (lf 5167939596) (lf 1103489672254357546) (lf 5167939596) (lf 5167939596)) (node (lf 2056419) (lf 7453367388276404027404) (lf 2056419) (lf 2056419))) (node (node (lf 29138736029715) (lf 1026943869671735392) (lf 8781623065464292442182) (lf 29138736029715)) (node (lf 12953460881) (lf 9150611993433217990732) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 1130534361910591562) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 1071957876316946452) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638235) (lf 1117009263874179096) (lf 103914654638235) (lf 103914654638235)) (node (lf 32438948806682) (lf 138000520839176) (lf 32438948806682) (lf 32438948806682)) (node (lf 15034212570) (lf 792721498568917000) (lf 15034212570) (lf 15034212570)) (node (lf 3260747) (lf 7010483408616565243930) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1138823) (lf 94567328989228) (lf 909817291662245924) (lf 1138823)) (node (lf 12148056197) (lf 1116991671687921716) (lf 12148056197) (lf 12148056197)) (node (lf 56630151012419) (lf 1103492969715548186) (lf 56630151012419) (lf 56630151012419)) (node (lf 15906676909) (lf 7969660049559096819724) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 125353654517832) (lf 909823888732012592) (lf 253969)) (node (lf 6936768500368374268044) (lf 1008911876090298432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 1130514568956166192) (lf 6375989319) (lf 6375989319)) (node (lf 974935) (lf 7453160227091591118868) (lf 974935) (lf 974935))) (node (node (lf 117110136283269) (lf 126453166194790) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557179428) (lf 9150666041026793046100) (lf 3557179428) (lf 3557179428)) (node (lf 66526426882073) (lf 101164465094664) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293463) (lf 999880488116797460) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 136347495776280) (lf 6375612447) (lf 6375612447)) (node (lf 12886466734) (lf 138004682096648) (lf 12886466734) (lf 12886466734)) (node (lf 6913040483) (lf 765703198936973320) (lf 6913040483) (lf 6913040483)) (node (lf 9059893259) (lf 891813891624452122) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1409392645) (lf 1035926877187244043) (lf 7969885243834116915238) (lf 1409392645)) (node (lf 1892519) (lf 1026919677798563892) (lf 1892519) (lf 1892519)) (node (lf 48933166964745) (lf 1130525562998865952) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957436235982) (lf 7453178237092054122508) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695919) (lf 1117004867103031372) (lf 108864000032838) (lf 1695919)) (node (lf 7449600047) (lf 9150666030031676768320) (lf 7449600047) (lf 7449600047)) (node (lf 16175079629) (lf 138004682702958) (lf 16175079629) (lf 16175079629)) (node (lf 2056429) (lf 6272613642368306118676) (lf 2056429) (lf 2056429))) (node (node (lf 48930482233367) (lf 954857684640038936) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819308711) (lf 9150621008329054142554) (lf 12819308711) (lf 12819308711)) (node (lf 136354476007636) (lf 909808493555515400) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162407) (lf 7305658333195195957270) (lf 3162407) (lf 3162407))) (node (node (lf 53328528744465) (lf 9150539909450900865052) (lf 53328528744465) (lf 53328528744465)) (node (lf 869299194305118384) (lf 134699570495500) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 125909316706469) (lf 101166881308680) (lf 125909316706469) (lf 125909316706469)) (node (lf 116557561364504) (lf 7305658338692754096160) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1368199) (lf 126453166161978) (lf 972878685991010346) (lf 1368199)) (node (lf 32438747488291) (lf 105560230330426) (lf 32438747488291) (lf 32438747488291)) (node (lf 99740291179273090748661770) (lf 1130507971215212582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 7453250294686092181516) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 126452897726550) (lf 8191327250706466537534) (lf 1543675923)) (node (lf 62125695672337) (lf 123152416637000) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 134703328591940) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 747678908983590932) (lf 3195139) (lf 3195139))) (node (node (lf 85772310036618) (lf 981890277923356696) (lf 85772310036618) (lf 85772310036618)) (node (lf 1107989973884518550) (lf 1117024657037197418) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1126020317460381850) (lf 999881586956746760) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162431) (lf 8191237156723686408214) (lf 3162431) (lf 3162431))) (node (node (lf 123158188531856) (lf 981879282807029804) (lf 123158188531856) (lf 123158188531856)) (node (lf 14161600707) (lf 1130525562193559572) (lf 14161600707) (lf 14161600707)) (node (lf 4353927054535982596166) (lf 891820483057057800) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 774704907143184412) (lf 8191237162221244547104) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 155659) (lf 1116978478555529244) (lf 7969786163542802956324) (lf 155659)) (node (lf 55528894341157) (lf 9150566939844758159404) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284410613892) (lf 1130534358420930582) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66528037642313) (lf 5534689831825006821388) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000833945388945089052676) (lf 1080969473014235200) (lf 999900284157935664) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 1080983764853276730) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 1130514568553513002) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859763) (lf 7969885229540465754124) (lf 1859763) (lf 1859763))) (node (node (lf 29138736029701) (lf 1080987065200279648) (lf 972888577166475338) (lf 29138736029701)) (node (lf 1466419) (lf 1117004865827848268) (lf 1466419) (lf 1466419)) (node (lf 4353854988144777773126) (lf 134705073422430) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3211535) (lf 7305793440084505690132) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 126450683002904) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058221) (lf 134703328296968) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 909815090625380360) (lf 1843297) (lf 1843297)) (node (lf 3277145) (lf 720660609754202138) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 7453250308979743342630) (lf 1204363)) (node (lf 125905692565637) (lf 954862082686779444) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 137999044902938) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929895) (lf 6051207673089068548108) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385055) (lf 9329000520) (lf 909831590682116158) (lf 385055)) (node (lf 8707709974640019669132) (lf 1008911876090413120) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695943) (lf 1130534360165761072) (lf 1695943) (lf 1695943)) (node (lf 2023655) (lf 5903651739295679725588) (lf 2023655) (lf 2023655))) (node (node (lf 954862087049461892) (lf 1117019159478976523) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 1035953265466703958) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865737) (lf 972854491231649800) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 7453178242589612261398) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 810733698726395932) (lf 4228112407) (lf 4228112407)) (node (lf 4362584096) (lf 1130491476795719692) (lf 4362584096) (lf 4362584096)) (node (lf 15369789635) (lf 909818389160312840) (lf 15369789635) (lf 15369789635)) (node (lf 85770966892568) (lf 7453340374375221149722) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 10000375941) (lf 1116991672695062580) (lf 8191264187117543702566) (lf 10000375941)) (node (lf 12416589991) (lf 9150566944242804670516) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 1130494776941264932) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317645164718) (lf 828750301761896460) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2214731789) (lf 1026937272333533268) (lf 1071967774337515594) (lf 2214731789)) (node (lf 16040468655) (lf 116555346772040) (lf 16040468655) (lf 16040468655)) (node (lf 131956429406412) (lf 1130514569895690302) (lf 131956429406412) (lf 131956429406412)) (node (lf 1941693) (lf 7305631310497920057364) (lf 1941693) (lf 1941693))) (node (node (lf 48929945329673) (lf 1080958476085461016) (lf 48929945329673) (lf 48929945329673)) (node (lf 16577405079) (lf 9150621011627589025888) (lf 16577405079) (lf 16577405079)) (node (lf 1794139) (lf 1071938082556772360) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 7453277321781414592534) (lf 3309863) (lf 3309863))) (node (node (lf 87046200935750735069642768) (lf 9150566931048665137180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 869298094524989600) (lf 1130488178797658132) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1099004218327990436) (lf 972874282441244680) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 119856096296984) (lf 7305703374689027883040) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 79791760533807327459983364) (lf 9329000506) (lf 855777394668585002) (lf 79791760533807327459983364)) (node (lf 90068884532267570048622602) (lf 123151745351738) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120410282221763) (lf 1130512369261789222) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 7453277316283856453644) (lf 811059) (lf 811059))) (node (node (lf 5570256915) (lf 136348502523990) (lf 891820485338775620) (lf 5570256915)) (node (lf 91882494649641645491191824) (lf 1080989262411497544) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48384216547348) (lf 1130514570432561222) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260675) (lf 7453250299084138692628) (lf 3260675) (lf 3260675))) (node (node (lf 119857170497674) (lf 116553870278680) (lf 119857170497674) (lf 119857170497674)) (node (lf 1581241) (lf 137998641561608) (lf 1581241) (lf 1581241)) (node (lf 6510338139) (lf 738675003700232200) (lf 6510338139) (lf 6510338139)) (node (lf 3309887) (lf 8191246163922941165590) (lf 3309887) (lf 3309887))) (node (node (lf 2886000675) (lf 864785693569187884) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1130488178931875862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 107759119400968) (lf 131407143297191) (lf 131407143297191)) (node (lf 864776899690758172) (lf 891800694129475616) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 548883) (lf 864785695783780396) (lf 1071957877390688292) (lf 548883)) (node (lf 11611185315) (lf 9150611975841031946284) (lf 11611185315) (lf 11611185315)) (node (lf 1026937276964839556) (lf 1130496975293464602) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 60480320979018) (lf 6124985642184786214924) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 112710479126669) (lf 116557292929096) (lf 855780693203468336) (lf 112710479126669)) (node (lf 95119232770189) (lf 1117018059967332410) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 138000118644778) (lf 13758931085) (lf 13758931085)) (node (lf 2007269) (lf 8191327223218675843084) (lf 2007269) (lf 2007269))) (node (node (lf 83418980732527781374738436) (lf 1035953265466703883) (lf 8781650096957661364312) (lf 83418980732527781374738436)) (node (lf 3959840803) (lf 116555346788436) (lf 3959840803) (lf 3959840803)) (node (lf 48934106603593) (lf 138004682096744) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326223) (lf 7969885233938512265236) (lf 3326223) (lf 3326223))) (node (node (lf 720662262378037388) (lf 1008926169741606936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 134703730999304) (lf 1564735) (lf 1564735)) (node (lf 6510329888) (lf 765702099425329160) (lf 6510329888) (lf 6510329888)) (node (lf 3342697) (lf 7453232287984164061210) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597587) (lf 918833289358835764) (lf 972878685722574886) (lf 1597587)) (node (lf 1324083581831888902) (lf 1080962874132201524) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1035941177349128326) (lf 1130500274231050272) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 7453160222693544607756) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187979) (lf 954875280248963148) (lf 909834889216999492) (lf 1187979)) (node (lf 3288719399) (lf 9150593972437638709312) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 138001998348358) (lf 14966972619) (lf 14966972619)) (node (lf 8121139288) (lf 7010456383720266088468) (lf 8121139288) (lf 8121139288))) (node (node (lf 10256524826167014998022) (lf 136348770959466) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 103915996881045) (lf 1117019159478976598) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287234073) (lf 720657306387382280) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178785) (lf 828750302432985110) (lf 3178785) (lf 3178785))) (node (node (lf 18144022470681) (lf 1116978477548388380) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691421857) (lf 134702523580428) (lf 106115691421857) (lf 106115691421857)) (node (lf 1035953273856082082) (lf 101166478606344) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 98965375057944) (lf 7453376403172240179226) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 13221666949) (lf 9328721978) (lf 972868785957175334) (lf 13221666949)) (node (lf 11812520100) (lf 8855473082258443518004) (lf 11812520100) (lf 11812520100)) (node (lf 1663051) (lf 1103489671851704356) (lf 1663051) (lf 1663051)) (node (lf 7584202856) (lf 7969714092754625363980) (lf 7584202856) (lf 7584202856))) (node (node (lf 3288604689) (lf 116557561544788) (lf 130854232637544) (lf 3288604689)) (node (lf 12819226791) (lf 125351037157448) (lf 12819226791) (lf 12819226791)) (node (lf 131956429389968) (lf 1130534361105285182) (lf 131956429389968) (lf 131956429389968)) (node (lf 7986733119) (lf 720657311219318804) (lf 7986733119) (lf 7986733119))) (node (node (lf 50031738724379) (lf 1035926877187244056) (lf 50031738724379) (lf 50031738724379)) (node (lf 16577454247) (lf 8855473108646722584676) (lf 16577454247) (lf 16577454247)) (node (lf 51683154083866) (lf 747680004065902600) (lf 51683154083866) (lf 51683154083866)) (node (lf 3244331) (lf 909828289865531414) (lf 3244331) (lf 3244331))) (node (node (lf 106113677893777) (lf 8855473069064303984668) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 1130500273425743892) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 108863999754248) (lf 61029942616135) (lf 61029942616135)) (node (lf 125353654517784) (lf 891813892027105312) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 106507) (lf 136348770959418) (lf 7453376411968333201450) (lf 106507)) (node (lf 95669055742090) (lf 112157300195386) (lf 95669055742090) (lf 95669055742090)) (node (lf 981896882577490058) (lf 1130525563401519142) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056437) (lf 891813890684928012) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 1035947767908483083) (lf 8191327254005001420868) (lf 14161191059)) (node (lf 132503030849709) (lf 1117019159478976584) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530389) (lf 134703462809670) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178761) (lf 792714905257377812) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 126450682888216) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184565) (lf 134700912082952) (lf 136902151184565) (lf 136902151184565)) (node (lf 6376087639) (lf 855768595756695560) (lf 6376087639) (lf 6376087639)) (node (lf 3211591) (lf 909809595080851478) (lf 3211591) (lf 3211591))) (node (node (lf 6644129827) (lf 1116987273641525292) (lf 6644129827) (lf 6644129827)) (node (lf 55530505183301) (lf 1130500273559961622) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108012517094375590) (lf 999907975236206600) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 954848892238331932) (lf 8781559994178788212768) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1138821) (lf 1008900883859898412) (lf 7969885242734605287460) (lf 1138821)) (node (lf 125906229436579) (lf 1080958476085968940) (lf 125906229436579) (lf 125906229436579)) (node (lf 56629748359235) (lf 1103489671180615706) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177957) (lf 7010429357724455305228) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046280383705464964) (lf 119856096297032) (lf 7453376415266868084784) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 131948912394298) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1130507971886301232) (lf 1695823) (lf 1695823)) (node (lf 991351) (lf 5903633724897170210836) (lf 991351) (lf 991351))) (node (node (lf 117110136283283) (lf 1117018059967332359) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 9150593983432754987092) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 720652908340805640) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 8191264177221939052564) (lf 3162391) (lf 3162391))) (node (node (lf 846764701413179532) (lf 1117018059967332376) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362592287) (lf 138003608223752) (lf 4362592287) (lf 4362592287)) (node (lf 123710025179297) (lf 891802890870751240) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342703) (lf 7453277323980437848090) (lf 3342703) (lf 3342703)))) (node (node (node (lf 872488965) (lf 981883684142137396) (lf 7305793449980110340134) (lf 872488965)) (node (lf 10847144907794593103878) (lf 8265096207105371308084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 1103490771094913056) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927759) (lf 6272586616372495335436) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433739) (lf 1035940071326973963) (lf 1071964475802632260) (lf 1433739)) (node (lf 4228243499) (lf 8855473088855513284672) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 138003206307928) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437688) (lf 8191048004439824875540) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143619768341) (lf 981870486713761816) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857884217955877012) (lf 9150593986731289870426) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048137830297449857048) (lf 101165002031112) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293473) (lf 7969714098252183502870) (lf 3293473) (lf 3293473))) (node (node (lf 35736342732825) (lf 85767678918684) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557171377) (lf 1130512367516958732) (lf 106115557171377) (lf 106115557171377)) (node (lf 57181383442500) (lf 972870983906312200) (lf 57181383442500) (lf 57181383442500)) (node (lf 9328721944) (lf 8191327230915257237530) (lf 9328721944) (lf 9328721944)))) (node (node (node (lf 188423) (lf 119856096297018) (lf 792726999885283370) (lf 188423)) (node (lf 1400875) (lf 9150666023434607001652) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 1130534359360454692) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194349) (lf 738667311682322444) (lf 16175194349) (lf 16175194349))) (node (node (lf 11879587985) (lf 123154362794070) (lf 891817186803892286) (lf 11879587985)) (node (lf 1450033) (lf 136347495612488) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1130514570298343492) (lf 6107619411) (lf 6107619411)) (node (lf 7919616062) (lf 7010501419716539875348) (lf 7919616062) (lf 7919616062))) (node (node (lf 85232590831888008332066826) (lf 5771837464) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107989974287270054) (lf 9150666049822886068324) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610245001371) (lf 882787994900283400) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 7453340372176197894166) (lf 3211569) (lf 3211569))) (node (node (lf 105563922071696) (lf 810742495758942252) (lf 105563922071696) (lf 105563922071696)) (node (lf 13624713411) (lf 1103489670777962516) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 12348882952) (lf 56631493189671) (lf 56631493189671)) (node (lf 131950455947288) (lf 7453340377673756033056) (lf 131950455947288) (lf 131950455947288)))) (node (node (node (lf 1155211) (lf 105562176667712) (lf 7969903260431649685546) (lf 1155211)) (node (lf 26941055131685) (lf 1117009263874179130) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167988804) (lf 1130534359494672422) (lf 5167988804) (lf 5167988804)) (node (lf 2056439) (lf 1071957875780075532) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 119856096428122) (lf 7969903275824812474438) (lf 12013756563)) (node (lf 16174686381) (lf 9150539935839179931724) (lf 16174686381) (lf 16174686381)) (node (lf 1098997070630109332) (lf 1130522267282505802) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293449) (lf 909828289731313684) (lf 3293449) (lf 3293449))) (node (node (lf 15944663597068) (lf 1117004865827602456) (lf 15944663597068) (lf 15944663597068)) (node (lf 32439015923739) (lf 134701314785288) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376054815) (lf 999883785980035080) (lf 6376054815) (lf 6376054815)) (node (lf 3342663) (lf 999881587628425238) (lf 3342663) (lf 3342663))) (node (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 1103489670912180246) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 999910174259494920) (lf 66527500755045) (lf 66527500755045)) (node (lf 1026906486007955484) (lf 7305658340891777351716) (lf 1026906486007955484) (lf 1026906486007955484)))))) (node (node (node (node (node (lf 286725) (lf 85771235967004) (lf 7969759141945038684196) (lf 286725)) (node (lf 1351717) (lf 1116987273641639980) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 1130525562327777302) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642341) (lf 1071975465952673800) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42333143965709) (lf 1035933476740448320) (lf 1071950177185366058) (lf 42333143965709)) (node (lf 26391299309580) (lf 1026940568519524410) (lf 26391299309580) (lf 26391299309580)) (node (lf 13758980293) (lf 1130511270018580522) (lf 13758980293) (lf 13758980293)) (node (lf 2056403) (lf 7969876222341210996748) (lf 2056403) (lf 2056403))) (node (node (lf 29139004465171) (lf 1035951068658057312) (lf 999907975907491910) (lf 29139004465171)) (node (lf 16174817457) (lf 1035940071595622476) (lf 16174817457) (lf 16174817457)) (node (lf 48934106488855) (lf 1130525566756962392) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 7305766418486741418004) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 119852807929880) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559221) (lf 16443179016) (lf 12953559221) (lf 12953559221)) (node (lf 123160269373646) (lf 101165807435784) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293515) (lf 7305631313796454940698) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204359) (lf 1080958477897957420) (lf 972867686445547556) (lf 1204359)) (node (lf 15369412773) (lf 864790091615698996) (lf 15369412773) (lf 15369412773)) (node (lf 56630687883331) (lf 1130514567479771162) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906480301) (lf 8191020978444014092300) (lf 15906480301) (lf 15906480301))) (node (node (lf 385041) (lf 126452897726536) (lf 8191327243009885143088) (lf 385041)) (node (lf 8707709976289488486564) (lf 1116998268757803072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 1130525564072607792) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 7969669061156398088212) (lf 7986798679) (lf 7986798679))) (node (node (lf 810733704834072708) (lf 1080990361923141643) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557179412) (lf 119853881704534) (lf 3557179412) (lf 3557179412)) (node (lf 53332287332425) (lf 882782497342062600) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326231) (lf 1071938082557460500) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 1117024657037197336) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 1103463281961631756) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 101166210138120) (lf 7181475939) (lf 7181475939)) (node (lf 94567060045835) (lf 909828290133966874) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 2483134469) (lf 1035926879670681652) (lf 891803992664358950) (lf 2483134469)) (node (lf 15503515811) (lf 98963160743988) (lf 15503515811) (lf 15503515811)) (node (lf 57729259986953) (lf 134700912672800) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957436235950) (lf 7969687071156861091852) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 927837190414745734) (lf 116557292945492) (lf 1071965575314260038) (lf 927837190414745734)) (node (lf 11879702699) (lf 1117004865827602504) (lf 11879702699) (lf 11879702699)) (node (lf 15101173905) (lf 1130511271360757822) (lf 15101173905) (lf 15101173905)) (node (lf 2056381) (lf 828750302298767380) (lf 2056381) (lf 2056381))) (node (node (lf 48929945346057) (lf 1008900880973791256) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819308695) (lf 1080983764853407834) (lf 12819308695) (lf 12819308695)) (node (lf 16644776148) (lf 972858889278226440) (lf 16644776148) (lf 16644776148)) (node (lf 3211559) (lf 7453232285785140805654) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293657) (lf 981870486714236956) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194305118368) (lf 137998105378828) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 130307497435301) (lf 882802288551657480) (lf 130307497435301) (lf 130307497435301)) (node (lf 9060401176) (lf 7453232291282698944544) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 1630343) (lf 7114014727) (lf 101166479114282) (lf 1630343)) (node (lf 58827831861283) (lf 1116998268757737530) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385855918090) (lf 1103489671985922086) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 7969759128750899150860) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 126450683002891) (lf 7453376426261984362564) (lf 1812111379)) (node (lf 62126769446929) (lf 1117015860944044104) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569875) (lf 138001863475268) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 6494019607249497178132) (lf 3219847) (lf 3219847))) (node (node (lf 981870491076804746) (lf 105560230330392) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953526453) (lf 134699569741832) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 82470351585288) (lf 1826911) (lf 1826911)) (node (lf 3211583) (lf 882787997316579350) (lf 3211583) (lf 3211583))) (node (node (lf 1335331) (lf 1035922479140782124) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 134700107366420) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 909834881834975240) (lf 131407143526599) (lf 131407143526599)) (node (lf 810733703893778460) (lf 882793494874718240) (lf 810733703893778460) (lf 810733703893778460))))) (node (node (node (node (lf 286731) (lf 1116978478823964700) (lf 792723701350400036) (lf 286731)) (node (lf 55528894275589) (lf 8486511174787770613804) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026932878448541828) (lf 1130491477735243802) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196226605860028488) (lf 5682263784414951669772) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 81000834017446539126980612) (lf 1116998270033264704) (lf 101166881767472) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 1117012562409111610) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 1130522265135022122) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 891789699013197836) (lf 1728691) (lf 1728691))) (node (node (lf 46732801155093) (lf 1117015861950873696) (lf 999910174930747466) (lf 46732801155093)) (node (lf 3959857203) (lf 9150666036628746534988) (lf 3959857203) (lf 3959857203)) (node (lf 4353854988144777773078) (lf 138003608305758) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3244303) (lf 7453367392674450538516) (lf 3244303) (lf 3244303))) (node (node (lf 103914654638229) (lf 7114244120) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685058205) (lf 138001863180296) (lf 12685058205) (lf 12685058205)) (node (lf 53332690018337) (lf 972865486348091400) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162463) (lf 7305649328194964455450) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335435) (lf 98965375107124) (lf 8781415882289246978086) (lf 1335435)) (node (lf 125906229436549) (lf 98961818452020) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 1130534358689366042) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211051) (lf 6272568601973985820684) (lf 7584211051) (lf 7584211051))) (node (node (lf 647199) (lf 131950724382792) (lf 972881985465417790) (lf 647199)) (node (lf 8707709976289488437388) (lf 1116998268757917760) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827023) (lf 138001461477438) (lf 1827023) (lf 1827023)) (node (lf 2039929) (lf 6051225691885624573972) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957683957892) (lf 1117019160754192486) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 1080989262411497558) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972287513) (lf 76972793364488) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277083) (lf 7969687076654419230742) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 8043591149838238384156) (lf 6375596055) (lf 6375596055)) (node (lf 4362469408) (lf 1130494775330652172) (lf 4362469408) (lf 4362469408)) (node (lf 15369789603) (lf 972868784883023880) (lf 15369789603) (lf 15369789603)) (node (lf 85771235328024) (lf 7969849208440028119066) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 11074117765) (lf 1116991671687872523) (lf 909818391173873702) (lf 11074117765)) (node (lf 12416589989) (lf 9150593965840568942644) (lf 12416589989) (lf 12416589989)) (node (lf 57730333745161) (lf 1130500274499485732) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407076245678) (lf 7010483400919983849484) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473613) (lf 1026937272601968724) (lf 999917876880851032) (lf 3288473613)) (node (lf 11745452199) (lf 1117009263874179144) (lf 11745452199) (lf 11745452199)) (node (lf 123159128408208) (lf 1130525565012131902) (lf 123159128408208) (lf 123159128408208)) (node (lf 137455329968316) (lf 7453205263087864905748) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 48930482233353) (lf 1116987273641295896) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819259559) (lf 1117015860944126048) (lf 12819259559) (lf 12819259559)) (node (lf 52232909840411) (lf 693636807732150280) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 855785094336987158) (lf 3326247) (lf 3326247))) (node (node (lf 87046201075363972919820304) (lf 9150593952646429409308) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1597507) (lf 1130491477332590612) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 96764002959368) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 123154362794008) (lf 7453277327278972731424) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 9740205138888510980100) (lf 131950724382778) (lf 7305793452179133595690) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 131948912115770) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 1103492970520854566) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 679987) (lf 7969786150348663422988) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 136348770959446) (lf 8781541999571487998020) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 1117018059967332424) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 46734747664404) (lf 1103500669249847366) (lf 46734747664404) (lf 46734747664404)) (node (lf 3285391) (lf 765693307493105684) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 5771952152) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 134700240912392) (lf 16711688377) (lf 16711688377)) (node (lf 6510338135) (lf 765696601867108360) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 891795196571336726) (lf 3350935) (lf 3350935))) (node (node (lf 3422871587) (lf 9150449846254446313516) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 1130491477466808342) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846534) (lf 1071964470836232200) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 85771235688476) (lf 7969903254934091546656) (lf 85771235688476) (lf 85771235688476))))) (node (node (node (node (lf 548899) (lf 94567328710700) (lf 7453340379872779288612) (lf 548899)) (node (lf 12148056227) (lf 1035922479409578028) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 1130500273828397082) (lf 1630279) (lf 1630279)) (node (lf 60480320978986) (lf 6272559594774731063308) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 112711552966797) (lf 116557561364552) (lf 7305793455477668479024) (lf 112711552966797)) (node (lf 103915460059277) (lf 126450951569466) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906480269) (lf 1130534359763107882) (lf 15906480269) (lf 15906480269)) (node (lf 2007253) (lf 972854492306014220) (lf 2007253) (lf 2007253))) (node (node (lf 83418980840616371454885892) (lf 1035953267949748324) (lf 1071975465952804952) (lf 83418980840616371454885892)) (node (lf 3959840787) (lf 1080980466318360660) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882133) (lf 666609712007053320) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178773) (lf 8191246162823429537812) (lf 3178773) (lf 3178773))) (node (node (lf 846764701413228692) (lf 1117012562409111576) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356244511) (lf 138002265882632) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332622901280) (lf 792723697592205320) (lf 53332622901280) (lf 53332622901280)) (node (lf 3244399) (lf 7305676349792728727578) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597603) (lf 954862086109429812) (lf 101166210678822) (lf 1597603)) (node (lf 10847144907794593103878) (lf 1116991671688036404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457193447558) (lf 138001058627616) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449960551) (lf 675616916899020812) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187975) (lf 112159246434380) (lf 972885284000301124) (lf 1187975)) (node (lf 4228259887) (lf 1026926275271098432) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 134703731900490) (lf 16040714443) (lf 16040714443)) (node (lf 8121024600) (lf 7305604288900155785236) (lf 8121024600) (lf 8121024600))) (node (node (lf 84023517438318590189256710) (lf 1117024658312331376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 136347495776342) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769369) (lf 747678904554258440) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211553) (lf 7231844335302459260950) (lf 3211553) (lf 3211553))) (node (node (lf 35736342749213) (lf 864776895194464284) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691389105) (lf 138001058463756) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 882798990016725000) (lf 1876069) (lf 1876069)) (node (lf 9328607256) (lf 7969885237237047148570) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 13221798021) (lf 112159514787898) (lf 828759099868315690) (lf 13221798021)) (node (lf 12349391012) (lf 9150620987438333214772) (lf 12349391012) (lf 12349391012)) (node (lf 50033081294923) (lf 1130514568150859812) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129789796400) (lf 720652913172807692) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 10805715085) (lf 1080980468130512980) (lf 7453367415764194721854) (lf 10805715085)) (node (lf 16040452263) (lf 126450683002952) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1103490773510832196) (lf 1728595) (lf 1728595)) (node (lf 7449862207) (lf 8781370836397368541204) (lf 7449862207) (lf 7449862207))) (node (node (lf 50031738740763) (lf 98963160465432) (lf 50031738740763) (lf 50031738740763)) (node (lf 16577454231) (lf 9150621013826612281444) (lf 16577454231) (lf 16577454231)) (node (lf 51683154018330) (lf 765694402843820040) (lf 51683154018330) (lf 51683154018330)) (node (lf 3260715) (lf 972878684648833046) (lf 3260715) (lf 3260715))) (node (node (lf 123705863938193) (lf 9150620974244193681436) (lf 123705863938193) (lf 123705863938193)) (node (lf 5570650179) (lf 134702523645972) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616103) (lf 111063023042568) (lf 61029942616103) (lf 61029942616103)) (node (lf 126452897726488) (lf 909828290536620064) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 221195) (lf 105562444988480) (lf 7969885246033140170794) (lf 221195)) (node (lf 94569476931722) (lf 1117004865827602490) (lf 94569476931722) (lf 94569476931722)) (node (lf 981897982089117834) (lf 134701315325990) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007267) (lf 909828289194442764) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 1035947770391609434) (lf 972885278631592004) (lf 10403111059)) (node (lf 12953460911) (lf 131948912394312) (lf 12953460911) (lf 12953460911)) (node (lf 117112149942421) (lf 138001997692998) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 855785094202769428) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 7114129432) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 137999446966280) (lf 16711622837) (lf 16711622837)) (node (lf 6376087631) (lf 891797393312530440) (lf 6376087631) (lf 6376087631)) (node (lf 3227975) (lf 8781559988681230073878) (lf 3227975) (lf 3227975))) (node (node (lf 11208532131) (lf 918828887755554860) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 134702523662358) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720617126) (lf 108858631045128) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 85770967367708) (lf 8191327234213792120864) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 1204357) (lf 1035922481355735084) (lf 8191246171619522560036) (lf 1204357)) (node (lf 12148121765) (lf 1116987273641803820) (lf 12148121765) (lf 12148121765)) (node (lf 47834058006599) (lf 1130511268944838682) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177933) (lf 7231790286609372577804) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980976582794) (lf 123154362794056) (lf 7969885249331675054128) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 136347495776314) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 1130511270421233712) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 6124994653782087483412) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 1117018060974129252) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466531) (lf 9150611997831264501844) (lf 1466531) (lf 1466531)) (node (lf 53332287348761) (lf 738667307118723080) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211543) (lf 909808495569223700) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 1080990361923141656) (lf 2214846491) (lf 2214846491)) (node (lf 4228341807) (lf 16442523656) (lf 4228341807) (lf 4228341807)) (node (lf 15101321377) (lf 909817289648668680) (lf 15101321377) (lf 15101321377)) (node (lf 3252619) (lf 7969786158045244817434) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 1008905281906409524) (lf 7453367402570055188518) (lf 1409359877)) (node (lf 1368227) (lf 8855392017465150701620) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 1130512368859136032) (lf 57729259987013) (lf 57729259987013)) (node (lf 110620845065368920025317422) (lf 828747003226963980) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 1035940073810214988) (lf 909835988728627270) (lf 1695883)) (node (lf 7449468971) (lf 9150620994035402981440) (lf 7449468971) (lf 7449468971)) (node (lf 15101190349) (lf 138003608961118) (lf 15101190349) (lf 15101190349)) (node (lf 1121531563521802424) (lf 693635713455046676) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13745439023113) (lf 1116978477548142616) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 9150612001129799385178) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930389) (lf 855765297221763080) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178789) (lf 720658410730946582) (lf 3178789) (lf 3178789))) (node (node (lf 53328528777241) (lf 981870486714122268) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557171361) (lf 1130514566540247052) (lf 106115557171361) (lf 106115557171361)) (node (lf 57181383442468) (lf 999892582073188360) (lf 57181383442468) (lf 57181383442468)) (node (lf 112159246352408) (lf 972862188887408666) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 319495) (lf 123154631229498) (lf 8781442906086034505770) (lf 319495)) (node (lf 25841543503907) (lf 105557948629050) (lf 25841543503907) (lf 25841543503907)) (node (lf 58829979639883) (lf 1130496976098770982) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194289) (lf 6272640659568023879692) (lf 16175194289) (lf 16175194289))) (node (node (lf 1319057) (lf 123154631229526) (lf 7969903271426765963326) (lf 1319057)) (node (lf 35737416622125) (lf 1008926169741606984) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 1103500669115629636) (lf 14698586323) (lf 14698586323)) (node (lf 7382745150) (lf 7453223277486374420500) (lf 7382745150) (lf 7382745150))) (node (node (lf 85232590957989897477251082) (lf 7114014744) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1107989974287270038) (lf 1080990361923174502) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1126021967331868874) (lf 891795194289242120) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244337) (lf 8191210135125922136086) (lf 3244337) (lf 3244337))) (node (node (lf 123156108116112) (lf 9150395803058917769260) (lf 123156108116112) (lf 123156108116112)) (node (lf 14161584323) (lf 1130512368053829652) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780423) (lf 130854232637448) (lf 65428391780423) (lf 65428391780423)) (node (lf 131950724382744) (lf 855771897110446112) (lf 131950724382744) (lf 131950724382744)))) (node (node (node (lf 1269899) (lf 981890281211904064) (lf 8191264189316566958122) (lf 1269899)) (node (lf 26941055131661) (lf 119852807929914) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336164282380) (lf 1130500274902138922) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023651) (lf 7453340366678639755276) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 1080983766665396314) (lf 909835983359918150) (lf 14161240211)) (node (lf 106114751766673) (lf 1117004865827684428) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098995421161226388) (lf 1130525565817438282) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326217) (lf 972878684514615316) (lf 3326217) (lf 3326217))) (node (node (lf 17594132365324) (lf 116554004594712) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820293674) (lf 137999849668616) (lf 34088820293674) (lf 34088820293674)) (node (lf 105784551419033653416149022) (lf 84669374873608) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162443) (lf 6051252716781923729434) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 8265096202707324796972) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 1103490770423824406) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 111057654333448) (lf 57731273498697) (lf 57731273498697)) (node (lf 1026906486276390940) (lf 7453232293481722200100) (lf 1026906486276390940) (lf 1026906486276390940)))))) (node (node (node (node (node (lf 548869) (lf 1080949681536499740) (lf 765702103586127908) (lf 548869)) (node (lf 29140078338083) (lf 8265123224305089069100) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377182341) (lf 134700241584150) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454227529) (lf 122052770775048) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42334217805837) (lf 105560230330379) (lf 909828291610361904) (lf 42334217805837)) (node (lf 24741830492172) (lf 1035947767908483130) (lf 24741830492172) (lf 24741830492172)) (node (lf 15906480331) (lf 1130512369530224682) (lf 15906480331) (lf 15906480331)) (node (lf 2056371) (lf 882782499758440460) (lf 2056371) (lf 2056371))) (node (node (lf 29139004497941) (lf 1035951066443415563) (lf 1071965570348154950) (lf 29139004497941)) (node (lf 16174686353) (lf 8855473095452583051340) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 134704670769240) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 7453340371076686266388) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186389) (lf 123151745466392) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559213) (lf 16845832200) (lf 12953559213) (lf 12953559213)) (node (lf 15034212558) (lf 882793492458504200) (lf 15034212558) (lf 15034212558)) (node (lf 3342667) (lf 7453205266386399789082) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335431) (lf 1116987273641295879) (lf 1071946878650482724) (lf 1335431)) (node (lf 15369281669) (lf 9150449850652492824628) (lf 15369281669) (lf 15369281669)) (node (lf 56630687948871) (lf 1130525562596212762) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080994217999302828) (lf 666609717644263436) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 647185) (lf 126450682888203) (lf 972874283515314224) (lf 647185)) (node (lf 8707655931444491223180) (lf 9150503900445091135552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449862223) (lf 134701986414640) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 8191029990041315360788) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 1080990363735162982) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 29140413874196) (lf 1117012562409111638) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526963769429) (lf 891789696731021320) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162395) (lf 7010456384819777716246) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 8486276978811053899804) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 1130484879725854732) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 882796790993436680) (lf 7181492323) (lf 7181492323)) (node (lf 126452897726475) (lf 972878684917268506) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 4630618117) (lf 98965375500340) (lf 8781541983078813581350) (lf 4630618117)) (node (lf 11879637157) (lf 1080962874132316212) (lf 11879637157) (lf 11879637157)) (node (lf 57730333745221) (lf 137999447556128) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080995317645164718) (lf 6051252709085342334988) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187857) (lf 981901276059746388) (lf 972888582535184458) (lf 1187857)) (node (lf 11879702695) (lf 116554004594760) (lf 11879702695) (lf 11879702695)) (node (lf 16174915729) (lf 1130512370872401982) (lf 16174915729) (lf 16174915729)) (node (lf 2007277) (lf 7010483405318030360596) (lf 2007277) (lf 2007277))) (node (node (lf 18143619751945) (lf 1035922479140667416) (lf 18143619751945) (lf 18143619751945)) (node (lf 16577454265) (lf 1117012562409242714) (lf 16577454265) (lf 16577454265)) (node (lf 16644833497) (lf 999880487445102600) (lf 16644833497) (lf 16644833497)) (node (lf 3227943) (lf 6494019608349008805910) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293649) (lf 1116978477548617756) (lf 53330676293649) (lf 53330676293649)) (node (lf 869299194305052832) (lf 1130534357749841932) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1099008066820260036) (lf 891809487940616200) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9328836632) (lf 7305676353091263610912) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 13745036271621) (lf 9060565050) (lf 1071957877793341482) (lf 13745036271621)) (node (lf 90067113590792198824411146) (lf 112155286896698) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 1130511269750145062) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 765688909446594572) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 131950455947350) (lf 7969885260326791331908) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 1035953265466703944) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 1103512763743715396) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 828755799856988180) (lf 3227907) (lf 3227907))) (node (node (lf 119857237680266) (lf 1116998268757737496) (lf 119857237680266) (lf 119857237680266)) (node (lf 1515701) (lf 137998104625160) (lf 1515701) (lf 1515701)) (node (lf 53332690034775) (lf 1071939182068416520) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244351) (lf 7453376400973216923670) (lf 3244351) (lf 3244351))) (node (node (lf 2617548835) (lf 94565114003500) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 137998642249748) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 972885277557686280) (lf 127008828350631) (lf 127008828350631)) (node (lf 810733704162213916) (lf 7453376406470775062560) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 548875) (lf 810742500255236140) (lf 909828290805055524) (lf 548875)) (node (lf 10773132750418740527108) (lf 9150593961442522431532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276495052932) (lf 1130493676758532122) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076604459) (lf 5903624713299868942348) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017453136398098442) (lf 112159246352456) (lf 1071957878195994672) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 1117015860944044090) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 1130525563669954602) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224480056518695862450) (lf 7969903243938975268876) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801187861) (lf 1117015862219309152) (lf 8781650089261079969866) (lf 46732801187861)) (node (lf 3557187619) (lf 1008922871206690900) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 1130534363252768862) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 882786897804951572) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638221) (lf 131948912230424) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684992669) (lf 134703462531080) (lf 12684992669) (lf 12684992669)) (node (lf 6510329944) (lf 999887084514967560) (lf 6510329944) (lf 6510329944)) (node (lf 3277151) (lf 7453223280784909303834) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597579) (lf 864790093830291508) (lf 7453277330577507614758) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1008905279020531764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486173379) (lf 1130494776672829472) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584211047) (lf 6493929530858903093260) (lf 7584211047) (lf 7584211047))) (node (node (lf 647215) (lf 136348502523976) (lf 104465953521726) (lf 647215)) (node (lf 1433647) (lf 981890278997311552) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 134703329247300) (lf 1958095) (lf 1958095)) (node (lf 66528373178456) (lf 6272586620770541846548) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 954862087519248516) (lf 131948912394247) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 103916265447573) (lf 1117018059967332438) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865689) (lf 675621309442588680) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293467) (lf 8191048005539336503318) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 9150395794262824747036) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421881) (lf 1130496974353940492) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007363) (lf 91266444738568) (lf 15504007363) (lf 15504007363)) (node (lf 94567328481304) (lf 8191210137324945391642) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 13221601413) (lf 1116991672963498036) (lf 8781559997477323096102) (lf 13221601413)) (node (lf 101166882275492) (lf 9150611980239078457396) (lf 101166882275492) (lf 101166882275492)) (node (lf 468422744657674308) (lf 138001058660388) (lf 468422744657674308) (lf 468422744657674308)) (node (lf 1974385) (lf 7305631306099873546252) (lf 1974385) (lf 1974385))) (node (node (lf 2214731785) (lf 1035944471588290644) (lf 118759604682840) (lf 2214731785)) (node (lf 12819226795) (lf 119852807929928) (lf 12819226795) (lf 12819226795)) (node (lf 131955221430416) (lf 134702925938750) (lf 131955221430416) (lf 131955221430416)) (node (lf 7986864223) (lf 7969714097152671875092) (lf 7986864223) (lf 7986864223))) (node (node (lf 1269787) (lf 98960878764056) (lf 1269787) (lf 1269787)) (node (lf 12819259543) (lf 9150666047623862812768) (lf 12819259543) (lf 12819259543)) (node (lf 50033349713947) (lf 720658405899026440) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162411) (lf 882806692101259286) (lf 3162411) (lf 3162411))) (node (node (lf 87046201075363972919787536) (lf 9150611967044938924060) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4765294659) (lf 1130494775867523092) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820014244) (lf 104465953177608) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 123154631229464) (lf 855785095008075808) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 9740205143286557491204) (lf 136347495383047) (lf 7453367404769078444074) (lf 9740205143286557491204)) (node (lf 783720904639398026) (lf 136347495497786) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 927853687049044106) (lf 1130514568285077542) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 64877763379250) (lf 792710507210866700) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10403094675) (lf 1026940571136852058) (lf 7969903274725300846660) (lf 10403094675)) (node (lf 11216124835161333661712) (lf 126450951569480) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48384216432660) (lf 1130522267014070342) (lf 48384216432660) (lf 48384216432660)) (node (lf 3293443) (lf 828759098391920660) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236565) (lf 123151745351704) (lf 18143888236565) (lf 18143888236565)) (node (lf 2039993) (lf 137998775795720) (lf 2039993) (lf 2039993)) (node (lf 6510338079) (lf 792718200033984520) (lf 6510338079) (lf 6510338079)) (node (lf 3342661) (lf 7969903249436533407766) (lf 3342661) (lf 3342661))) (node (node (lf 6644097059) (lf 918828887084433452) (lf 6644097059) (lf 6644097059)) (node (lf 42336097181763) (lf 1130494776001740822) (lf 42336097181763) (lf 42336097181763)) (node (lf 1108016365720846502) (lf 909835981346619400) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 918820095219302428) (lf 8191264183819008819232) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567060389932) (lf 7453367401470543560740) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 8855473077860397006892) (lf 15369281699) (lf 15369281699)) (node (lf 43435608825923) (lf 138001058578458) (lf 43435608825923) (lf 43435608825923)) (node (lf 60480320782378) (lf 6493920523659648335884) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 6346382602072256233604) (lf 9060401224) (lf 7453367408067613327408) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 1080990361923141690) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 134702523875376) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007221) (lf 1071933684510949388) (lf 2007221) (lf 2007221))) (node (node (lf 99516339626131) (lf 125353654567012) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482931) (lf 1117009263874195540) (lf 1482931) (lf 1482931)) (node (lf 48934106603545) (lf 675616911396012040) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195157) (lf 891794097059708948) (lf 3195157) (lf 3195157))) (node (node (lf 846764701413228684) (lf 1117015860944044056) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362592315) (lf 134704670638088) (lf 4362592315) (lf 4362592315)) (node (lf 6510280736) (lf 101166075904008) (lf 6510280736) (lf 6510280736)) (node (lf 3285391) (lf 7453250302382673575962) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 954862086377865268) (lf 1071957877524906022) (lf 7158066364012550996100)) (node (lf 1324114368157466630) (lf 9150503893848021368884) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 126457663250566) (lf 1130507970812559392) (lf 126457663250566) (lf 126457663250566)) (node (lf 7449960527) (lf 5903651734897633214476) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433745) (lf 981896878281670732) (lf 999906881764573252) (lf 1433745)) (node (lf 7449485359) (lf 9150611986836148224064) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 138002266783818) (lf 14966972615) (lf 14966972615)) (node (lf 136905775325369) (lf 7453178241490100633620) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256777031044682629126) (lf 85766739034136) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857885867424759956) (lf 1117024657037197398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426767385) (lf 765693303332175880) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244321) (lf 7305631311597431685142) (lf 3244321) (lf 3244321))) (node (node (lf 53328528793629) (lf 864776896133988380) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691389089) (lf 1130507969470382092) (lf 106115691389089) (lf 106115691389089)) (node (lf 55531981545509) (lf 891806189405683720) (lf 55531981545509) (lf 55531981545509)) (node (lf 105562444922904) (lf 891797395594592282) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 1105927) (lf 116557561364538) (lf 7453277332776530870314) (lf 1105927)) (node (lf 12349472934) (lf 1080962874132480052) (lf 12349472934) (lf 12349472934)) (node (lf 58829174317131) (lf 1130525563267301412) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584202800) (lf 7453223273088327909388) (lf 7584202800) (lf 7584202800))) (node (node (lf 11879456909) (lf 1117009265149542484) (lf 7453376422963449479230) (lf 11879456909)) (node (lf 16040583343) (lf 7114244168) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 1130512371275055172) (lf 5839167571) (lf 5839167571)) (node (lf 7919747166) (lf 6272631656766815633428) (lf 7919747166) (lf 7919747166))) (node (node (lf 50031738707987) (lf 1080962874132037656) (lf 50031738707987) (lf 50031738707987)) (node (lf 16577257623) (lf 1080989262411546724) (lf 16577257623) (lf 16577257623)) (node (lf 50033282596890) (lf 792716001010696200) (lf 50033282596890) (lf 50033282596890)) (node (lf 3309867) (lf 101165136936982) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454621) (lf 1116978477548781596) (lf 123708011454621) (lf 123708011454621)) (node (lf 6644392003) (lf 138001058529300) (lf 6644392003) (lf 6644392003)) (node (lf 65427989127207) (lf 118759604551688) (lf 65427989127207) (lf 65427989127207)) (node (lf 126450682494987) (lf 972878685319921696) (lf 126450682494987) (lf 126450682494987)))) (node (node (node (lf 352267) (lf 918839886428602432) (lf 891806191687614506) (lf 352267)) (node (lf 95668988559498) (lf 116554004594746) (lf 95668988559498) (lf 95668988559498)) (node (lf 1679437) (lf 137999850209318) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 972878683977744396) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 119853881704455) (lf 999906876395864132) (lf 12013723795)) (node (lf 16174686383) (lf 136347495776328) (lf 16174686383) (lf 16174686383)) (node (lf 119311307415701) (lf 1103512763877933126) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 882806691967041556) (lf 3227913) (lf 3227913))) (node (node (lf 17594132414484) (lf 131948912115736) (lf 17594132414484) (lf 17594132414484)) (node (lf 16711688377) (lf 134701180551176) (lf 16711688377) (lf 16711688377)) (node (lf 6376087583) (lf 909811792090447880) (lf 6376087583) (lf 6376087583)) (node (lf 3260743) (lf 8191327228716233981974) (lf 3260743) (lf 3260743))) (node (node (lf 11476967587) (lf 8412634126500250615852) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 138001058545686) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 1071965570347876360) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 85771235803164) (lf 972865487422292000) (lf 85771235803164) (lf 85771235803164))))) (node (node (node (node (lf 1335429) (lf 1035922479140667403) (lf 891802893152731172) (lf 1335429)) (node (lf 11611185285) (lf 9150666019036560490540) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 1103490770692259866) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175177901) (lf 7305577262904345001996) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046286980775231620) (lf 123154631229512) (lf 891809490222497840) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 1117024657037197370) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 1130512369932877872) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 828744804740546580) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 1117018061242564708) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466515) (lf 9150621005030519259220) (lf 1466515) (lf 1466515)) (node (lf 66526426882121) (lf 765688905285599240) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227927) (lf 8781559987581718446100) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 1117019159478976536) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893935505438) (lf 16845176840) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101272225) (lf 972867685371379720) (lf 15101272225) (lf 15101272225)) (node (lf 3187075) (lf 855785094605422618) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 1026919680415924276) (lf 882796793409601574) (lf 2483101701)) (node (lf 1433767) (lf 9150539922645040398388) (lf 1433767) (lf 1433767)) (node (lf 40136939708425) (lf 1103492970118201376) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058063) (lf 7010456379322219577356) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433735) (lf 112159515033676) (lf 972886383511928902) (lf 1433735)) (node (lf 4228243495) (lf 1080969471202246720) (lf 4228243495) (lf 4228243495)) (node (lf 16174932173) (lf 16443179112) (lf 16174932173) (lf 16174932173)) (node (lf 136905573990584) (lf 8781343814799604269076) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 48929945346069) (lf 94562832187416) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819308723) (lf 1035947768177016922) (lf 12819308723) (lf 12819308723)) (node (lf 136354476007636) (lf 882786895388639240) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195173) (lf 6272631657866327261206) (lf 3195173) (lf 3195173))) (node (node (lf 35736342732817) (lf 1116978477548503068) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115557105825) (lf 1130522263121756172) (lf 106115557105825) (lf 106115557105825)) (node (lf 55531914428452) (lf 93465468026888) (lf 55531914428452) (lf 55531914428452)) (node (lf 112159514787864) (lf 7305649331493499338784) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 581639) (lf 125353654517818) (lf 891813892698193962) (lf 581639)) (node (lf 32438747504683) (lf 918839882200645690) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979607107) (lf 1130500274633703462) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177905) (lf 7453232280287582666764) (lf 16175177905) (lf 16175177905))) (node (node (lf 1450129) (lf 125353386082390) (lf 8191264200311683235902) (lf 1450129)) (node (lf 35737416605713) (lf 1035947767908483144) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 1130522266879852612) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 7305658332095684329492) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 136347495383064) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107986675349635222) (lf 1117019159479009382) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1126021967331868826) (lf 909809593067159560) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260721) (lf 7305793441184017317910) (lf 3260721) (lf 3260721))) (node (node (lf 123158188531868) (lf 864785690750566444) (lf 123158188531868) (lf 123158188531868)) (node (lf 15235326147) (lf 1103492969312894996) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780391) (lf 891817184522125320) (lf 65428391780391) (lf 65428391780391)) (node (lf 136348502523928) (lf 7305793446681575456800) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 1400971) (lf 1026926277485690944) (lf 909820590197129258) (lf 1400971)) (node (lf 24741897609229) (lf 123151745466426) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167988748) (lf 138001058709546) (lf 5167988748) (lf 5167988748)) (node (lf 2023635) (lf 855760901994168332) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 1117012563684425818) (lf 8191327255104513048646) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 9150566957436944203852) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070629994644) (lf 134703731245130) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178765) (lf 999900282278887444) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397525) (lf 1035944469373550616) (lf 88521223397525) (lf 88521223397525)) (node (lf 34088820293658) (lf 134701583253512) (lf 34088820293658) (lf 34088820293658)) (node (lf 123710025195727) (lf 738678302235164680) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195211) (lf 6272613645666841002010) (lf 3195211) (lf 3195211))) (node (node (lf 12013887651) (lf 9150539918246993887276) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 1130512368188047382) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642343) (lf 1071967769371164680) (lf 66528037642343) (lf 66528037642343)) (node (lf 1035913685262712860) (lf 828755800930730020) (lf 1035913685262712860) (lf 1035913685262712860)))))))
set_option maxRecDepth 524288 in
private def p38011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x461c36283a3018a0e941e5835123ae485413c921885d71c4417592218de21d8290cc6c1243244cc90fd21d184e06b45f5521d834a06a46025219a432326290dc0070855486690b849b001212ac06886c30d82090c5b88b910cc22e7c254913d0ca2174c5a04009856e1b0417391a90eb2002402d805f0dc22fc45ff874f22ae09a43078c02a42f01d403b8c12a42b07d4026807b0d8a1b0c34386850d0619cc04d91a1066e03fc11781fb07fa171a627c2d300f6462403191870d8a0e8c1d2834306a246bc1e580c523ae313c63f8bf71932305c15e81a500ea126c02d91a901a22e1a909cc15034a2fca908cc13034a2fc2627cc992422313a8d0c07b03164682908c27b18fd483e3bf8462a41b1e7c38d520b80b600fc0678141234701a405891a30de548262838136a40f0d0c63f51b58f2e1cb28d7c6c501aa46628c4c1fd04ed461e8c482fda35e316c63d81e700ba461c13c86c50d860bf405180ab236a31248f48cab054a0b3c1d19201874a4802902c0b10e1a471e374874723650bf68c382fd19560b2417c83a285fb46bc62d8c7b03ce471c03d91870d8a1b0c16d82a5059e09dc0189191185a01d417e920301a631248ea8cc285fb0b3c8e3807b04ee009c17e849b0189480e15991fd80ba46fe8df80b0a387470c3a151c9834a04ca8d7d1c7230e0a646558ba301a201648d78c490526325415882fd23920e8c0ed82d3031631ec5f491b3007a1d0c37086f300d2330c09e8345181547268d791c8a3af06048ee51af974647f41698c7b238e461c14c8cab052632540f582b123ae46ba900c2e722a208ca8ffc79f0e8547f60d891c7230e0a6436283a323f70dac1e551f98f421ca28e3d18723ea0b241d19187238e47d636286c305520ab403f82cf23e90bf68c386c50d8602cc05b83a305fa036415491f7855a47d60fb8276a3e71b042c485830186075c1d151f1896616228f7c79f0ee147b639491eb8f421c2a8f4c2c907720e8a8c3d1871985479e39687970f05479639981caa37f46fc38851e3874603141d2849b0392478605891dfa3461cca8eec6c123b701f40b351d18d0e19ec030806306bd461e8db8c9523a24754624918719560d141a18c0b18f6016c0f582b9049a08cc62d8ba30e8600fc067814123b31b843798068a3ab0edc1d15187a36e32548c3827d178e01ec15891d10d8231248da8ba323b205b40b38345068630b46058c7b01ce07ac8ea51d9856201dc1d1834506860e946058c7b028207ac06991b500ba072439987370dc21ba438487430dee02c411a807100d2174420f804119f244d467451d1816e02ec8db8c95230e0b24655827b18b609f45e3804d012e0b4c63d81eb055e0d146058ba323ae31240c0818b23a1475e02e82330e861b8437980d1236a47540a0800300d1475602e8141026608cc8e9c7210f2e1d228e8cc2d01ce069402e8be9174604f401e80d1239f04cc03491cd8e36470e3cf86f2a35b1cd48cac7a10e2d461e8c391c3235a46dc64a83931816465435186d8a39711dc23051c998920edc66151c7876a330a8dbc07f236d47162448470a383030c2c45195a38203840739194a3870dac66151c180b60e8c15782d3026e31ec39181eb237f08cc8dec6f10e9546ee2d28612a3731d2c05886f10e2146ae36091aaa36f0b3c13951ada35a30b40d291aea35b46d462480a901461b0403e816702fe05b40c08be9178e010c04487010dca1d6c8da8c490156028c8d683a3074a0ee41738caaa36b1b040ce819f185a302c03e91aaa36707ac11951ad8d8202ec06191ad2363162468751afa30e302a8d6c6c1035a06a46058c2d235703d40b551a985ce469e05891a58eb2468e3cf8708a343012c04b519f8d82128c24f919d99f2455c681519b89ee04aa8ccc3cb0745465e2b98a04a32b464461651938d421b628c8c6c1231f01f40b5518d896e16228c5c69b0d6146261a18cc2a30f0d1466151858d0619ec2f7518385ae0e8a8c0c6c307420c148bfc66122fb12bc32651638712458a8bdc1bd0b2145e634e86030d5d45de0a98176a2eb1a6c36d516f8d2e45ba8b9c6a906db1a441b686baa2e31a94210850aa2df0c5c19b51678d52459a8b6c6910d7545ae0fc8036a2d307041d551678d220ddc35e46b98d221ae28b2c031006616ca8b1c1d30126065a8b0c6830cea44a2137c2cf04dd134e16682708997132c05c84d2a2bf1a4c27c515d8a26456e26b84e8a2b30074019840a852307dc148826ea2af020425883e108e945560768124a2a70ba48a8c743229f1e7c3ac47638f3e1d8a2f3c0650d1e179c21c514d870e1b328a5c0b903b910c60328430a2931ddc8a3c7970e4107ee05e80c1006d07e60fc81fb0d1d451603284b10861450e1988124a28312ec062513f8ad6164a89ec54b226644e23c6c79f0f191afe34886bea277167425684d0a2732e542a68b9aa26f1a5c11285cea26302041ed9130a26b12ac03283d9086544ce2ce84ad0b0944c624284a908d944be2558430843708b410d8036a25b0e3c366512b8d0a19dc894c3890d99449e22d8550a24b0b44139512383fa09ba890c45b0c2d447e22d8556a23b1a7c88dc5230d65059607e8164a233137c270803695571acc33383228cb30b8432c4aa38ace136c2a84aa19542146c28f8aa295432a842988aaaa22f2ab455985191549) (ReplayFast.packedGroup 6 0x994250860f0c7a1e543748747125e31cc4f2c05d17a524be36186610d8224bc5a28bd313931534608426584fa09ec13c80770c661b048ab82b7177a31bc62a8cfd00ba2f4c02684a70e8a1d1c37286e90e521c343ca863d04c20992319c4b7189d099603d86c122ae466461282b701b212ac04b8c4f02da33f425381a90162056406980e5188246845f041b7a332461c37680090d861a0c33d85f7139206dc13286330cc22742319c27b04f201dc92682b70d82194454b82e304c22cfc31980d90e42279405881551855279603d8077249a1c2c38686e50dd21dfc3a38bd318d631bc62583d308c601345da49d1a47e2d72132c1b7139201dc004924d2332461c37682b704ca30440f58bd30e8a1b943a882690c1e1c8461242658d8a1b0c4e4825b04ca0a941028221036e0024926867b0d0617dc8c386ed056e1c8491289d1134e194468049d18d82183c5778a95167e2d745a881530ca217044e883f3012a2c124d3cc6f172a2f4c068915284cb06dc4e48077001219ec34185f723321bb48c386c11412279450a82650c1e18dc3908c6f184a055490180d301a244f462041b7939201dc004924d0cf61a0c2fb9199230e1bb415b86c50d8247d44f881971a0a496c13e80cd1412279450a924b134e09940618153247630446068a0d036e480a92dc077175a2ea45d58bd301a606748dc523b8d8248ec50489e5142a285c4d3860f0986054c2388c249a0b1b0424d84a7094a486c5dd8cf1010211c413e85850986285a4f8c6ed230e1b0450189f1094e12948998cf0940703440668b6693e347d44e480770012493433d86830bee46648c386ed056e1b044f880b701720e8c92581d904fa161492a49f1a3ea2724004867b0d0617dc3769187068a01dc9269199056e1b0433d86732266495413e8a0913e2492c93386bd1432280c2b9851f1a09495603b8bad17522f0492d8bd2a4970adc3608a0913ca2854316924a93930024926867b0d0617dc8cc91870dda0adc360925518ba304c6438b81094a03449308baf00761dc4221843f191a32148988c8b13920374899926724be323c2a688f493932ebc60992170d8a1b040cb8c3102e249944e8845b1391499e2cf83a103c549960ce81710162022c931c7090f3e1bfa930d263001249545c08c8700f6498421f8c8501b2124c027809aa4c71bb40049255170203448c38c87094a31749269199056e1b1436191f5054a088403d9261009a110c21f8c8d190a0364249925f0826026406184f7099a167c0ca525580fe0b3c139925523e92a5e3168a9493a71b045a08a9702a6274a3b8c03b0de201b411a86f3002a1b843b8842a942f28543168a168e4312a4390521b8942129467546f18e861d2c37086f10de61de490d52618012495403d924d230e1bb415b8c5d190e2e0425280d101b2497c061872119160f4c21587710ef21b8437886f30e9601b40028234a4bf4664609921700c20314256925d8472323c92dc7470352496637492578e1a02c292ac07b059e09cc149924ea4a702c4384870d0dc21ba437987752437486c03652518f3a1dd2925d19907460e9417687590dc21c243a180b10472492a927c34504a1493602e805f18d5492e0aa8c10a49308d4923c1e504ed47161a28cbc97a707ac11a46ed80122f4c37651ab895a313a5e9c34504ad2ed623b809a8e4301ec36091c48ddb46ac06380a3176a461c0048c5f058201745f9924718fa07ac5c180cf1866475c60a823301ce1d243768721026604f464c8bd3076e49160c581daa47f098454b52138d0e19ec1af51af87a6141c21651ab976a01ec0048c5f230e49149238c7d235e030c91f91ab242548fe0f582c100ba48fc8cc8c15247a0b0402e87470dd21c3405881a9189e32928d7c00918be461c5da924718fa07ac03d9245247a0b0402e86c10d0e1a0c33d83a306d647448d7835f046603148cc8747182a1ba438680b10352329425b84b30bee327c65185e10c1e2a540aa8b3ea48f01ec167827305260e8c1b58250a48b01d403b8c1518fa46441679243806209da909d23d05820174058870d0dd21d1c02e82332366079463e82cf04ed46ae03d91ab242649068eb8c32a35706740cf8c1523562fca91fc2350baa32a25dac009230e317c8fa91b718fa07ac160805d04661d1c374870d176201cc91e8bb5016203245c1523d8d821284252921f9946455c64f5207818a00ac09c4bb58d822ed48cc8c150352067465291f3a26630ca8ccc07d2355313e3608588976b2fcc909819f035a477461991f3194900268c382d3189e47d4903800907460dac1a8824319321b141e583a501460af403b80630d822ed413e923b05ce1d643ad86e10dca1d3c380913301ba487c06291dd02fe12a40b68089000a010c134860f17c100268c39207189e47d48db82d300c646648ea83a306a2090c64c8bb5074a09f4004849b24760374062523b904618d4410519985a61b141a19198801301dc13e80cd001148e68ab8cf0a40f313c8fa91b7240d48de07080e72322304a91acc2122ae3092919c069000604ca175c2eb016148c63078cb6a45f0224916c2e70e0248ae3d0875aa453020490ac4a90189313e62782492429486690c80b0a44f1e7438f4abb957e18d455d52258d861982911c71f0f3a1c3290cc70f228e04ca90ac2d3235e313c03d918900c6)) (q (ReplayFast.packedGroup 6 0x4642908d20f05ae3022907c2db036d480e620819f1805469e186832298ef48fc5f5819d17d9315e618819d033e304c8cc8bf098ab02c48f58750985f1e7c3a74b518d82322c8ab8c86952f01fc167827703ca480a11dc1eb0bc208ea50bc05d236608e42f08c8693a31e743a349a78e6e24be3ce86f6924b017462b47958c1e31ba3b8c14103911ba6637915718d51b9602d80b1244604da370c6c10ee106de00491870d821a0c33d86ed056e06dc49786e118de2fbc62a808122ae016c2fb8c6b094a484c8d38c5d00ee1b9461791d5018611d401991911822069407380b10e1a1ba438f81370ee3141c2c48c728dcb01dc252805b056e1b0c0cf866118ee19442e989d11a091b860db80090d0e19ec1af805d0dca24bc0db91870dda0adc00486c30d0619ec33085ef0dc2300c5ca8d010ca217544ce8141188247541678c8b13a2269a370c6c122ae2d443708a170e4247d2370c6c122ae2d448d38795056e1b843288a9704c2324a370c05d124a26744e886371702321c5f88c930dc204f42228c3117a21dc48ea83b7175e02dc92251a7859e30261b583a296bb0374583c59f03c51e5606880cd0e422d9a372c1b7230e1bb400486e518122fba372c0090dda24bc33d91870d821a0c90891570bee1b943618661160d1b96004867b0d061b048c386ed125e469c0db879500b648448ab85f700ee0adc0f591b30e8a1b943a882690d86198455d920f05c233d42f08b5ca4231b0c341867b18de19842f7920f1a011e5692787952476322a3cac05b230e0adc36086830cf602048ab85f70746030c167847518ba321c01984a50bc2464455c8921047248443a386e90e1a1e5405882e50c79493e5f8923b859e0e8a8d3c1b700120dac9094bb58d8202048ab847109122eea583c6c118de31dc8ab865118d6174c5ae49d381a603445ba492f8dda00248c38bb5234e24bc30789d301a648ec1db8b06a477274c5da892f03d6461c307805d00f21bb415b86c323661d14372875104d20b7c1718661157d274e8c3892f0c1e48ec8d38bb5094201e437682b70012274c0cf81a5249e09f458383b70d861a0c33d86610bde2aec1708b5d0baa2f148eb8c2a95772ae43178abaa49f07ac02e924d84d2492e3a88c478dca1d148d94b078d861a0c33d86610bde483c62349d383d6480a497d23b176a461c25080790dda0adc4e991b7125e2c1c6188b810dc301740cf80b10e1a1ba43a387090dc21bcc0a08069000a324c2ea8234960f461c37681b709422ed48d3923b13a624bc8db923700ba0adc00486c30d0619ec8ea83b7016e030c0ed816d160e05fc5e886610bde324c5c086510baa04f44ce4b0780f21b049088c1301621c2c372872902b615342c48c8e925f46dc49749d3a4762ed402e9187094201e40db86ed056e09e48fa89d319262e0432880d11a0a067c90891d71861274e8fa807b24762ed48c384a100f206dc37680090d861b04341867b059e09dc109803103ca464491f920301a6303433085ef188e19442ea8b4113a62d7422d8095160d48fe0cf81a5181948ee5da9187094201e40db86ed001248ec5f8807f059e09dc109803103ca2fb48c880d317d60674901523b8c1e3022915c751244b48ac1744c098d861a0c33d86610bde3024907c6510baa2d728d3c009036e484a5dac009176a318262bc03d00d12ed68c380090dda0e4c5da8c2f076e1b0c341867b0cc217bc63b865107562aea5dad18700121bb40db8bb518ba183c5f786c30cc231dc3288b7d028226825dacbef00b6128403c82b700fe0b3c139827704f200c48c88c11034a084c61780d31a0a194463b42138d0e19ec8ea835e836f002410981b68bbb31bc2f08cea836f06dc00485dd176a315c63751538f421c02682d1a705d1315e00491870d82455c63585d318ed3156066872117592ed68c381b70bba1b042ea8bb522ae34025dad18716a317842ea8cf48bbf1b046088c250bc2455c61045dda33206dc00491870bba30442ea8c2a8bbb461c5a881b700120e4c2ef860f176a31cc3198c6b0bba1b6a2efd187036e0e4c2ef86db036e461c5a8860f176b1b0c360854d0c5e19845a24b51a332485c0db91870dda0adc00486c118ba304c02e85e1190e455c319892f1916323c25081a90a9a02c4385870d0dca1ba43bf874704661b042f08c8722ae322c25080150c6a119a59cc0d904cb013404b41b7a332461c37682b700121b040db91570c6609941098c5d191e304c64584a7160b01e4497805d0c664972506c1a90adf15bc058492f81a22e022b7c70d0dd21d1c11c421380fe0b3c13982770426493a132c1b70c6646648c386ed056e0024132856f0c1e27c4608892f18e527c603b805d03d62f4c134874513931e843a8492fa30e002437681b70ade183c36086830cf6153447bc5ef167d15be03b86330d82455c8cc8c2518de33f40d481eb094e480c0688b9484cb01dc31986c122ae466415b827904f609f4132865105c20b8c2b78c2518de33f40d4805d17a6129c8dc456f8d821284307892f0ade01744e488f68adf1284307892f00ee49542b786e90e8e2f4c63b457783ae0f2a2b7c07b0d821c3405881a90ade068c2bb8c0f16723034557804d01b2075c04b492f80ee2f0462b8c7300f6013402e80d901362f4c23b84930e8a338437283d1241d09963199199056e) (q (ReplayFast.packedGroup 6 0x312557cc9b19020ac403b80d314421b04061847519962abc16a8c6313e207ac2e882690c861d443279224955f326c64082b100ee034c5578cd2956b46645fc819f01a6016c360831504ee025406182af05a211c46698ccb00f22abe2508a739a0a194466849e79442221c8cc8bf900b6326c360816b02ce475c018803301de05b45db8bd900e6033402180890e021bfc3d0879f0e161d3c4f3827701860abc168847519a6332c25080b1226606b466649e7976e01cc64d8c81056209a40f581e918c631441248cac910f466451086c50d0e19ec361836306ba08fc8c4824906d60a944f348698e9e453c173423184621bb460a8a1b18320ad418986870cf608fc608835b00ba0dac43482d1185a29cc60681a1074e034c44391a90daa12946138633184129ce61686c10daa44cc61349eb861a0e0a4f3c9e7072e27aa434c05d1826485c0f5924c8463286c376831310d208c4608486998322884362918910d2279c1cb8a7313d521a636286c3054a092460b42318dda286c362823110d229ce1b583c294431b14361807f00f60aa44114869982201743768c151436306415a83130d8a1b043618aaf181a2ae454489e710d621a455a8c170e961d1c1b387910f3a28844ae86ef0ea609ac6098277006a07940fb82ad01aa076c0c58095179611cc539810b0206309422c80169573286c60886ed182a30641898ab901a22dc255cc2b5072e2ae255ac05d15692ae602e888905ce1d743ce8747156b46cc119924718252abe50d8c1100ba1bb460a8c19056a0c4c36081a1074e034c4438aaf05ce46a43ae849b0aea1e7461387470c6608e492a863b18592a46343867b06c5286e37692712422305250aca5718111bb618986870cf61bb452b8a91233230241d1835f05f20c141218a1b0c8a498450a4a9b876a305a548c3130dda295c339867b15220be41da8305236e286c6098a9b04861aec6158a150bfe287254dcc11057227c42e8862f0c8a0bf2548c3130dda284652b83a28ddb1bb48bf8c19072e45fc50882f905e20bec343867b1536090c1ad8a9118552a6e3228abb185928468bf8c190dda19cc34386830cf61b0c1cb89eb060a0dac50d835b048e090c61585c9142a17e45084a918d0619cc12686c30b922a6c125867b13d62ad417d82f1157e17e45488ab895370be41bb8305143628443028a1c8ddb1a1c33d89e705f60be41788a9b074631343764a918bde17cc25c86488ddb19cc34186c3182e09341b78c2b0b922a743028a9086271a1c33d83130dda303c52b9275233230241d1835f060a090c54d8a950c8a498293acc0f0dda0c4c60b91e924e9303e37683130ce61a0c361917f182e093460785c91522082c1b38a20a4cf091c1ad517f8d0e19ec626d19906ba4664343867b10cb092c1b146ed862619cc34386830cf61b0c93b86ed2332499c432836306ce09245108c4d0b92082c5484865a4ce21941b58a6290cb4664343867b0d860b8454d8363048608fc8bf46ed982e30541899277183221ac13c86c50d8249ec05b80c30dda303c13d828118262ea413a82d1003e30b404d80970daa309c2c284c315360b8453181d7078d1bb6189927710d609e412486ed1822306460a82b510d2219493c8c12a4f70ad4189886910d6219413c8273182609ec6078249182249e60f5924ba49609b293bca5724e2305c8ea9275868a25746068beb02822dc2938ca572302302464c526f8d4615b436d4a2599961284669431580fa0c52376c1f704e90c5613a803123210c4e343867b062a0e4c376838306260c349389199072e49bc343867b144a0dac1ae4a258d8a19cc3438a2506ce0cd2938c2790d82304c03f827504e6007c01a81f703fa02dc06182af058a0b4423a8c0f182230546168c2505020174119807909422ea43a5809b0f2211dc3c2846307a2124c60e46ed84f2097c376839724e2305c124824d16e230446158c1500b203448d9827d0e962ea43c8807b009a1bec06c809b09263074939c44b008201b2938cc0f182e19cc34186c30b920dac1b38a2504162ad2376d19907261a1c33d83970dda49be933926d84920d8a933d1990d0e19ec1ae46eda3321a1c33d835d233219cc34386830cf61b0c1b1836b06de090c56085c915721a6c55a85fb0d610c561bf8381062a0c3412f86ec8e2f46841e546ed8e2e2e243768b708e2f1b049338c1900fa46645fc926d186e05ac8eb80ef176e2f64064813d0e2d49b68cc8bf9019e050438bd26b00b201a437986f50f3e1e843a187172366318c9368bb704fe09f46288247193549b603e86c124d22f64088816d02cd49a603e86c124d149ae03e86c1007600f45db8bd924d303bc0c28168a4cf295c37683a306d6305a376ca570d8a1b0403e921302ce460460483a30dda020c0cd91e91931295e16b8a51859206da376d19924261b1433986870cf61bb418282f5076a0cdc1af824314ae191452892618c5e461a376c6c50dda2ec416b91d724bf30241e55181a3321a1c33d82db036e0b5c60483a323020d7a8d0c0d5234149760a0813d179a475c5d3525b9826183c6125237a2722dc28cbd19714154846908923705b6095a92ac6830cf6493e2f9864ca47f12bc062523b85620acc62e523785b606dc16b91832303090c8c08644a413016c6478c87246e06b490446e98946127c374521381de) (ReplayFast.packedGroup 6 0x6a403a805925262d4464280c90076128c96f4cdb85a20b5416582af018601646458ca318de03440f592f90c82340497d8ceb226a336c020844b00da1bcc3cf874304654bee06884a30bb24ae297cc1eb0c8617442ba83d6a5bf10fc96752a3887e494a3b0c54d035201d402c92df095e1924326864f0cba174413192a31996322c65183a301a20ac41d282ed0eba1d843ce87910e8e1c445e980b118de128c9458ceaa5471b0495152f78ad629aa978d1e919454b7e2a681570d8212bc324864d0cba174413192df25224a8e0408475005226c2948c4af0c921974131929125460314031806524a94a8e65186c50d864a8a96fc54d035201d45a8929325be324c25180c9056a4ae2131c07f04ee009c13152a380f62ef4154827d10214a466518c8b07261b1436180dd01b231041e38bbd0552277e13e89de93631b0404092f508e1098e36286c300fe09cc13b80c503ee4bc20abc15302ae098c4d89291017e0b5c9518ccca52330149488ccd07460e9495b8c4323aa32f2948c3792546323c013802304ed26c60a9815500ea01644d89291055e0b2c16b82d1256232049568c9b019200ec13e926301114a4625786c10c924a44040847108ea131c979c02901894a46257864d0ba2192432e89b10a9a098c0ab815302aa01d496c8ccb194634041d180d1074a4adc6208213248e4a2c6458ceb0562128c95c49b18a9a1b041bc9291004e008c01480bf018209dc4d8426380c2098c95191c519994a8e36286c306f2323c03f82d104e609dc0fb84af25e5098e03080590d821534948826325aa0b5c1d18351074a12bc97c86490c9a455c327865d0ba231bc65180d105664a8a131c061252215340ab815302aa01d402c86c1082a128c97b84af25f24ac466580c900760204238847508ee0f3404587030e021e743d086e70e16005c13180b0a5f312bc341867b05ae19341a885f2a5ef018436084af25d6322c640808108e20b5c32492f5898e0312948c54d0d8a1b0c1bc929125a601fc168827304ee07dc9778ceb09564bce32480c50cba4bc606c82aca5df01fc1688277006a1b0425a8474a5db17441eb529186f215340a9815500ea0164360841509464a4406e84af25d6322c949808108e2032401d80c508ee022c1579262a523128c20a854d00ea016436084af25d6322c6189293010211c4067803b08ee499415782b525214bae25786830cf601fc55a82d1249d4ba692392dca5cf1924945865d193d4b96687850718154b8e3908bc0a56333345db854d25614a4e6478baf0a9a4a4a970c3790a0e29f296fc65d18f94b5e61e92d724354a2636a9288a5bb320464792db8daa3252389c713016107c61bc860f03e14b66602854d18054b4694292d0a5af05c45da519d8d82467296ac6c1198e33348ab854d19954b4e5a8854d191d4b4664082bd19a54b3e05887090f3e1bcc03652cd88ee11c2965c13d02694b2602c814102694afe02c92bea58f08c492d8c2ca58b2ef45e3854d2587183c23352c18daa340a942c2bb25094afe05892bd8e121e7c37980592577010421f806c936311d464546d1868632f22a7c171136107c613686d10a9e07c222fc2bb06f2004c00a815f08be09b295cc44524a7016492941f3a2ae33f20f8c1f303e219ba95bc14117ed4ad60a0914ea437486c67c849d1a054ace38480b0a5631c8466549df874e0de44ef52afa51a0ad464051a5a34a02c291ac6c1093e128c91a51a5a34a0bb2956c6c1093e128c66592aba2ae331a954d2a905820b0c63152a998f60afc66952a78e422f1a91cd23919f94a0602c8075237d1b3e36a8c8087ab1784940437b8c1e2a24233837b0d9e0f528dcc60f15110f5e8dc823487ab0f541eb866ea5474a8c11c52a58c1e3202951d15105d94a860289142a533016494c529f86f20e7a94ec5990b054a6e02c8070a53300fc03452978282033c15991cea52b32549128c5aa5271c846455291955e31f2947c05923454a3615d82b11935476602c91d8a51717ac32652898c1e33f2934c03b007a2eb49348bcea50f0164020844b00d51ba636086e8a50b0b0c64a5283874e0bb2940c43f0855473e02c92330f221d2c1198011000a473a919c0590df61c8c919519f894e467a3b4c7970ed1477e05891df039d47668ec8708a3d7005c05891eb0dc549fe3c88756a4fb03b493d522583ee489293dc061027149d60d3807524e949e60fb82a88ef71db43bd527780f60a3c1395275873e05643b592718f221cba931d2630161498638580b0a3db0de405891ed02b1497603e80e102d1493663e83791935491e03f8ab4a44b01fc1458274a313269c0e4517f827a2f5a8a7c0e7026532b61bc826698a3136c2b38552989b0b241d14c0f80ee099a604d19101de066a5fcc39707512fde02c80cf033e07240998bcba44e1cda5e4c7970ea9059e362807d0d82059c8c880ef0336020c8cc925d1792051c5f64abf8eae1e443834abb80f6035c14c8264957347a460a4ab583fa0b3413b4aaf8cba1922539c4d90a5e13aa510c7110161286e60c919917f1279e8f491f4910f2fdc376d199182d0c4e186832484630c4c3768a1b046246644438bf913ce30dc0cf805b1936288436286c102d6059c0188025006603bc0cd8ab519022abc55c8cd314e6126c2508475199529ce158807701a629ca55cc4af01b2)))) (q (q (ReplayFast.packedGroup 6 0x1b4415e84a500ea01640f58a958bc20f5a3b0c86700ea069c3b0486781924b8a3b0cd0f057a1b048ab8cf1094a020402c80b10e121e7c37f8761194a1c842548a5117811d8636091571a1e33c425282bd00b202c4386879d0e8e4a8c68782bd19e2016411d8c7283e3055c1ea8d0f0d8205448ab8cf1094a020403a8c8f156a31cc16085e110ce07c466681a70ec1219e1ea8c8f02a2034494982c519491d863b086c122ae494c67847618d82455c678843f226233820a8c15707aa343c03a86830cf633f40a880c7019e03440648c43194a2f048f4807b199a0b0c647860f06f2219c3b082c7018a12ac67885ed1a1a174c54a476181a232940648bc10586323c0528d0f18e607ac13687530f3a1d1c3b085d51a191d86052805917a51c462f08a9485870b1493b415187aa33f40a882c319991b463688c728587055c1ea81b70592336c1d141f180ea016403f8ab5059e46dc6398277074609e416081e5074a08cc3a587430f221e7c388875901620b9c0ce8ca523d2310a0a8c15707aa343c250807500b2069c16180b10e161e843a88151248e07c4647415182ae0f5468784a100ea069c02c82c301621c2c3d0875118e60544647860f06f207ac136415187aa31cc0ab8d0f094201d40d38059058602c40a88ca50ec21944686476180fe0b0c058870d0f3a1d1c219cd0504f209d40f2823282a301fc38587a10dc61c243cf86ff07aa01d402c82c524ee09cc13b8bc104f2079401d8d03011211640a8801687ab055c219876107aa485492c80c925620b4c6808008a4b31d840ab843307aa485466982bd0102467c0d4807500b21b0405887090f3e1bfc9538009193649649584a5184fa2942953c43307aa4a8e1638d00a42b06a403a9215058e4bdc90a82c725454856953808100c6031c90a52a79a024a8e36a919f0576016405887090f3e1bfc65580810d824a9c92cc27d095229469668d0287ab10cc0ab925925460f5406492b105924bda1eac1570866496495180810d82030c23a83db079a0abc8cf81a900ea0164058870d0f3a1dd4528815719a6016496a8c6307aa3312951c0810d82030c23a83db079a0abc8ab919f035201d402c92a30162032436a92a6a5471b54386879d0eea467c02c8cf919d210fc2b98428a4b310cc92c8d0125ed49663b0815724b21b04219915725464af48cf80750352334c15e805901621c343ce8747047606dc63152bd836e331a951cd01086549660ab84330ec206a403a83790daa496406492a6a4b331ec0f582bb0d82455c040919f00b202c4384870b0f3e1e84379875104ce340465592bb04fa0f6c5e3848d08e5340636080810952037c97984749503176468947618866055c8cf81a900ea1d846698d01248e4b4c64082d3074600249498351074a47a45f88c3101ce141c95b86e502a618e45404d0182ae1d8466984330102467c0d480750d82340492c80c3055e0b3c162847525aa318c64d83db0bc203449518cc4a4b3340421986c101024b7a669d18719a534063b086c10866455c0ab919f035201d402c8c9518ba32041608d012526496495e4d0182ae325462e82c10866020436080c308ea0f6c68052bd8e3e48245f8834518fd1d86219876101860abc95e82c525e24bde39092fca5e3055c360843322ae020423a83db233e06a403a805901621c243cf86f30daa4aea96dc5e10add4aee02c8cf9257633a295ec15725b51d862198157233e06a403a80590d824a4c3b0924725a64a140589131257a3212949c081018e03249498277004e48523b0c15707264aa4219919f035201d402c80b10e121e7c37f86d50ec14b7e13b803525b312a423a4d03807602323b0c08100ea1b0464a827304ee09e401a81f708e6316c23b8489007e02345e344338a9a10cc96c854d02ae4b022eec0cf01a24bc4620443382ae1534681843319160af48cf81a900ea01642ee80b1019e03446208ca323d21b5466545dd82ae1534681843319160af40d480590e1a1e7438f87472582332c8e285dd18dd10ce0ab854d1a06467c0d4807525be1d8421952df81a20324651927717794b6652b8cca8bbb00241a891e925b24ad4620443380b201fc55a827718de009c01a81e505820f5c2e884330bb9471602c91b28ec302f40ab854d1a06467c0d4807500b22ad413b8c6f03ca0b048df415780ea016436081570ec247140409157096a4bbc23a8cf1191e0f6c6708041087e1c845e080c9243a0abc16582d5194a31cc13e81eb04ce01b4925c92f0ea5487604084b50d8211d401489b1936219228e2c76102ae01d402c8cfd238a0abc16582d505ae0b446528c73199a323c06881eb034e487467892df08ba492a96fc05901620f5c38485d10f3e44d43798ce124e6343290ec49d07ae176468651c5895e1d8467e815700ea192432e8ca504c6343464791c5034e4874666834506a2095a8e2c2b101a219342e8805922a233c49458c7303d62f4c1eb874708ba1e743a9826ca2a3034424e92b899eb0bb48a891b299cb471490e4cdb876a32f23b0c76105a20b5416582af018602ec2a681a902ae01d43608cdb22ae11c4390848508ea0f3468092fd25be130c97b8ce519ae112c67a4ce5888a10fc67252df80b2190c2e892df25f231aa96fc0590946496496f52fd81a203245d852df80b21dd43a3842b087e2f4c6334d018a9a) (ReplayFast.packedGroup 6 0x53c36286c101d61b4c8f483a3074a0d4461e92e7230e2fdc06f8d01018a01ec47d81970c1e1fe4620817117792fde6188bf101be050407380c517ee01ec0b88bae987b01d402c86110c720af4058870d0f3a1c7c2558c3c8da703ac0f982c7248e018c16d8151164a4b9c6748cf10da632ca674ccd301be34048dc80c48da71b043694cb38d9e3252592c4ad095e18e43688ab58daa32da368c4ab198d18e625784ab19f118462558c8681d707cc92381510d8203ac55a8aaf230e18e430885890da12ad607581f3248e054425791870c72184425686d08c7303ac0f982c706a2491c0a8807500b22fc468082bd180602c453692f90e15184603a86c101ce141c59286390dc903ae0f982c7248e054403a805901d62abc96880b10e161e843bf8611196601d402c81f3248e0b1c0758aaf25a202c403181510d822ad4369c37910b62822075c1f3248e01d402c80eb095e4b4405886d3095a3332369c70b0f421dfc25781f3248e12b43b040eb83e60b1c923815100ea016425792d101621c2c3d0877f01d618466408cd31a0229b466540eb80ea0164058870b0f421ca40a886c1156a0de454492bf02be1b543698ce901d603a489892c10c2219ba55ac6d5156946e66778cca99e3491c0a886c10b1232de3608cf1191e343c8ab8379237233f2659c70b0f421dfc0f992470d8231862c4876182a201d46878c8f0ec229b467e4c3d97fe4ad461e4bcb9796073a536c3d325851b463688c8e88bf069c0d48ccc83e707cc22f85db0592461c8cf84a11a02486c3198cfc88bf07cc16483a3076a47440a886c108be29b406f8d01155e0314637918700fe23ec3078c5c94db07cc0a8845f155e461c16483a3076a47443608a6d1966455c06f8cb7018a01fc47d860f18fd29b622f81f305920e8c1da91d102a21b04341867b082a29b48c385f70bc223d4504c0df0189117e0f991e9141212b422f4a0983e60b241d183b5141212ac6594c3585920e8c1da91e91869282625781f3230e0b241d183b518c201d402c82c125b5117e0d4819d18850dee15c91b283e7054436081f301be0dec24d8aaf144a2824955437b83e61b041bd8ce119990dee0f980df02a201d402c86c10352117c55792a919a602c438587a10efe2824663806522ae332c67780c5058a0dec6404cef8d8201fc95288fa9413334c63186c10d0619ec20a85e10bee23c447a8b3f150e031431682c51682320417982611411117e0f98c6300ea016425484ab095e332c66392a919a60f4c2f080b10e1a1e743ba842b088a33420f9c6c108be126c2c481f299af1b0424d858502a2053c362921b0e4244c48998599032e335c96b8cef089226f20f9c6c10bb6467c68784a5094207cc96f45db89362aba22fd1ab24922abc98281a700ea01649248aaf255202c40a886c10bb610548ab845f260e0de49448a88a60f0194978c6d5191e467606f92f688bf069c03a805901621c2c3d0877f0ea21ca40a886c1156a467406f837903d6117c230885b02ba099c23b808702da09e404e8bc68bb7054436086830cf617dc96f85db0bc223c459f8a8706f21b543168c8f25e22d022edc70b0f421ca40d3815100ea1b046878ab506f2057c54386d301d603a42ed866e955f0b2c5575249895e4aa492484ab25bd4926341867b082a17dc924930598e61b5463d5249834e01d402c80b10e1a1e743a380c3017a054436093050bc22a1c1bc86d52492323a982c1a700ea0164058870b0f421ca40a886c11a1e2ad425492c106f24c0e544930182be184436980eb01d219ba97fc77325f31e843bf52f780fe0b140624471810211c2978c2c525e14bce02c80b10e121e7c379806d000a0f5a978c07f04e60c0406252ed81b60772971c3c103b54b7e67886d519f14b5662e82c317594b4e5408c7aa59b2edc1618c80a4bf334c16b83a30d821b14899925ea44702c49118134a57b02c4384870d0f3e1e74379877500d6001c21452b18d8230da927c6830cf60abc9274c37a26630da953c14f033a31dc1a88c36a5470b2468052958d8244ca949c6c124ef020423a5259a3a20312929c2b70582317a8f9c6331879327603182c70189321636091f297571b048998c3105862eaa638cc9505862f1a536c6830cf631c22a7c0810d8212cc23a83db0b0a11c41bc825b07261b143618c850e4244cc2cc84c305520f1c2a78bb114da27841708a5c9763110c21f8cde8a9f1b140a78197193a2ec4619843f0a9d4856379879f0e8646ca8cdc2d5251546361d38a62990b1a0c33d82cb0c9a18cc2f940718d82126c2c2858b06f2069c02c8415093a486c64291330b324a446208cfb0596053465183a700e2269c0e74ce580b24bb2642c4430b3233ea638c2cb249d26d604086c1096611d41ed84530726053c3628b51190a129421f8c950e4248748998baf032e0b2c61883c702e231f41d389b482a346ac0a84c678d824634635473d80fe1c2c3d086e30e121e7c39e86f300ea0164139827704f2007c01881e503ee312c01f8017041e01b40728321088610fc5e78c712336319a54ac059152933862568588956b1c343ce8747192a01fc55a8c7b07264aa402c929503ce08ca66dc415093a4bac6454867856a0afc62f43d585a2098a0f8c6c102af12ec2c441518d82055c1ea815122ae33c40f888670ec2333467286d19a1e)) (q (ReplayFast.packedGroup 6 0x2f0413e89e28e7b07cc24d80eb0e7a0b54973921d093a328a39ec0eb193607c40f9873d193e474424f863319491cf60f980eb093a128c651854f194907c60f9849b01d605440f8919f0e4a1cf425284a117ee1b0491c473d8d8a1b046698d0f0b0a44cc2cc83c7189234241d3814d12c51c9691e8caa83e307cc075826719021c945a8849f03e2323a392c4a319b626d4647426789360f52131c3d518f907ce0758267036e099c16b84af0c9a090c13382d701d607cc13182b10e4a12bc324864f07460e94314839300ea016492f8c7303524692392c1f304c60ac4133845f85ae0e8c1d2805923661d0c3cf875905da193c219c4af0c91098e13382d701d60164257921d04c6324c219928b06a2313c64384450e4910ce0f980eb04ce0b5c25782630c9a174490e8c8b0d0619ec62e85f324762c12133c1f301d6054403a80590d82117c2199247255e02c438587a10e521d443bf873d0f2a1d841338cd3198e455c6658cef0c1e4b0c2328013002a11dc0ad826902da09e413e8bb701b20272133cb25255e117c03a86c106f22a2442d815f02ba0044072816d04ce09e413e827b176a283436a860f196e18cc67547618f2a1cf422f807500b207cc0758433248e4abc058870b0f421dfc384879f0dfe0544360876119a629b466580810e4212a45288bb68ec31e5439e845f00ea01640f980eb0866491c95780b10e161e843bf87510e520544360837910b6057c0ae8013002203940b6826704f209f413d8761141a1b546304a0d97d22f1c62d8051142d1d86360815106f2216c03a80b9095a12a43b092c50daa025c5f4805118b51e5639e8433248e05443608c9519021e54592858915691e563ca84330e7a491c360858925b91e56219924719021cf464a845f00ea01640f980eb255e02c438587a10efe12b436a87608e7b117c03a805903e603ac2199247255e02c438587a10ea21ca416a873d0f2a12bc326919b0ba2331c95c8cd08f2b0b54031815100ea1b041bc885b02be0044133827d095e487432680c52522174406c8bc5233645445dd473d85aa491c257864d2336174464392b9192510ce22f81f302a201d402c86c1175a4aa4058870b0e1a1e843ce87290ea21dfc3a384330e7a1e546638c6319a6455c6658bd3258617441e8913519891e560a8825b164a4aa422f80750d820de4544815f0022099c13e8bb5238a1e5463d473d88662eb439e8cc70da201948c284368e7b10cc5d68a0d18f6319c39e4a0d8866117c03a8059175a4aa405887090f3e1d640f98151168228342b780bf0186174461e86c10c6a18bc8dc8a88987b10dc67c4b4188662eb40a88c9523562ad2506c07f141910ce22f807500b22eb495480b10e1a1e743a3870b0f421d4439487090f3e1bcc0f9841508662d041bc8c630476334a5a0c67b0d0617dc0a880750d822a2442d815f02ba2a1c00880e502da18d41338be9257609e413e8053178e285e06c8096886719ec5d68683082a17dc954845f03e6054403a80590d8210cc6318c8119a601fc2f08b3f07ae079431686cf84ea09e46824433975a117c03a8059255202c42198c7b18ba1b3c627873d8daa31ca367c0c309521cf41e98c6e88672eb422f807500b24aa4058870d0f3a1d1c0f986cf142e01fc5a0864f08652d0633d8683082a17dc0a886c1187a17846788b40987b01d40f98c4f1a1e4bec6894a17882a285c64a46cf975a117c03a8059255202c438587a10efe02f406184ad0d9e283650682768d9f32543678760975b117c075807500b2312c61e928d01621c243cf86f3175a331c63181eb19ca44d4662927319a12eb603a805901621c2c3d087510e5207cc0a886c106f2216c0af815d002205b4133827904fa09ec5d68059240930f625780eb187a0f546404c3d88be312c25781f301d601d402c82b501621c243cf875907aa2d4462e8c3d1932193c176928319260e94618844d01ba2c1c6464c9980ea0164058870b0f421dfc25781510c92190c05b8ce5099e00548e5445f834e0674958845e98973264075928d03e6054403a80590d8202c438587a10e521d449048c6306f2216c0af815d002205b4133827904fa09ec5d6cbad1672312a904c70d0f3a1d1c8e24c99882a12bc975924f1902069c61e8445192528360f2928083e703ac0f98a0d036d098e1678262941b07cc1c980eb00ea016431484af05ae098c3268c7d0ba232649738c5f24be0ae45068ca499330b5c257864d0d0619ec20a85f3068632620f9c0eb03e646ac65941f381d6326c0d39209248e07ca904c0eb095e326c0d3815100ea0164360886701621c2c3d08729241247441ea8c4f18fa49349818ca4a41303ac64d81a7082a4bac0f9c1f318f94746360921ea3730e5c1764cf18c5a2cfa659cc9b19561b5465241f380ea0164075928d01621c2c3d0872904b60544360924d10b2057c07080e703e530f603a805901621c343ce87470e121e7c3798c5d00da00141194725882a323c6458bf107a6482428387250ef610a25a0c6c1168a18d45a042fda552494c17e46d3a4760ae462f41f382722fca075c1510d820b6c0f98063248e0b1c075849b0da64b9c61e8cd301be031431b88fa987b467c0a88cb717ef18cc66b46d389360b1c20a8d01155e486a075c1f301d6069c95391e9252a117a075c1f3058e491c03182db02a2) (q (ReplayFast.packedGroup 6 0x183c35d8bd08d9f1c243cf86f300b21aec5f443d585864aa40a883d511f201c46168725182a30946108c1100f21284367863301d51b3e068807f00e208c402c80b10e1a1e743a3856f046618ac0f286ce87ab0b0c0a8807104620f54923872523321b8447b928523561c94360807d02d603bc0709199082a486c038823100b21ba403c80b10e1a1e7438f88f110b2183c97292cb17d1216602c8bd110b2323a478c8f118151ba602c8c8b18062f8467e8077027a141c91143d58586054495488f9082a486c03886c1185a30946088a510bc201e40388c1501a24ae461542c380e21b0425782c307aa018c16a919b184201f48ee816b018a03bc50b43d5895e29c425786c10b12054425783d500fa46648ee86e10d8205ac01280ef150a0b444338059144a31749348bef179e31cc03b813d0dd2468a512c151095e0b0c1ea807d2332477437086c102d600940778a8505a200cc4338a2514fa10e454081eb00ee01642e88ce517a6127c3a58c0517c61e4409e9232950b285c0624a7d97fe29f45ee4a178d8a285a512cbd114fa2fc21eac86700e21b046128c110b1201c41ea8c1300f23054068805901d6309c91a9204858712bc36286c1144a01f48ee816b004a03bc16182d5018a285e06e80d903350b0e2578a25233229c40a886e10d8201f40b580ef10ce285c16882c318de2a066018be114fb04f48e74a7180e21b042c480ea8dc3033c068924125f90b0e24e807910ce1b0403e816b01de03848cc805901621c24386879f0f3a1bcc38f8747058647145f78bcf0dc24b2a161c6c100fa05ac077919917a22fc41618c5c944b12bc0a880710d82305461282b500f2289416a864d0ba230ac8a88a51834203ac8998c0c944b05440388c150d8216240388c1100f20ad40758c2725f630aa50bc41524a9283694692af18f90b0e09e892482a301c411886c104c60b0c60c8cd300fa05ac01981510c1e184696c8cca82a30b0c0a882c519010b0e13182c3141a491c163854f0c21283616186c10b1219ec131868712c601c461686d5184d153e36286c10a9d1c9603892c685870b0c0618263248e1c9430849b580ee1b9231ccbf1256e30c2308c071046230b4680925a858701c425680c3017a08c436082c30c7226d40b5803104ee18443078d01095633aa4dac4ab18410b0e0618d0100e203ac13192a90d0e19ec1618963a3320d8a161c49b018602f40388231185a3044612925b00f20b0c13b8ba903ca032454a48f9a3322a4247bc1ab1816300c478c60f17e11c968cc872490b3141c96547258d0e19ec125835c8da31764615454f80fa47740b5802501de153c06246bb807a04f4034454f81ae036c0cd4457a3de1bca131c4af155d054603886c11832320403e815083e701c43608c2519160546921816a81d706ac0d78c052332309a038c071018e033c06880eb02a24bf4619807b036e07c616b84af23aa49620a8c0eb00e2033c61a40eb80e2034406780eb03e607c40a880eb0d821a0c33d826300c60b1c680845719a633a466584ab0da2183c66885ed0ba62cfa22bc15100e2098c1638d0103e2031c36083791512216c64e84ad2512054403880eb018e098c360885b193a12ac33986830cf61b0c123824b0b92344c2f686bb150a2a1c2fd8a8c84c707c40a88071019203ac06386c10d0619ec1318bb719a601ec3908ccb0c1e23e422b84ab018a0bdc5a2862f11ed115e6318cd30d821a0c33d85f7198e178459f426383e2096c0a8807101d6033c36083791512115c20a915704c61b543078cb722663102131c6c100e2031c0a881f106f2216c42c80eb01a2096c13180c505ee195c54544578d8205440f8837901d62a24341867b0bee2a1c31a8c7b150233e2131c6c115121a0c33d84ab164a17dc543863525a507c603880d101d6033c0f881f3990a32ca0f8c071019203ac0678bab259a4ba403880c925aa033c5d580eb18e205440f881f3260e4b7a0f9c6c10d0619ec20a85e10bee23c497841f182a203ac341867b095617dc96f85e103e21b542228d0c83e31b0456f40eb895e2abc03880d104c6326c1bc81510d82031c97e807b10b2031416a8c5f019e30cc05180a500ea0164343867b06b646cc1b5854f0e9501c60758071036e01c40f9849b01d618a416b83a30c9a19241d2864f03e248741218393015e497c22b86370dd231ca31bc05919e9115e651849f194907c616b86290726099c90e8c8b093e497c647407183e603ac0a886c50d8207c4038919f0e4a115c1bc8a890c6e343c89983c718921d861d38a6088af07cc038919f0d8228946698ccd22ae129466b407183e207cc24d807100c6466c16a921d08ae331c24e8cca88af126c324921d02a21b041bc92911512216c22b80c5098e29c2038c1f309361b0403892ad0e7b1624666407180e21cf40f880eb02a21b1436083790ec244cc1e38a61074e47ca3b0c76103e21cf40f9837902a21b0463980ad015e01d402c86870cf60d6c8d9836b0e9629843c883a70e5e310c0ae879581ba1dfe0b681da8ec307c41bc81510d8207cc2bc8a7c8a9f1e440ed872f02da0572038c73d03e207cc24d8151029e1b14360849d094601c46668ccb0b0a4ac48998721226216640cb8bb7176205c44de407183e6128c24e80eb02a20de43b0854f00e11d8612d86c50d821b0c67e87210552) (ReplayFast.packedGroup 6 0x243608b8117062dd423a837901d60e9c3088a6314c22e4422d8a5f173e124c52e843d1719059e0048b8900122e5413181670156491c163806300122e8c5c0860f06f221ac0db41678012059c5c4463398aa09b2308c4b9233502ae05585df80122dc22eec07f224902ae05582c282af09ec4f140ab8d82338405581568adf0d9c092423580ba08d2133c07f0d8a1b0c8fb827281d700245d18b8116ea183c1bc918c815703ac36286c3015601fc168827304ee009c0fb82ad04ce035491f426781d602ac03f82d104e609e41338867034e01d42a7800916fa2dd44e9805d074e46a223ac6c50d860aa40048b8108ea2e0a055c0ab07ab00245ca40ab87aa01c4360913301d6219c0d3807500122df45cd805d188e02aa2a7c00917050f5625786c10b120f5223ac00916ea277c5b3445f8e1e02c21eac6c501d60f1c00486c117022e0c5ba923706f21d8217ec05d0add03ae07582c380122e22109c0df095603120f9c4db224d03ae075807f058a09dc0138167036f037c0b5c4ad0189059e131815780122e8c36a8b9a82a3498c04640eb84c603ac963413985ea0312075c26300e2002436086830cf62df45c48b9517460de43078a89246e18cc2fb8711172102ae3a887290a9a00245be8b8903d60de4980826c80e32e04004c0eb02a202ac16983a3074a0d44004807123d231dc0b384b30a9d01c600480ab07aa03aa004c0eb0272460405580eb00e2002409c807d05a6018c8ee83a30d8a0d0c1e581d3018a12ec1a8815117e606b46524071827203ac05582d306a20e8c1d2924723d2153c03881670976461a09cc0eb0c2202ae07586c10156020409c919902d600cc23a80c309660e8c10983a502cd04e60f980ab815604e40758157036d01c60a880710462315c307920282af03ac8cc86c105ae0e8c10983a502ae059e360807d02d603848ee816d233205440b392b7035a310a0b3cbed03463012055c13902a2028c05580eb00e201646088c1502ce01fc8db82cf04ee09e41d181e52401059e0388151014602ac075872508be304a0a8c0eb02a20bf4161816707ab1aec004416781d6054417e82c305a60d441d183a5248e020436091e907aa47740b581670a9e05b407084b50c720af48c343d582a203ac17e861105850bf607585df25461b82161c15101021b0409c83d502d600cc23a80c3093612d417e82c287ab05440f9c13901d601c46088c1505660f540db415181d601c411886c102a2491c16983a3074a0d440f985dd0bbe01f48ee816b0dc205b407091e904c618e4307918683e703ac0a882d306a20d0c1d192470d8a07cc367807d23ba1b4400483cb03a607c2368c6c10d9e01f40b580e123ba05b407583a3074a47a431c82bd04c6461a367c0710e4a304c1588263182907ce075815105a60d0c1d1806300b21b1436086cf00fa47740b5921301c2059c1e581d3018a126c36880b100ee01e40f946d181d60d0c02c870d0f3a1c7c368917f02651b46075834300e2221a0b3c6c100fa05ac07091dd02da03ac90982d306a20e8c1d2924700c601648f4854f02ce18e405c849b00ee478c0588bcd007a4762367c0eb02a218461a18071182d054607586870cf605442ef91990dc231341da835e8bbf034406780eb00e22ae4606415181d61b04343867b02a20abc1d183a50bbe01f48cc91dd02d6084c1af816d006203841da82770da618e22efc0eb055e0e8c0388c1105662a6c60a4151827203ac0db85df09361b040a8807d02d600948ee80eb24260b5c54245df81d6054452b82c38d8201f40b580e1006247740b6919901d601641d1821304ee0e940b3863900ee02c4384870d0f3e1e74399871f039204cc5f64151827203ac1c98071182a30946088151093e128492f8c2682a301c4612807901d601640588a970e1a471c609413981d601c4343867b05920e8c1da86ed06bd03ae03886c101d6306403e816b0066184403880eb14363064360807d02d603bc5ec813d02a21b84935823100f204e46319247190228343078cd305864a3c0d6819f186e3332161c49b093a466c663413980e203ac50d8139035a067c9588ccc827305440758c9b00e2286c60c86c100fa05ac0778bd9027a1b8449286f30f3e1c24159807900b202c424d849f0e7903ae0a880710d820b0c2ef8063248e283435d80eb0d82455c040807102721b4461041398d82020409c86cf0da305ac01992d88d9f01c402c86c1182a2fac90b8c2d01a21294058870d0f3a1dd42549293079a0f6c60e843f0852141c2c48c26827312a4949803302711aee03184b505aa26c22efc6c1058601c42ef80eba3e203aa2efc15110ce1b0416191570102114c03885df23a2308463580d1233205ac0778a7c8bbf054416186870cf6258c43383d508a601c402c8c2d182a30442ef84a501a212a494983db183a10fc97986f1001a08d21eac6c122ae01c402c84b525de4a4c01983db2322307460a8c211822304c020843f01a201b4379879f0e861b445e942c380e208c416183d5248e1c948cc88f705860f5492387250d8201f40b580ef02a21b848cc928500b21aec6018be1191600f409e807723b202c424d919f0b1233f235dc2c307aa491c39286c100fa05ac07781510dc24664942805900f21aec058849b093e12848d846bb80e208c492388f100b21c243cf86f30d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x32243a38eeb007a0344159805d04661d148de86fb1442126c03686e3079a105c3a5c43120e51d1e02587468def09943a586f71bc23f6c3cf876b1eb649f4783476584da27243b246f783d60acc1bd8745139209b41bc8d771f0e1bdc3cf8a899d6e49f4795474b83d601dc159805d00e203545448de11f563324068837b0e8a46f44e889c90df609a413c827b23424054783804d01ca00f43ab809b012e1b8c036813d0296063c7ad90ab21ba2a2c92b81a90e96437a545c3cd0936105c21890d6951301c406a81eb05660dec3a289c904da09a41bc827904f63e3c026809b012e063c544474ba4f6166c018874b03c52a266118750950b03943694a81a1223e6c82b8a7d85761e561bc81eb0ed309b41b0c75313a208ca1acc3590d020d82132cf93207240ac81783790576099472f827d019a09ac3aa927f0ed21c1c50183a5074e3f146d5803b0f2a0222538c0dd03b509967c99039034e40ac15d8379205e36ac5388fc5074e0e7c3b289c904da004493a816d01b20992538cf93034e0de453e8a7103163b82538cf9306f2069c5388a7d81aa0aec0ed8265074a1d543b4839e94e300f47c980e501aa03440d382bb06f205b40ac92750e560e9449781e300d2052c536c59f20911c360d7870c8eeb0ac43ba472785761c9a531c073245d0546039815087af01741eb4a618196499252fc07922a1297615992fa8c6f0acc31b46f180be1bc2528c19f24151b4e15d86d2944b01dc6564a1b856a4a0a50bc07914d908ee02f823a941b127c8d749f19542445a131c19f04c5084e03282128f43067c964479f833e4a5a3cec0731a051e6e15c89f08f33002491b4797801244e2036c05900d901a602c806880df0164037406b80b201aa0acc07502b108ce02e8232811b01cc046426980ee09a20adc07502b5057e03a815e8857017c215408980e60222231c07908c510a602f8428885b017c216415d80ea057211bc05d046d08e602e8238826f016c09b413580b604d2099c05b0265118603c846088cb01e4232408b80e6022a047c073011d09b603b826c88cf01e4233426b80ee09aa373c79d0dcd1e263ce87888e831e743a047198f3a1c623c9c79f25651b7e3cf86de8efb1e7c3be476d8eda1e6a3c8c76d0f251dbe3b6876e8f1f1e443cc478b8f2e1e3a39fc7970f151ce63cb87388dc71e8437146ef8f421cfa00bc6ef002d1bae37580168dcf1b9c00b46e38dc6005a36fc6df002d1d8606780590ec1280e1bc81a705760e7a500c059033a03440a3803d02de1d821bdc05d06f5278e073805b23911d3e0ce874e89a701fc269426f80fe09ba148c07f0521277e032912e9363037489d446d810211b204fc07b013d026e03d809a8b931a4c2e443398d2e0ce219dc697067511be040846e88e70204239427780fe09da138c07f04e109ce03f827292c701fc891427580fe09d227dc69509f5157e360855e8ac31b042b045638d82158a2aec6c10ab9026603d8098812f01ec04b409d80f602722e3c6930b8d173e34985ce8b971a4c2e545cd8d26173227fc69509fd13e634a84f889fb1a5427e43378d2e0cda19ec69706790cd634b83348d7b1a4435e416580fa05920b1c07d02c505a603e8168886b019421a443780ca10da492c3e1228923e60048b9a91ef00245cc48f180122e42443c00916e921a60048b6e90cf00245b5485980122e7a3a3c18b0e8d1e1e16b923e8eeb21a4134476b81a60acc02e8147242a24923b3c6210d991d868c480688e9f01d4072816f02b11bde1d381a101a207ac03b82b500f6051c49286f30dee1e7c3ce874f0e6e09a40e4827904f605b459c8f8e8eaf03444924751892a1b323a5c6cd0c420dc4117474781aa01ec04c809703b61d0c312838705491d0e06a807b0132025c312873d853e1b32396c62505491ca6394817102de3882394ce5102e63b32393c07706f209b43ab87910e0e1b4c00180888e4b0ad406983a705cd1c7e13487510eae1e843c8875b0e0e0b9c04483a50efd1b4e03b81a706f21b4c0ac471b834e01748a7471181ce069406886f30dee1e7c3ce871b0e6e4b2455181ca8e1f167c0ef46ed80ea1bb2132c07700f609b413581e904f209947fe470d8ae615d4372470b80ea05b40c5815901ca3a8a384c59f09a11c062cd81de88470f3421185d10936426c21cc06508711bb60af86d38da609b2374c59b0b0d1b868a585868da72f2439646d18f221daa35dc2bf00ba069c94f86bb23651b3e938874a8d771d1c3ce87668c7306ac8e744758ada280218ac76d0f0d059e0ab807105920ed41d140b18f3e1c9a038c07102ce0f540048b89170602c415a8474816301e48ee817f02da475c8cc80090d822e0c5b78a0316ce2dac15a805b0356010c18a80890e021e8438580b1093e44cc5cd4315801209e413e8315170111d68cc80091706274c5b78b7503560e9c9098b6b027600248cc8b6f00b601e436091dd02da072439c87970e1e02c424d849f0b122e6a131c0e3027604ca0b3c00902ce098a161c07d036d098e47c807082af00245c340eba462330a055c05b00ba2fba038c00916e200245c4807106f2098c07580ab248e0024161815704922e1a0abc00917061b1436086c316f20a940ab42c3801244f2038c0ab248e01c2131c0ab0012059e1258b8681d70b0c0048b950d8a059c1e380ab248e) (ReplayFast.packedGroup 6 0xd1401e8f2b027a038c59287570de61bd4617919504da469c0884a9794023e4a540c507026d1d46018822e85430364150463182da0492150c11514020d845408b9307aa012c069819d03d6017415880770542288493f826904f2025c04d81910ea10a865c983d500962e546ce82a103222a5c24d81eb0c612e5624d81eb04f618c63cd8b710ba2193c3188dff16fb0b5c3254b6f8b32160421883e30ac515a60ce8755139246d439c926102b6072c24d854b0ad2162c2c08dfa9503350c540834513c6357a540c13b17010d8650081eb00ee04541c98a8101a20d845be80dd16dd2e0e034803b1ce92dd60f58b8296df0d845408a01022a07ac38f8b6f1cea0edc1a281e31c6605142cf8e8e96df07ac38f8b519cea0d144f18e32967f03440f582b10f3609a45b887530c022d424a4c5d108723a2238fc0d1056201dc13e803b0e3d0d861b08fd501b20d8408a8a011502252459f8ecd068a3ce40a28fed068a3ce407381a5009603440f5805d056201dc1bd87450e9246f48fc89c9228e28841348137093609e404b816d02b6152c2b88fef0b32160259fc13d1e720d147ea494986c2280408a873d8e7a3f523bac3cf1fcd1cf61a289e31e710a8659f82a10e790d8654080d1140207ac03b811501aa25245ca8b7501aa034400481eb1df604f40a58f53196a431c1b0900f160e01345b780d500ee0e943ba86cd04f2026c3108b6b24f52e668e1837a972b03541db81e303b6062c5c4c345171204f40a5859f1edd2e46497806c97133a8c0a2859f1e3125264a48b88971b03443ab806900823c325c4c00903d60ac465a874717123bea592c0d1056209ec592494981aa07ac15883b703b6062c5508b8701aa25240ed818f031600243ab8bdf0d992a860f582b1154209ec76e8b898eae2e1e3798b83a3fe08ca550c0d103d60ac459282691dba1d4c49787569503280408a8aa1150203346944a8183d601dc1c98a811a512a866c58aa1022a0f545c987471a86375406a83b703c6167c6fc813f17030d146af4ab5892a026a550ca01156a2a825bece51150309f45404aa183d60ac45508d2896f30b5c153c4b901890a8e15386cb05452dd68d0818b04f21dd41d281da956b2ad46c54b71856248ac134436183d60ac413d8360956b280408a8ab51ba92dbe02680d5053e063c04b4ab581aa0edc55a827904f636740268097031e2e4c1ea80d512921b325b5c03101ee0cdc1174b67980630043a849e386f6474c4f14ab583d60ac41b0c26903d60ac41b04a638e06489c0994a0194023f1406981151b56298c72f827d02e200ec0448703206224bc03481411569298e531903096a324bc94d4b05925e01a2531cb051dc20d147a281410096034c5318279167e05b43888069008240f45a2c0d90926026a5a0c3d9081d1c460738141033a1bcc058871102b52cfe0258b3981b2025a531c2b1033a034c0a08a62964b07a401f8269249601a2582c05901a60674158807702de051c072803d00d21bcc37a86f901621e4c8ca873902b6044c0e584d90ad2154256fc04503d229b60448abf04d1280608a8a0114d92ae61a28f45027a278a55ac3451e8929b68188e5f076e0d147a28dab01ba29b2545d1cd00d129b601d80cd04fa076c0f1816d01121c0c4978069028a29b2540c3ab0ee9280608a8a01206126861ef83dd0d1d259602682a1092e026a4a4c2a113422524170896493430134150809b0c3a2682531d23313c649fc8a382690df200140344a0198de31b41a287471e8a3b846d580d1027a00f43b4c069239a278a132c7410ea5045613281151501175e1bc8768882f05cc5424115882e09940388115151641a48308e631f920e9c7cb81710bae400c06681a719120acc6dc803b0f3e28043b08a631e923bac0a6827900c20d2c1a080ed00a20cc483d8125025613cc0cb81f90d1e0e2456f822e8baf0acc0f7c0cd008a0a04531411584ca2a2c7cb84171cc62ad48348db9022a41820f6c0dd0999045601d80cd034e01d4159805d022a1d148de91530df62884036849b03da400c55c808b08ee0374266859f20f6113483f41ed807603348de86fb00da1d14377915303ce0a04108879d07e611ea08ac1a7056608cc11c801103de07b40f390031572045493e8eea822b00ec0668075056601742eb926124ae454c8ca91f9125e022c0ac815b00da01a40a591a7022a2a4626c83f109d1175e01d80cd15221bcc37a80b1232a05640ad91a70bae045256fc5ab111200da548ca9100d92ae60b68173155e3baa55ad0691e92069c6dc803b019a0acc8e7813d028a3bac83d8ab5047246f42cf86fb00da150427b906f089641fa55ac5d120fe17542ec908120e612e421b474b80ba08cc3a491bd228e1bec5108137093601b400b841d079a1d2a557c0ed25412a2e13281eb0566105c5458e43154309f454dc2690ea62a564e8837a951707ac159836104da09a41bc827d1cf9105e132841715011bde0a089e2882f099437b8f9720d236e420b8fc9074e2804775879f0e8749f47a44417a0d2069c03a8c8900e21d1c77580e5082e07bc0f681e7200601343a1816d1516052c830907b01aa2a5254bc2790ea2026a54ac59f06d6078a548c49b0ba2107c21b9072951700f40729069034e0acc3ab86f30dea02c48ff919502b608e408985d789b219bc2eb907e882f)) (q (ReplayFast.packedGroup 6 0x395c20b8edc97c3105c77d4bdf849a40524aec26b12ba35dc4f18bdd9abe0d146ea4bd982e21c3c1268d9c97a748348f24bd1833a069479c4bcf857207ac03b91fc92bb25746bb4bc987823e922ebc5d71bc12f1e2eb8e7c976b0a6c14e86cc953709e454d4b8180c203124aecde106f225724b2c1a7033a3f6a135c08f1f2640ac6d589651cbe09ac1648b8117922ed406f82bd209e032401d8bc6979b11dc0454bc9876a40c25e3c0690dea454c0448279178b19741844bb5811e40ac4b28e5f04d63e4c5da8daa978300ec0344bb5970203243878ffd049a40c25c0c16d02e23f1406d8b8084d736ac4b28e5f019240ac7c9903904d62ed25ddc0c309992ae606d84cf0ec7197c366426b9f2640ac6d589651cbe032401d808f00d205c47e280db02da40e40d383790576032402c80750de602c461787630f2609b4135801104f2057c2a58ab9164a0c2432e904f094e412c5c6c59d03c12c961d28a029573126c165904f094e412c2ce858092cb023c06b807b1b563e4c637902b18da2ae47e280cf171a2ed481c82c9164a00fc020803d1ffa40f47708abb12ca2ec60c886cc964b033c0ce805900ea01a4379892f241a2ec403080c50936495c15e8b25209d2ed65da86f300d2000c00286d2976b0de415d80b1185e2e54008826c971b035c0b6816f1dc2012c04b829b053a2e325d8c6f71e892e366378c6d0d992ae655c903096fb18743664ab9971a01ec6d5902b1f26023c5be818b1dc2039401e8ab90de601bc5d886d320720b241099041088a41325d8c1e9173709347fe4ab99f260394815920d01622e5455c9038972b0de40d38158971b05b45becb7d011d2e061dc81da96fb40c406b92e296cf0e3c30f82aa84d30b240db426583d209a413282108223049c09780f10669023e0478111210d2cfe25183d6964b01843c34adfa4f62a5e019843094db072c0458a01a2a61cd2088c08f022241823b0c03b02e21d823b5c4bb16f91c4615985d50ca218f22b4c2d72281107e25b843686c31c643814111811e3e9420f81eb0566044413e808f06c205c42b48dd48223023c7d2808f1cea0d8420f808f1baa04440a381410ed63bea088c1110e221dae93e8f528e3f269c0e5471181b20444025819d01a62e3413c8097013605b42498711172a42ca211c3d9054312dc2184115892642ca088c76b1df5023e08a8111011e40bc7cd90571cd601d41508fcd033a032c6e48b3f00760d142118f4a8e1f09fc56f42a1a0ae07ac7cd82b91cd6328465183b71b92032401d82a11de20d147a581a516ce0514850870f02da06342b4827904fe40240288bb1212e428c15c844b17690a86150813d152d15a601d80c914d90a8601d80c90541023e0888115083e0acc38f80d3011e3e5c72181eb04fa09a43a9892f068a3cac6bb803b028201a2047c08f0ad20d143cf8f4892930c341be4569856607ac2b4803b140115a63b58e21068a38cc0a08b251cae0cc415980d300ea067471980e70ad20104741876b1c4205045928e571d2225240b6871125361114744897589562eda4a4c051025e13dc747844d12e915a60a081eb00ba01a4379920d23fe1e4c36f87a113ca126c1e684271291023e6dc856917022e6c01c81eb01a60acc09d81431a52350c6fc827d02e22b7c02382691b3a379493f833109ee1c1c095808f006611dc2054569970207ac159805d01ce01d40698d2904fa05c42b48268973707ac1598d291403034c0b8827d14d91c7e20f811114023e5c7218f8703d635dc06e871e9403044408a83611cc63f246dc8b9b14022e8e1db814516ba41ea5cdcdb9019a1d1c500c3451e911d1e01d8768883f3e4c500902a822304541ea8111205e3e6c82b8dc90e8e3f3459f80cf033a01d420f82a096cf01d4211c0e70845107e06c82b903d6017401c8041212e124c04d827904d21e6c3a989c90ba224bc93091352536107c84d4423857207ac02e80690de647fc3c986df0846279259fc141152f0d147a54747a0ae32841a287471e963bc409e803d21460ae454b8aa1975201ba54bc0d50896113422290972142426c249859f09561332150c2b9175201a2088c3d5022a04448158c891b720a8477583451e921d1c3cf8fc8854300f47cb80d1068a3d2409e87688223036454b811502220a846bb83450f3e3caa150c0d90222034c54b83d5022a0a845508345167e05047b98345009603645cd8279012e026c0c88b66973707ac15882690f362dc43a985d10bb218044978f6700da44d40208f60971b034c06c81eb00ba0ac403b82690f362dc43a989c90ba2193c497926100d24a6c24d8041083e133c249843721c92cfe1a2804b01a6036459f82790136124c24a8b8d1ec23dcc5d19286971b012c1a28b3f04f2025c0b680d3171a2eec8784b95808201a25c6c04b04f2025c0c880d317464a1c66c86cc967f067406981eb00ba0ac403b8269167e1e6c3a989c91ee61744913926101ce1e8424d8427086e43f2550cb951542013406c81eb05622e6c59f82790136124c5c38b8c977701043888068976f0f642184bb5975201b25d8c33109ee04ac018822f0b8a1b325d6c3d908152eae01a840c97532dd43794ba383d60ac45c34b9f8d221b325cdc76b1e392e560a38141068a3a8a088ca9703d60ac41ea811506c2308c6bb8f87076e076c3a3816d1d6e) (q (ReplayFast.packedGroup 6 0x11dc01d817101151c361bc82b903d601dc79c870d1fdd17a62ba808f00720f943b4841724fa259431985e90e1f05340a086ed1edd1c2e2a585808ddb166431dc4ad0b0d17a60f582b906f23ce407381450dda3fb42a5929c8bcb17942f4868e8c673f6c0a08f5a882f176c31d8345057207ac02e89650c66028424d837901be176c030870f028e052c20b8fed1ca21c2c03d8fef018a129c1658ff28e1f259431980a109360de42ed8ecd029a3c643858adf16491c2e2cc927b0b0203842a586ec8c773bec0a38fd48c673c1c0a38fda8bb7176c79c81471d45176e09e81411d9915d63b483e5057200e404785750bb63adc5e48fa501b6076c0b6818b049a390c3878f8e8bb7036c0a58fa504d63ee22bac08f07ca1c2c626808f00720f943b486330e16176c06d81eb03b6078c0b6818b0b3a42ac2ba8e750596197439382790611176e06d82b903d601740ed81e302da062c2ce895d034e02842ed8575857207ac02e8379034e028413687530eaa27448da823502ba15d431d910e8e170ae40f583b907821d948554633a3d218cc4f180db057207ac02e90ab06f2069c050826d09361d548da8a7d15361c2c5f0463381b60f043198b8903c52ad655a813d02963dba55acea3028a3c62319c3c101b60ae40f5805d03b62ad40b6807b049a18ca55aca9b01b6076c0f1821302da167c2ce8ab5164b3c1c78d8f11034e128c0504a9b81b60b2c0ed81e302da167c2ce8a9b156b03940a586d321b92a6e7838f1f1e36069c25380a094fb07ac15c876493c704f477d495d849a2572385c07b03b60314030870a8ed30f940f58039011e278c6bb8d8b022a37546bb82b90ed2067453e8de1068a357c0a18df915360ed46fe80df17260f5415c81eb00ee2a1459283d70baa2ad46ff4b2597260f5424d8ab51bfe129c2528dfb16de37ba55ac2c901be197438a830895372f646944769809601446948a9b1b3904566c58d43022a04ec5ee876895433fc47f38fef0bb206a459f4a9b82e21c3a4f1c3e5057207ac01c808f01b62a846bb89e315351c36073870d0dd92a8606d81eb1aee350c550816d0ed20ee40f1859f1bf204fc5ee4aa19732375254dc1db02da062c694870f1b3a09346ea49e3877237843b2c3790eca2c92319c63312bb39f438790148c671b4c5f180e50e1e38821f2c0391b5618cc7e2814702823b8493e8f4486830d041a583e387ca0f8c34746339b5631bc6368039011e25740648e5f0c661cf4770495da062023c01c8dab0c663b8406d83c112ba397c5cc816d153640e41a289e303c52a6e15d870f1735278e2cf8f45028a41224aecc6f18da1cf65da91a08c67036c0a59031209209ae1e08b06831f01dc15d91ec814b0e3419a40a180ee0aec1bc86328073023c1358039018e02940508c89191636e406780c91f92398c39e818f20060934830418f9dd600f403d81e7031e0b24109907320fe11142ec806f0dbf470c11a418fa0c241a46458c8907824b8c0f1818f0b3a1b3483e829d0cbe0c2416586d52101028601c80a3018e09ac047895d0012033c06480a118463e1c72186df1d6e1cf602591a1150a1c5614d86cc8dbf002436f8f2b1f4a308c971818f17bd1b7e071837b23a604ca050c03912ba0324052826b01421e545a88e7c869f09e42e8879a814300e44ae80cf014a031c135808f01421b7c55a8fd5049a3f0401f834e8dbf0284025803912ba033c004826b03d60294063808f067e3f6c61f8379150a09b43a992270e821c6c79c80ed1762012c55d8097024a3f0413c8321007e083a19fc1eb15364682050c03912ba09ac04780a1019e0cfc39e434f85923fc4550807b088a084c7f3433f814a031c19f8efb059201ec10980a516ea1bcc01e806f01ca1c540048b8702da278c0898f53196a42f4273843f06aa0d3c36f90b2970f0ee406381da867f0ee45ba87150de60d145c3803d00de1dfc164807b042600f4072800913c6044c6008f6709ce10fc7b08347067e1b7e02784930837268420540a180722574067826b03d60284052805d0dbe3f6c766837901ca00f41368753125e274437383cd00de279420d85d1086a3f9a36fc03912ba0284052826b011e1b7c77d80e5007a2fb48554bef877e1b325f6c1eb00ba0de41368753125e2744373806f13ca0f3420d85d1086a42f236fc0c7014a002436f92e3031e1e546648bdf8d9a2a1400e927a8dbf02940508b8701ca00f45f68bdf03d60284052805d21c22fbc010804f21aa112c03786f323fe1b7c4f283cf0ba210d486b4bef999200240638a8517de2fc60c786cc97df02940638097013209e424982650b7243525f6c1eb00ba0de41368753125e489c4e886e700de1c6c4f283cd0836174421a8f66970f278c7514ab587724912542c29d15691da66f08a851a8504566a1816f1b1500e60478039022a2e1c8308f97068a3d241269003007e1da25c3c03920c200e41358115011e2e1c8344ba982da05c47e48b9981b64b8a5c3c2bf049a400c0f38b8725312e0e18b8334822b36e401cc26b011e257401c811505722dd43798b82822b093415c8ba9253201a401d8e5680732e6494c8069253600e4020803d17da035c8078299022a026a5f6c24d17da405c76e902307b2113481084f70926102a5f6c24d203211148114beb8b3a078a5f4c3bb0d992f865f08e7497c7) (ReplayFast.packedGroup 6 0x144c2754413910624ac348841308fa207c312848f12ca1b32247c883125619ec35c447d914e0fb4209847d12ba234223ec401122611f442188831256122e1ba86be88fb01cc03b828784160a1a209c8bb07da01e4039847c852f13542458297091e1d54312840988120084209448f852e229c26a88d110c2241c24589650a4a220c495869100e6123c5d88bbe891f229c26a88d110c2241c24589650a4a2f3a14bc8a709aa234443089070916149403c8077052e0fd41f8891311761d5424b907b091e07e224bc8a709aa234443089070a4a122c4b2829707ea244c3aa83f11176220c495869100e612245df448f8526173a14bc8a709aa2344430890709162594292888312561a44039807719be3a1483882970d99122e45384d511a221844838525110624ac348807900e6207c3b48ba312260fd42458cdf21de3a14366807900e6123c23e88ba89172e8c45384d511a22184483852500f201cc5ec8bc900aa104c24584971d1d2f665d18913114e13544688861120e207c3b48525110624ac5ec820b10860dd419e4bd980f201cc72c9021009e2ed624684129747229c26a88d110c2241c40f87690a4a1d545d18bd9176a2f242e34bd9910624ac3488bd18d061b325e4c8a709aa23444308907103e1da4292888312561a44039805517922f3c2468bbf977e1b325e7c88312561a4403c8cfb0d992f2645384d511a22184483852500f201cc20583db1d1e2f1e06c809a976b01e40398e592042173c5d8c04f091a2ea61ed840a9747220c495820517451da6441892b00e601dc3658287040a1da44898ba38d7219f42e447698a4a0fd43b484e890c3229c26a88d111ca135c28984eb10c220045cdc1090fad2cfe441892b0d7a220c1b7892a9107220c59f88d11512143c26ac4d509f52e662b58590971b137427d4b3f8d362cfc3594b8989ba13f25c3c39707012dd620084fc96e30c1433047558c421d523bfc69b0efd2dbe1c2822506792d4634485c90b8e01541ee840a967f14544724b25870a1b32583c31706712a8620085cc91072a84483810100ea01cc0bd880110c3218403a807707060e041868393072e210c4418365071a2b7e0eb83c4956b15b42c74aa18d361f5c29a86b295370c2c19245578b5a00da2aac56b0aa9135603a807909aa13742ab4a898d361aca542c3050795199627586650d6529f608f84fc940316b42d5803693c713742ae496580ea01dc1c587648aaf155c479495da2ba2392490c69f0d651e560ea80c48eff143c359477982420cea3aac75511751dd6087817a8e4f1c9c468476980ea01dc336838310c11d9643089eb10851d4e3aa88bb0c4224843a989128eab01e4039847e8ea701e403b873c8e970be41e14743895a1324062473d8b4a1862393c4d90aad1c5602e877924a246f492b800d04691c3e03c84a10f251c3602780988c671c340d286328e1b1c3479381ad1f5d1c360d581a7035e3cba383c0dd171918ce0d481a71eb917a61e9844508af10ac22b806c8bb703740b545d780b6141c5069149026d15d60ba808887cb0104068844b00d90e7e15a83a714421b441cf434f819a11e4023808c867f115c035426b85961974132c4af0c8d083e07a816283f3189424c41658ab205920c5c0891402072a08ac68f03f200dc2d5822e822306ac09940a181de05fc0b1408f82c6476c07e855c80cf09ec0f48b708073023c01c8067205636e40508fc9028e05043a18eea814341846dc81110142322c64480c90e7a398a050c11101b636e47cb8c8b19120454731803b03163d241a292e3175241a40c682bf049a400c0f3823301421d1424d9153011611dc55c418b9b723e5c08881151cc600ec03a81a501ce062c1078ba320d1083e15f874a8317079c1269002822b036c0c592e2822336e4775814b20f6036c13540a180ea017415f81a7237d019e01c808f07ca02840638115019e019c06481111ca23f5415c81eb00ba083c0258a85187e002415c824d1fe23f045d88097013209e424982650b723f82107cf870012176c766820f068a3f6a107c0e5187e01dc1bc86d304da05b4083875315761d043738fc1041e09e404b804f06821dd47f04111867e3e9419f8009069e39d48d0818b00960a7414d82990222105e34a86cc869f0cfc8f490ab069e29f4583434f9df6052c863433f87820d3c721833f1d6e052c5838fb8869f0f0415c81eb069e0cfc20b8e33068a2f1a20bc145160e3a3a19fc2b9067d0d3e1a781e30b3e0ae41a287951e0e052c86e434f960e2ad208acd77069e02841f28039011e04540638d8b019634a40258a8517260f545d88a850e2a025a08ac1eb02290d3e6ea83e5057207ac6bb834f068a175a1a7c0a1018e0f9404783c11abe313407381eb1bc21dfc36940a180721da42ba80a11f0e051c0a08a8886830d044ef40a18aea1da41f28039011e105c05085e924fa2f4416480df05720d3c0a08f531ee20ed45ba8bcf0dfe126c25384a31eea3d9c32e82130612133c03d827908ee1e74719434f97a20b2406f82b903d601dc7f78fd5076a2f3c550849b094e084c7f9802f0cba10e41a783088bd349f43878f39028a1bb47f640a1811e00e41f287690aea105c2f4927d12ca037c15c81eb00ba18cc1bc80a104da126c93f87070e1a05047b884a709463dd47b382cb0cba084c03d84cf1c66)))) (q (q (ReplayFast.packedGroup 6 0x33b473a8fe89cfb212c23e806519de33547ef8e7599323982735c44b08fa01940308e7519de39ac7af4e75889a11f403280611ed239ae0a087df0c061f52357c47d1a02019464c8cf300c23db4425847d1cc23fac0a087d50d5e1f7a72fc47d087e11142218e5f0a8e43d2730cc9b0d99397e221847d0bea33bc2228e5d8182161c8884e579ef233bc7b245f58bea11147298f22991b323464d8ed2991b015c646819f2345394e06085868beb030403285871e2917c62fa867d0be1393605a81e29c833be471fc4451e0138ce0328de09bff11f46804de19bc2113422190c29bfb3d3c0a08fd09bc342fc22290ce9b5736ac6e4c44b087e430a6d5d0b1088a42e26c7c191012d35a63b182569a2700ec479808a86c305d41b04d0f9a1e3e140b98e4e9a1f05d40b78e409a1b19b4333850a9a1301940308f37027a3b2a681c69b0dad3406298851911d533f626e858099f711f42a34cf983ce31c267ac47d0a7d33c601480190c3a186c2064cef89ee1522675d2ff08c13396060802919c92476012918e90970304360858511f120a6414884b04162472674cce91a3605cc6b44ce982ea05bc68c45c1841617021b0c08b06c2044a672c61d08dd115e00a800508ad337e1b7916c99b7135c8b84cd7870e0bfc1e54cad80c232b2669c1b10b21334635186da999b188c3664ccb821a13ba664c0651c0a17846f8489d9992227446d8533112d227628e8521113933263e687b90a321f12662c06500c238046b185051be532de6eb81431ab132b66528cad1a760184659c13b1ab132b60308ca51b0932ae0128019024e0e340954ca5994a05040a38e9e994b3b1409e8f32994708d48e981368fff210464287fe99431b0464fcc990d99326e05a81e30712077264cc0c1016a134430e84cc992b01846b18d8f0276351a649c375025511f61b7847c8ecb0e3c3b24c8f85b6094a646c06500c601840a081471d3a3a842ec8ea89917236c0e2887a99131f54643cc7b0fa132161c686cc8f631f943d84c8180ca01847a88dd302823f4a63ec7d50f7210843e24c7b80ca018c63bc5a90be531ce159871498e30acc1eb46f18de208d2512c1e7120f0b0411a478f89f204aa3c2c4b908711cbe05c81e28e0b03940b9815a8ab315648c7446388c618f43c7878482b30de413e870502b2000c00889068e0b1cbc8da927f0e0a2894002808898df15340af49078562241a636c1a501ce04da4b1c3e90d1d1e6e163828f12c50b8e03c860f03d60f5c11a879b0e9a0b8c3b6863c906b061c09747f1833603bc8c747b18f561f0408787b08fcb20d43f2810d0fe120d60848107106931ae030920698cf021c0be46af8d3a1aba631c5a50b753186334861298bf461c16b864498bb1a6c3574c5b8b52171a62bc5a30b752ea62e485c700aa2ea262ac62d2375312e1c78625012a0aa2114c07b00fe188c11482aa8dbf1b7c0364c49a0ca39e413e908c988f04246084c4385023982620c08100fa15823b0c19d0ec130fe353916c987b0f4c8f54c378a5e1f6261ac61b0d9930ce10591a6986308942e44c2f9d8a3ac40b88e1891c344744704c2d84420a8a615c38700f601fc17f8c0298330e2403d807d1831309e76081711c21308e22a845923d530862d285bc983b0984600c07f180230740b881731d853076600807b00fe38540b78e489833075c0cb4c1788b6184a602c08100fa30123e1cc1718321ecc08787c2983304240838836982f1eb43f3810d0fe5305674c8e0b02e23a6a608c4d70a2e13aa607c26108b6400a606c5a504c2116c30c4c0b80f601f40cb4c0589ba158a5f0c38b17c1300e30f82a8980301ec03f807d1c763dfc0ba8eae97ff00ec2f4c49d0bd12f8610e82aa97bf2f845ef8ec702e639325f0cbe11f052fde03d807d1f0238f40ba8eb0964b1a5c5924bf3861a0dfa5f6c401045d1c9e1c3872697c713642754be19d6605d471f4bdf82de05c470d4bdd82e6394a5ecc04f01352f3e31a9192840309841be41ff83fe08043474bcd978e0e3c04c4bc9893a0f4c21692ff08cd2efe25083d30bc210b25d8c079093e1e4a15fc2bf035e495a5d1c0cd01a6346a5cdc55f22612cfe06d80c495d707dc1384abf8c12181457849658bfe180c2fd8aea9173180c88a90530bc24402450c5a50b7d223e450888f07ea22e2450c3f707e22282214c2e107510cfe19f842892bb388c0a28e0a920f09f4483492b85620acc72e491380a204aa483c089157e303a479cb050e051c1e064803b0e0e1674266816d1799239603f82cf0189234607180e71c1922ee02d9222914f07a413f8c0e910716bc430c6ab0d1d210e05c80b70c91207e25285d30855104e258841290030c5c1c683368faf021c24147698cc61b5a14ec29d01ae026a3b2c095033509a613483ca8eab168c2de475389ae1444275472785f20f2a247c21d066911f6354916c825f03bc0b14129825e007409442978c5a1b620bcc29700e6123c400807502f205ec393847d120d1c9e2478801110624ac29e8b9b11a1123e441892b091e155635486b889ab1a242e3448f891e23cc03a807909aa155448344d5910624ac24788f300ea01e429e8726892f137427c448f891e01d403b838d0ec9123e360888312561a443a986cc88fb06f43eb441387c210e214bc413052e04044538b3f0cfe13e447288d109ae) (q (ReplayFast.packedGroup 6 0x43fc22691048e37009400c832f031a0492009c8c9121a331403280610b3a004c6e98d591bae2fb46c24013919233bc4868cc50b3a313c0e380c1016a019403180610f4a133c40e80130882111c5c78d5d1b5236246f18ec3028633c4693871b0cba17c46fb85d50fa922060b18d748e37313c0328b8f0d9a0cbc2ce8d89004a00643bb88810e3635d40c381248e37032c03280611aba067c0318da9017e05c40e58737244e1c6c1d18dde8eef018c1294013903a02d406084cf189e0194009877717463b0c693843b1a491dde05a80c1099e3a3c7618d2c8027018c6d7881d00ca1ddc6fa8c4f1d1e02d406084cf19e21b34039859d00c2015c6b28d910a0a050c0cf80cb1166197470482c1094a178400948b380c235942828dcd1166323c6cfcdbf04fa205a647c0bf004e09c2459c59d1b2201846b28505071e20d46be81710fe921061408d048eef01946fa843b1bd5004e45d8777002610b240ecc4f016a03042678b971d8634ac7018c4f1d8e0cbc01280191afe018c6d680651be217642ce8d8d019601cc0308d61033e22cc647865d0be23814126881d10820b042528d9f040e0f5a459c0631b5a01946f880cb00e601846b0819f017e009c15988b304fa09c46dd48b38c9e015c4598d049d8f2e5c0328df10d9a380c678843d1bcd3b0e05a8019179a2f1c74ec61f0d991e9648680650f4a3a74759cdf11d3f379c21e8e029b1f02d400c8d8e9d3b1e94488c0651222378c2238df4974701945cb8b8f08762e2a488c43b088237aa3d2ccef121a331462784911d1e1b3419787a5004a00640138e85122204923d2c1c719de23244868cc508ee121424984911d1e1e9462786cd065e130c05f80b5004a00645d18c8f1b3b0c246bfc38f0249323e0328d7e9747018c64747a58b3a313c5d188810f49313e0608c4e91030cc4012801911021b325d1c06517461b341dd8d7f9b9a371c2208dca9747232c2a747a5874a0b6c3d2892b870e0ab23d2ce9d174602fc032806100ae009c13887a512563a7c7598d9b1aa2367c6bf8d9d033e3abc24e91e09d670114916808c9d5f050c0cf81ce9d3f018c15982b11b4524ae5d1806500c6018402b8d271a3634a468b892b033e12748d44e9d817e009c13c82711d3a347413d8d1e9d3b09f41408d929d1f00a400c86950d26103a662c0651c0237cc2208e06921b2324677806500520064486859911f237cc703843d198a37a272fc4f71d0a397627b8cf499fb009400c869719f932ae05f80250032009c1978cab024a13dc1c782711b6933f634a812a91970304014929302cd22ce20e8816911f223c45983f311952436464890d087e112c03285992209243646481c719de16644864cf580520064207862108152436004802900322434662859f1fc5331627b8cf4921b24340328061004a00640678cfd21d243047b584f7033e04ac093833102da331480e4cfd888a33f427b90f699fb43dc0048029003233d6207840b0c423a12662c71f253124360048029004a006448684f7081e102c09581270d2632163108c84921b01842cc859f1ec605047f148c999f62322480cddb087a3742464c8c91202111472e4901838e030446d8587198923260e3847d121a01944808cfd119214ac67a8df121ce394e225910099fb33ec48080c100ca394c87f8cfd09f124060e3847d121a2404464852b0a7e397a480c1c719de11f44868dff00ca13dc20089010c12394c8804e898cce0c92729c1c708fa394c4864dff818202d42664cef99de37fa680c0651d6a3b2c0c98d011c3d394e28f88da9bff01946a08f1501823c5c2268f131bdb16642c34cef99de11142218f211e4616647294c8d9e4a19743668ef305663232689c1711a2534060b887aa99df351c677847d113a151c6a24cef80c234bc2ce8d3317da16646a24bed828617d628287c4838f162c2fa81c71ca6351a3bbc77724a2451c92b800b0269071e6ff858b08fa17d403281c70a8e37c245cc02500321b345928881871204920e3c47d1a02071a425c62900ca018c2e985f10faa07145b88880838f17d40e388b9109611f42a38bec990f382421e8dec97db030405a80250032009c5cb8d9f1c06133464c8331122610f40928de70d9a24461c78bec917311f42fa85471bad16563ef86b322f21ad434c87d50c12321a0e3c47d038e34042ca41c7840a17d406080b500c613440e3865d04a520a62d485c8838f326406080b5099a134410280631d12095403180650be211dc102884b08fa015c0128019038e33bc2e785490d2a1b34197812505f6061c0c888290d5e36bc7048d7d1a5a12941608075008a2982357c6030c1224420e3c1c70d9a2e742208b96838f018c03285f100c20eec3578531117238146b08dad0f4e220425282c1033e079c0e383d69d13018c10282529d0b009400c812b024e1a5c6424e838566015c8df4e6ba5f21d1272bc07914a11abe494842111d517d62fa847d0d5e39ac72b8e5d1a02397a72ec4431cb9395e735806300ca17c4425847d018202d4030850f19de152434a8e83087e395c81f84d11932197473090990f3e3f92741c47d0a921a5403180650be2212c06080b500c241147b684d119321974730909f0f3e3faa73ec19f239d39ae23e844d088a151c72fc0c100ca161c87f46af8bea212c0328e5f0d5e11342258e6b1cfa) (ReplayFast.packedGroup 6 0x3d92246c1c70026030405a806100520064464848d081613dc46384451d52141c266859f0f8a050476948c78052006420584f7081a018c0308d2f1a6a352428385d911c618c63558c7a891b231c0e38029004a006424684f71cba103c09583310c6217223b9c061034606b46a746318d06397a246c4770026232425188c71d1e071c2b280bf016a018c02b88670ee62a540d68507091a111477188b3090a124c261859f1e3a389c7698079028218c44888ebd1de62fa41848765011d12360d684a3018202fc03180571a6a12346a484850926130c2cf85d91a8634546998a0d0196494492b82c10c92352a54ac06114d91dce464801300c21dcc2838a6d9a5e24362228ea88ee7004c464890d088a1dca3cec0110dc91dce486886708ee128c74780c1016a018c0308ee31d5222cc242849309a206b478e8e2700f20f4c01d80c90ee610b45df8c8c8ee7032403c80631dc602fc02b80270ee649448a992570f3a0ae413c82711dd9243623b84a300c6018402b8d2f1a6a12146a183d31a921764506877325f211842a5854d123a34c2246c07300f234542468d429193019447881c70026232472f806511e23a3c45986cd0b3e162c05a8061004a00646a08ea11d9606b40a0890d179a34040b180651a8201847508141019e018c76f80bf004e05b41c781cb04e21cdc54a8ee8921b01946a080611d42050406781ad0b16159423b84850926387c01d86311d6a023c0b68a6c8c63050431848c9838e004c2b2806511e2030405a84cd1cbe12142a08e8f116613c42ae849300ca01847508d4111e21b3448e8c9b1a02050476548c79d1e0fb40e3850f0026030405a806500c600a400c8157116623242058477090a124c4868ef91ce631cc26888c7106a35a2463c065217a15947d185610a9a13bc4634c7380ca374c06481570b3e32047e986cd106a344c7d1490d80520064464840b090a22cc0ab8e8f00261594030890d1a7635646ea85070d9a20d46b887a58ac21e92486c157038e397c71f48c9838e019427b8e411a751e962a688d88e3707042cb4631819e344a0e3c013038e2324004890d0c6231cc21f844508861e942b290f51e4222cc38d86cc98e72324032806118e636767b4844d1ed935fe84e844d213d31ce00981c71192243431880090aca01946bf814518e535fe4648013038e243431885651afe140c3e24d7f80120194639cf1319da1c6c3668ab991662072488c0d105661e4c45d86f3000601a2318c89d018202d4266847700c6018402b802500322444222828d1e42429c8298f79090a124c06882b3035a442c74a8bb10076094c37f808b066218c2488c89d018202d4266847709a2193c032806300c2015c01280191e2642747b49043103a03440d682b3090a124c87d8e8b00f2127c5d8803b1a0a1bfc045828102da450c80d490d9c662326032890d038e004c464889d018202d4266806500c6018402b8dcb1be235846d684a3035a380c21e85d91bce12142498df91a5628340668c729193004c03289111be22e5c47b856515721c6c701843d1192379a488c0130aca2ae438d89111d1e22cc6bf844110b21b326bfc9111d1e33c60328cef91e21b32664c0c1017e00a49498ba3a3aa01c238dc71b0b412ae60328ab88b1b1b341de85a0838f01940e3858d15733504512cd45088235222c6c1c70b1a236e22284431e4116360328f13089a3c5a0e3c013038e01942c68de10aca030405a806500c60184126871b0b421344266865d0be2236c222844320a63de488a85070bc2238a46dc06500c6018440e8485144a113480d8fe91ed2410c88188db21f52896032806300c2441c80f90451eda3fac87e88db894e0b0472b458d8aca030405a806500c2289438d85a109a2197455c8df11aba3624281858d11b52ae603180650be2018455c8d611b5a332428388e29573140422088db0b1a3642512c065121b374c6eb84411bb5071e4658065038e38cc6e98dd7170a10ec6e888c991661b320e3c1c70025207640e90e7089a43aa40ec4491ca5071e03281c71d1e2e8c377c28d19da112466a428d887e111422190f4838f232c2b286cd038e168464c41c791961b3406080bf016a0f0455c87630c4a0c22009c1c719de23244868013051a1bbc21f84430f4a1114004806521ea22cc366881d144a3782662c02500320e2c6bf4a25817e02d40318061077609348128ff720a63de401f80cf0282067c03486f30df247fc39c81cb198a0c2432e91150bc22892662c29b106a3a540b88fbc991f07ac1eb46ef99de23244868013051a110c377881d088a018c0308ff720a63de43cf90a6903b167438d90cc8ddf10fc22186ef0f4b3a3c66e46ef8886111421f80090d9a22cc87a428d9192243400987a50012019403180610b3a207485f8f6920863fa467680cf0282440422590e711661b34146879f21390a3603283bb049a406c01f806500c6410c05f80b500d21bcc37a91ff0dde0a34184865d22061754512428d83ce09e4146821120ea17f4627c2b913c92076486801300ca3784009844d08922324677890d0f4a16740328feb103a43aa459c0c1016a124467884ce903b01840328f6d033e05040678cf300c6411400480c1017e02d401280190f3e427c40e84cf09221b3419783bb1b39207603280611eda018c822865d220e0b048e747a580ca))) (q (ReplayFast.packedGroup 6 0x19405f8057004e1ddc17d865d04e21e9c3de87c10e1e439422590fc8f8343b422591068f7b0b0415c90788f4f019403180611e8641048148ffb208e01e415e84a114a10cbe0238013028e033c01e832f0d732c1439b432f8b16011c0098147019e019401281cb02da0cbc33bc1631a1d12360328013008e0cbc0ba848d11663a042258e8c891b01945dc8cee865f05bc0b6806511e202d401280190132124c24481c7065e05a42468cd50cbd123605a80190132122403288f10892197c33b8ced0b321572197c06511e2307c32f41c7816a05b400c809702de051c067803d00ca018c0308057004a0a5414f81631f663e347ca8fb11f223ca41e8929901c615bc37a404780ca23c400980bf016a00645c78dd3038e12346c48047065e032c0698d271b8e197c24a8be905362f342618308865f162c03280611aba04ec197457187a215ba281c1750a0515be03b81eb0dc5140e065808a891b01945c788f11cea0194246859f1be1123603280611aba04fc3e24487808605cc0894451804a060c0b1432f80ca01846ae819f00ae0cbc0e58737244e098a197c065004a05b40b78880838f011c03280611aba004c08081c71b1204ec19780650a1e37d46e984510fbe1adc29e848709861f6c30086071911121e3e08065005200643de840b07e2378a228c0651bea1f441f68450865f01946f8851f0a261f7c3e086b90cfe13ea0e3c06500c235742ce859f1be6140c6f841c38d1213f20c8c40109aa13f2023c065113a33ec6f84013818202fc05a806500c6018402b80250032009c009848d0ade06442668c9908ee071c41a81c311e2378c6ae8da91a8206b47308d890f4e1b341978487198a0494693816d030e01cc0658047011609c46ba86ff1b6e039c05882b902b615c453047a780ca23c47308d891172322c3e241c3906a326406080b509a20194031806109461e640e18da71ab637ac73081ad0a0e17646c387a71b8a19742f88c87109624123d3c5d90566034c38a842d001e005463841c38f32128c41a80c1016a133423b8c9909a2018c0308057004a00641e7843d1a9235942838e61035a36446d781c30cba373415986cd065e121c0928d2d030e01cc0238a611af9070e03280630be2321c02b82c10bc224143ea87a7085a49440e19256838f15bc246806505c506462b7848d038e01940c887c90b3e36223e4c7c90b3e361a3e4c43d0b3e36423cec0730566033438941918ade1234032819105c724046e941918f9215bc246801300ca20d40c88de31a820b8c6fa465f892a1b32171c06511e20b8c69384950d9a121e6628d8e85c701940308d5d11e2068c05f8057004e01cc065804705c61b341978cc51a9605b40c382711aea36dc07382b903d608cc3a291530dc60fbc04542e3817e019401384870cbe187c32d8ce51b8e09c46fb8def056636dc25385d505c5121e06080bf016a019402b8027099e11dc312848704e237bc6db849f0572054413e827f1b8e09346cd4191838e12342b780130f9201940318191111e14f43ce88170bb2141c47188eb0be2182c32d88e68f3b15bc41a80130f3206443ce8495818202d424a8ec3099d1e762b7879d1a59223e246856f0322236469f843d111e12543ce8d1491b3071c012801902560dd42a2488f818202d4267861b111d06460098799038e12342b787c9032220d436647998aca03040308029004a1b0443492932322141c3cc88d8906b009400c86970d2a04ac5b4479d891a15bc6f580cb00e6004c0e3848d0ade1f240d188170a0e128c41a824d1b9a0acc3ce8e82906b011c06581910946068c06080bf016a018c02b8027173a21641298da10ec61b3426784770c4a09c46df82b904fe054240bc0611ab61f3621e8d648323128c0d1806103221f346b241918bb210f469f832f1a9632ac0c880770572349406582fc8f9b141c05f80270f9a205c6a48d2d049a33146e682711b3d205e14f8d8f1a911f3628386cb1a9236842e7832f198a205c41c820b11bd1f262b7848d00ca018c6d48da7087a36ba2b7cc810082112c54a8009038e004c03280610ade1f242c5859f0f9a033c0d18d131df23d4465886cd19fa352c1c588351b1e31cc7d181711ce5352e0128019024933f603080651ea2033c67e4d13819e162c004806500c2009400c8cf31e2e3db4366832f024a33f60b68c728f9b01947f547c98ade32042258a95001201943e48cf31cc23faa3e4c56f1902112c54a848d038e004c0328dab00ca3c5c004856500ca0184012801919fa3db40a087cd1d0a13cc36687c5065e159c09287c9030e157a639c1410e3f1c7c034456f9902112c54a8c730ade019478b4c73891a31ca2b7cc810082112c54a81c700260194030802500323db40d68c991926162c7f580cf028201a437c8739039605b42b74d0185020232649c59f19313206032848d152a42c40308f5f19aa00246408c99192605047308fde9927019487587d106de1f7a640c065091a2a5485881c71e1601847af80250032167c7ef814119021f443ef853d19251f46301860b0c121f543ed87d1191b186c62d4c81891a2a5403290ea952b071c640859f152a111421f848d118e05047f24c81952a111421f8009091a01847878c8102823d92640ccfd193239847f24c7380ca36aa54ac013091a10fc22288c71193141c3e248c780c2) (q (ReplayFast.packedGroup 6 0x4f4371847d0202018c02b85470cbe36041f784850b32130c68d8d8b192a072c24e8a0d035a360c3bd879c8cef1b8c74780290032103c67a867718f61adc2a246e39992221a33bc0630c7219dc2ec865f1b0119de467810d02121ffa31cc65f1b2117d6009813b0b2b011c03280630f8a31f428385090be218a436b458d8e8a08d22b8c5990e1512560cf80d31175123634a86910a7d0a6e03a807300ee02fc01280270536346468f8271071e058a14dc07500f202d400c829f179a12246bb41cb919602fc05a802517d21b34184838f0536058c674880b0fea201c283860b1c0d04460cf80e30222489c39b81cb02ea3a1a228c0cf00120fbc5458111822243da1f7ce8f07dd10660ba816f1c89071e20c81c7002604f423e87de8833011c0e38443088a1ad20e3c013038e011c09f85f4838f011c0e38419083a1f1220cc1c7002610646c6808d008e1e8c0cf8b9711ee038c02b84512432032c2468d2a88a3018c6d682b30582372c702865d1c061f6c1b7860b0fbd10660e38b9711ee0234023845108320ef464f4419808e02d400981c708a2078406084cd092a34ac039804302da11dc64c81b1172e018c6d688f701c602fc02b80270ae23804899854b0d9a060c1c78d7904e206943828dbb0e5646d40f592270dd6106409a45718026010c07180470a0e044443d871d22a6022c06683ac892b2e5c47b848d87de3a7a228c59d119238020e3cb9711ee02340238013020202d409d8d8d038e379c22881e303b6167427f8e010a0e23141f8810d07ea22d441c8c8511bd114608083bd193e13fc33b41c7808e004c080808d027636345cb88f7016a1ef44598df9038e16743668e010b1a141c0ed81830f4a35e20e3c8b31cc10236009808d038e114409e813f1bad11460e3804700c235642218f54838f004c080808d195a055c03081c717ea197a0e3c08d002604f45c28101195a055c32f408d838e011c480801300c2071c6ac80e300c62e140ab8047018202d41f78d23008615c423b84851baa0f4c24684d1092a3614046871d0b2a06946b884511ad1023603980631b4a02fc02b802722a61b8c2b781e71b66365c1388279051602340668dc28b2b071c00980611ab2055c5c283ef1a4615c423b8047090a12546c2848d01c604d428285071bae376423e91330a7e13742b184511941125602180e3033e298c281448d891a071c24a80468ae3071c02380c1016a133424684958b3e16746eb8dd90a021f12246c061038e35640238d8517da1f146eb85070b3237621f7c8b3016a00642498638838f011c221847d0b2904460d685070269011e0328047022236ac3bb804700ca3784088c1c7008e004c03284950f4235fc3d083ef1d1e071c00980470222019447880b5003212342b88639979a1b32088c7a701c604f40688101018202d4032806300ae1ec43de8639089a411487e82b30eae1bcc37a920d22a6044486d83b70e0e1eac8824639827a034406080b500ca018c02b90430c7243ec1598757076e1bcc37a91530e0e1eac87f47bd805200642429131171a102a3d8ce8d089a3a2a3d5c1ad17611e9e03280611b391e861f787779d1e071c03288f10cbd0fbe0e3804700ca23c41f7865f10391c3e17083ac8cef075c1b887b08cbf324c2cf8e608c730344032806300c23da482190d9056618e224ac65f07de125232fcc930ae3019455c449580ca040401480190ae2125440e840b081a13ec344824d0b9115c61e0806511e202d436681db071e01941e088f1017e02d418487630986326a24ac3c10b3e3932246c49310390fbe0328e8f19e6112c66a41c7808e004c03281c71fa612347e583ef092a0a6c0328c3b11e2197a24ac065016a006404d84951fd50fbe03280611e6e038c0318fc30202342401e8057005200647278073019219dc2b88703011611dc1268fbf2532079c37a86e3232a0fbc0898fdf09ce102a2b8c0651c9e03240808d090ae119de032816d1a1e00940b1448d802601940e38047004a12340b686770026011c0e38065091a05b40308f3701c6040468480631f861d5c379920d02221bec91082b301a202d400c809704f20eac17344958896124c7ef448d80ca018479b80e3020234240318fc30eae1bd48ca915301a200f408984e7091a3f7c2258fea891b01940148019081611dc249808b1c9d0d860cf832f819e31ca14fc0250312058a0e3c0bf00ca01840e3819f03423d447ac829f075e0e8a14fc1c7033e01840328bfd008e004c0a388f102020a7c366848d092a066c3d5429f80c201940a380cf007a030405a84cd08ee3db42258f5f00d2124c37a8e3122a6140a0e3c0470026051c067803d018202d419784cd193211dc0e3829f06c233c22b8c03d16090d86080806500c21a4c7478bfd19aa2ee40cd80e302ea0d841fa87fa853f030405a8c99099a01942498cf10d2a1a4466a84490a7e33b2131c8f30a05071e0e380c1016a0cbc2668477008e004c0a380cf007a0194030805700d21bcc37a920d22a6140c1318e30838f030405a832f09a213340238013028e033c01e8065017e018c0308057004e124c24481c700d21bcc37a920d23fe4654387829f04e236ac40e824d0a1e15c47af903b212a439483680e30f420acc5d889e519b6044a2b8c03d00ca018c0308057089641147b690fd20ee038c2b8470f819e) (ReplayFast.packedGroup 6 0x195a672c5a90b95337e20084ca99b715b48bd4b5785020ca259fc3db08e52bd6350862f167d23ae26d88ea95d32bd4302860b15d12bd65ab860915e9332634f86b0998b012c04b4cad8c42171a655c56b0db532861ed86a6993f151c27c4c9b85ee093a64cc20b18dd325635585b10d1d035e02580d7012d324e2b9856b1651322e2d685c6991307041d64c6f864e31bc2df4c8789ba13e45c683db00a61032642c5ad042e1722640ce890d6531f630d8a5098f716b410c85c898e70fb44504c718d56090c1b14c6f87da040427e4a9b82022a6a61dc4dd00aa014427e4c1f8c361ffa608c4db162d2ff626c8bf589ae2c9a5b5c61b16d51a7634e86b297db0fc4292859497bb082c5554665821a19925e9c7c10c252f3633886750bd92dbe254847096d71ffc4714b3f8ada1b5a3edc5a70c6a1f6a2abc5cf0b9210142ab4b13860a0f0a578c51b14712b2e355835e957f14542958ad0957316a454ac6ab142d2a2e10587a694fb11f452c447f810e114c23f487b8c5221ea531c3f70e7a120413f855892c70f9c4b14a61840a20a24f2d18b06520c942dc89e494a31ffc3534a1b8b4e18d4309492192422c4a50bc2430be52836087877c93cb19b4276496581b20262494cebf1daa05c4714477d8efa13b2490c51f1595241e26b84ea920b135c1fb84e8920315b42c843e187c212c423748f384420a92478c4a909a123ae2b9855091cf1a8c2b986da91c712a493b48df837a165a46cc56b22e9233e302860715ed232e2018a7c91930dac1ac48c781de0492457c013115d2316018803304ee030c93b48b982020c4a45ac10109d522ce34d852f0d6522760d883aa912719b4191488f85f60ab2440c62d0ca521ee12185f0909700cc010812a907303740cb47ff87d21ffa41ac5150a562b5a40ecaf70a262cd240bc0f502d1202e06e84d0900f159c2c847ff87b6171a3fdc1c102f91fd617c87a28517095c14582548fcb18b431a8af08fbf07042c847db8842178a3eac39715251f461cb926e891b123457a47cd817e00da3e4c51512411f1611585cc8f8319ac19247bd8c5e464a3d8c10f06491eae24285ce8f4f043c19447a58442173a3d1c22105591e8600988928f3b1494293851115b51e661c983c68efb19b419247778a4e14a44ac44638942118a0acc2b502b1063e0d3818e8ee703b45b54111819e044215fc05d057d175e0d685d68c6f034431b448781ca121a3abc0451a0115be02e856e851b0a3440e4755835231ba3a0c5fb157d1c7e1648b3e8e17034c50d42bd893a285a0f8c0dd03e108ee15e823a8e0f03d493d47038bf21d5237fc37116dd1bd603288f10d8203043cc858911f108a61c582288de3013411746e38bc2115a35bc07500ee27aa357c5a70c311a9e254846e8cef0434608465f8d461b5a1b6c6a706d919163538cde867f4af4000800f067d190e34585f28c73034422b463181b202722fac27b0e4915d625a82d10c8d115e22b86f08ab30fdc450441988322f747c445038ae607ca269c6070c02182c5aa448d8c5e18b457744518d5616a42f643ef8bf2181c3028af2853f2bb44b28ae6853703f42ac426389ba157a108c68f1342071e2d88036831707f42694111834a05045e986f6811b0e3c74e40578c86030c32240478a2e14742918b1a804f1784483401380c2011c0888013004e110c2228f78804f01846b084411ac9004e009808d0222011c013843f042201844348c9e804f0444009808d193201845b688690d99004e088804700c2004c21f87cc8027023464d8061022221a40238013018202fc05a806300ae009c0c58d531a9e071c6ad84cd07de11dc2428d171abe010c24e83d30a061bfc3be84610a9624746a68a61057209dc6aa418b888a1b2403088690cbe231c79e806110d20fbc06080b5099a11dc222803d019e051c1318e34811b0444023801303160232108c0611d1e2fea0c5c4450b32167c030818b0422068c7bd421180c23cf20c5c4450b3e018479e8445087e01840c58f6500c221a41f78e348317051c067803d0b1605d438f408d8b32167c030811110d2011c0098b6d1a9e358c3b982110d9a062c14d808d1a2d062e251806110d202d400c83ef179a0a7c6ad8477091235341e78d5f01ca05bc2a680b188c2479c0ad408d80c204444348b6d008e0844366859f0b32358c3b98d4f0b16004c0128043019605d46b2843d1ab6023413c838f071615d40c587e502c61bfc2788d4d01622e6c38282958a9a357a046c11100c2018c6a980470bb2128c5b68869011a02fc05a82951aa2079c67c83d71aae0b045f483090cba359a14ac11100c2018c6a980470bb2128c046824d1aae0acc17e42119166205a0e5c7030e8208420e3c0bf00c2009c03b80731aaa345c14a8270822317d400481c70222197c2cf848c8223071c67d80130bea04f40238445087e00f40e581c701c6162c2cc8fe5019e114408845f58396071c009808d008e17d409d86770c72151434a86e30b3e18c233bc5470c731b8c348865f0c6318e421e8d868beb071c67d81cb038e011c3e285990a0e37a421e8e068b2b136427441cb9d1e071c04680470026040406080b500c617d42ca813d0dc618e433b847d039618c46c085d912521abc20084cd0b32238c2838c948c633a3c32f41cb916600a400c81cb0c6210320e5c5d11d1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c03e8bf493270c144c94a918a7e0c141838ba90d8a0bdc30d8693049a1724345867d0836006c00c8bf493270b6c544899317f22a425d4c61b0d261b343418ba91d1d3a062d082c303252fd626080c489d32a247758bf509d114fe30d8bad1ea20c1c5ec8f610a7d2eb630d88290b52090c7c78227175914fe30d8e81044e170c123824d08162ea41ec853f0f3a433c85f90631cee375c8639033093a11142ec80c90572115a740c307060a456430d8b510d261724341868b0cfa106c02984cd1f223a027aec3891d86074c06c8f5c9f233a7c2ae84a909993e3e35585f29f1b1a2c33e8e9c9f13066c0cb80ef12253a063978e809f0b014c0954f83897e4bd27b4c277177702dc5dd4ee188e201c2659c201166908b61168ee0822f0e340cd8197022e3da2441c31711050a0e1308282994b32946c28cb31a753dee4ee91a713d13dd68d681129ee748442a74f7196de01c27b7caa9154a0fc45534f6d87fe137c27e4f6b84f625227b4c07d006d3d9e30d85c8988741546218ffe9ecb418c844827d1ced39b685490b70daa42ea535c08114d539965b58c1f1b3631f630d8b5118fa157272cce5920b239b413f900a9cb3396413d82811cc9396672c827d20090dfe1cb837e9ec718ec2b047ab8c361eaa4b5c16112d53d8616282729ebb29e43664f5b8b0e15827accc1f08dd3d4e16282709ea33b0c76386609327264c53d4f4f9d8e3b0a7a5c1f704e93d264af89a312b2253472bc26113d52c9e5938e571669302679d87b894f330240cb4a6b87b600da534ca6914d614ac53c4a698a4e29a279dcf3b1d9e35140a08ea49e7736346b081471e75363609d813d1b193d1652c89dc9e874a4c0384f3987ce11b279bd27b06bd3cbe6498b270ada2cea795c6890ac52a465538ab1154a2a445544e5f8d46397a792cedf072e264e5fa899309d13c862618bc69dc30e347704f1f85ae193278dc39707553c3e7009083214a18dc8284f0d9fea438c1d390a49e0f42b486686d521a13bc627281611dda30466cd856297eb30445fa4eed8aba157c237816103f53b0e76186609dd729ec8d38a3e9dc3086c18d8ee09dc71aac75f868e9dc3045c19b496f951e15b454144638c1e118a28dc51b12dd29a62988a689dbf2aa41cb8a7a9dbb0d7c07c868e94b3288c1308a589dab045c01b431b86320c6c01b4ebf863a3afa726c063017e39325a2c04f16893b1e05b80b90c993b0e25784cc9d7f0c7c01b4e9f895a1332517c6cd0cc2460c03846a18dae1b743508a99072e2af2488c05d1221011e51780469d3b0e8c1ad4e9582c2158a747cc4d00e13a2654e863515313a1e88c8037023213ea4c9ca7b14ea0fc45374987872e0df24c2c985132615cc4c3433f80be0cfa742c053081604ac18b89a09ceb39d454640f181e203cc3474e83863e0d6a740d18f032539d667d8a829ce7078c0c94e61872e1ef2726c06107460d624b5c4e50abd145e28a851f0a4625aa289ce610a2614b428b8ada924300ac7264835906a2482730cb1713061484566481d903a2c82289c9790a262642720c6a31c81397e3508b329cbb17f45b04e5788b62bf2729c3711509393e6f483349c6b0fdc71a4e4d803604ac6a54e45943e082c52d4de38c5a378a720c5731b4138fe05c85889c6b0fd45624e3386e20f12608c4d9182138c62fc862b1bc5382626284bd018938162d386149bf3040427d41c78b5e071a6fbcc95006d37d64a28a7313f937c61fd84fc98a337346284deb8416371e1948323020219ac6e384fc9bd3085411180369bcf0b5c16985f09bc7308432a827b1b75378631486149b5b136c6d64dd18aca1b6a6e6c14f03291d4602887508a23144448247698ed218526e2c45b14c51aa62b38dc486d31aa41b4916c9b9704341944d8185c236026e3c3ed0b7d371628e85909b871a8c6d044758ad611d24c2c56b0ada2612449c8930aa536ee2d2861499a715946698dba854f01941534dbf84160c8a6ddc195032e012c0954d599ab2158a674c62919d136be11285ca9b5b15cc2a94dab95e2013c0cc4da985c219526d3c3ed09d1369608683249b4318b436b4d9f85c218b432b4d9d983e366e259846e8ccb14bc3324d978c3620a26c7c10115e1360e30d85ce9b0307141d64af1832a066406a809a90c31a4c2d48860957f089c2e74a2f945e360251dc527157d28be294852d15c91dde5908bcf163d14963bb8a35149a149451f4777945e1ddc5784a2f945e14ac51d4d81932e25e429289829aff02cc05e84d09593004c3dc479d95921e7428d80479306011c58b4ac995922afc6bf4ac9961e2c6c28f8ac89aff2b942898b289ad349ec1ac4d6794b228dc22d8a4a9abb169c31586149ab312cc2c34d578be617b41208648948f291c88e89569463182c5184d55929a1474502451b8a6a146c298896c9aa702cc0f18c0a92df25bc291853715a125be4b7851f130d354605c8bd89a9701f403d81989a7f06540cc80d503c5238e47184989a570fac01b4c358d2630d2691c40107b611ba68dc5190b2134662b685190b1d197e2b6865e9a2714d45444d0f8d56090c2d485ee9a13116c50d4d0188b611ea67ec69f0a3e1aca67dc5730cbd33e62f985ef097210c267ac5730dad316e310840118b5198e31686130cc61b62644c2e1191133c62888ab499df14444804ce985c2) (ReplayFast.packedGroup 6 0x3f603e80810ac502c630d8019008e32342e385ab086a321413a867d0d16173c0f8840508ee193c2da88e300f6024c01b80b116d612fc2a4879d02b2160c070816d01fa42d46eb90bf219a431c7d38041079e15340d4815b07f21dbc39840fd8b061e742a4824d049203f41a281e30f9a14920acc28d1d6503f612485830f3a15241a38f1f06a902c600c861b0b8e16ac47186830d2606243664047803207c4202861b190a0ff448e80470d1216a42e180b102c21eac2b140b184ea19f43458689123a10d407e84850b061e74070854908ee05b40ac90bf219a431c7d384a307a615340d480b082b305640768493098e39ca0acc0ff02b20d0c16c435586aa1e743e64355a106414415c846282b304042c1879d0a9205b41b186330496124c72c81591e5e11d46fa8a0681fb19f4345802b01ea03f41b182d987460bdc12940fd847e3e0a023c0470032186c642840503e20ff448e84e502c212142b140478c361724102804700320ff4298861b190a09d407e8019080a07c41fe891d0a921a4c2c1843505b203e407680f7090a34fc362868f06960d541ab8fa7219e418c86690bf215a431c81983790a9a176454342d980320ff421a861b190a03f42e4840503e2247401586931d7e0b6433f8685068e14ac12682471db914ae1d182d70cc10d1e936835c85b3160c01585490d260b6447b868f06a60d1c81990cf1eaa433485f8dd70bb2141c2228ad485b3186c2e4869316d601c434786990a92186c64282750b0614ac5b587950492193c16c8ec703c614943598f2e8f2b3e9c8318f55219a42fc85690c70a9a4b82292cf0d1e1d0b662c1854905b103f630d85c9040a03f4023c525008e469c53440fd8c36321400c840503e20ff448e80ef01fa03ec07a802b0a9214c42c1861b190a09d40a785c90d261e5416c83a305a60bdc52b8257068e1a3a16cc61b0a560b623cac6291d8e078c79d89850f290b6616c8f828a570934295491d806e3e1403e807b016639ca16ccf0704920b62231d08321fe444c8889051221217641e984628f9b2a2479744058c36101455f41f18c361a4c1c48b7122c21b342e38493090a100453c8071124207c200cc61b0d2600641c782210c7f2f442e4453f8b5214c6355824319f10c1e2d583ff0b8d06361c481d7150905667499083214a3eec87180cd02b103062e785c90b56102a00cc61b190a1a4c00c80c109d20c1c64688290b520ffc10285310cc218a431f864109923c847ac853f123a264c0c685a10aca1f34681884f142f469c43949938c3632142748c8d07fe198431f864109923c8429f85a909f6277c33f8a1692fb03245ff491d8d9a29e45d181568a7f13c427b85990b3e3bb40c9807d123a0312298c61b060e006464683ff0b5213a40608c850a6214fc3e6ce8700c601947c7453f81663b0a298c019060e32341ff84e90c36321427885310c763bb2298c3070a6218fc7ac8641191a006427b84f10d26186c0608f5d07fe13a464287cd0d8a3b0c6ff8bc703da02cc01b853f03251f3657883a300e2463c29fc0fb10c114c630d80c10cc10c1e00c84e90182186c64285310cc2130418385c70d1216ac27e864d023202ec3e643078a62030430d84c10cc200642748c8507fe0c1c32680bb017e3a1a183c0c10c3614c400c83ff0d260c1c4c986c509d23c8426086610c52321428784f109ee16642cf8193029e19347ac8eed05aa14fc12980fb040a170c34786990d6625f47bd8e75170e469c52c49938c3613043498a2f0d9a307c94945318c3603047a844e98c36101c55f430787122dc47ae81d709823c7c1e34187830e14c429a87ba830f1f3c29b889e81833d8406081838b5a085c11e831d04050306183861b060a0bdc2748bd90032030420383ff0d26060c08c84f709ea07ec7ac8993031a061c2d08a398ac616224f1c205234d264e3668a79113347a403841838c360c1417b84e901820c1c5ec8019080e0ffc0c18899005600945fa497d95822af42d38ab1155a289c53284db061a19ba44cc1fb1eb214fa0c1c4fb0cfe1a2434681830b9114fe2cf85990326278c8c744e98b9e171c123824d1f1903067b083070032133420383ff017a030475f84e901820ffc20380bd0a8e3a1a295c359048e172428bc68b0cfa0d72274c5ad042e08f410141158a4614dc44c40198c361a4c5a8801919162afc64685cf0b8e0814341868b0cfa16ac29f9129178e264c33084c10c9a3c7c05d80bf047e0d8c08a80ed1de203d40c981b109d2144e28985170a5625f429b8ac689d313a45448f6f1e4a0eaa4c9c61b003232347a8853f8c3600642e3867d0d16173c18282f70307091c1268e9c803345647c2853f0c3600642608661175a193411f8253040a060c28985170a5628e48d38a768a5714bc295896c8307006429f861b098219845d6864d047e3c7c3498e6500e21b34129820507da2d444c981830ac613a24c9c0190a7e186c3308629168a45640c9814f231e31f42b2859924f63cec3cacd031e91106e34d8e5e80530e240eb819a8033006429f9159060a0c1c4c98bd90a1e2ea43628f850835006600c80290815106e17b83050c361a4c74083a315221724345867d0836006c260879495234564123824d1ad1264e29f8305060e2f645d482f722b2186c5a88f85152239344c98e8f0306158c6ce855e9d1f)) (q (ReplayFast.packedGroup 6 0x35d2463cf2d1a9a1134798478b93b635e40a08f2c87770ec4392408f8a720eec047816d025e13dc0b889750e7e3e8a047c1b1077605d40b880cb01060e942c589b7011e34c45ef803b03421e62047c16d0362023c0b2c5a102ca13ea047c16d0b321e2c0b1801d00661034242808e8f1705b42cc84010e73328404743bb82da05c439d853903621a5439c85a109ee25d4463878b077612a4047478b83621ce42d0858b019614e427b8975118e1c1c0b68175074a27840d0878b1a823a8401d89f782821e623c5c0cb00e627dc6978d471a72128c15a878a93ef017c0d080cb00e611147918ea91de6128c0a082b523bd278669e8f05088a3c223c5c05f03421e4c22f87330f16073c0a08d470a0e15f437289698a964972463c17102ea1ee669887ab9d6a111475e47998d72073a39cc53902ea05c40b685990e7213ec4ba81651d6a34c42218eb88e7305b4097816d02e214e42cc86950e7612b41dd81b1078e0e1439c87ab0e7e0ffc029915512d21e643dc803b118d1e660a1814d0f3125a62118fb4918f0ffc0b880cb074a162c3dc8b050e6e073c75781a11e4d1ee64ef8d748f57014c3c4c40d0066049239cc05303621a5429c816d02e21cec25683bb078e0e141d283fb0e72049239fc73f088611046be473f9af211147de47398b32162c07080ed13be1cfc39c8141028635e239cc0cb00e61cfc02d819f039e1cdc39c892f244e04d43c48505083a3eb47ce82b508bd1e265e08d748e7f353479684431e510eee1dd87248e7747742ef47258d9a12443dc453983621c9436585391c6625a429c811b0e4a124436586c3036213dc2d084ad02e2162c34a873f0f720f2c37c83a506e60d1439d89788e7f0e4c0d885a10aca45d237cc16d02c514ee1b986be8a731c9436581b112d213dc2d084f500a605c406583a50b16139c29c87ab13ee0f1c1e58345118e353479689e10df21cfc29d8491095a15942c48789190e158a463c96900a605b446349f792d213dc39284910d961b0c0d885a1095a1a543dcc76301be133a3d5c16d118e1ee23ccd1551a9914e64b484f700a605b41d2858b09ce231c29c47898d96186c267917501be1e6229cc19f0262014c0b880cb0f721eac0e78737125e1e244f085390a0a25d46ba472592d213dc029817102da0e942c5812f0bbe2c9439287b982e205b409280ed0e77276c3d54725819605c44b4816d0d2a04bc2ef8b25229a1b3402983a50b161c944f086f90e72073c0d0819f0e761ee47cf493f82da27da3dcc7bb127e1ee41d08e088e770ebc8aa8f268e4b032c0b881b112d205b434a812f0bbe453436683a50b1628a41c981a1039e1cec910872514ce0f246b7827d050235b46b5818b155e2322533c5df0d2a299a392c5df0e4a299e5f48d708e4b1c946b74a299ae60ebc6b849e1807601aa4edc14d028635323d5c0cb1af23cb401d819f02821eac0e7496982ea1a544338af109f6143c29e8969229a2c944ed8401151227cc51a8deb15d9276e0ba89db14ce0c4c51449db810e278418989da92d32bc427d850f15122a8249fc969010e24fa578c1b1019605d40b8816d01060e942c584f109c216840b28d311d7200ec0a6806b0df21ce4757927b18292a865508ac78a7a459a55fc50512d92a86248817502e205b40d88abf158a021c4f98af719422a842d084fb171a0594570845b1d6d2a8656d84f10b32188c5768af715f22a842b9862d15c246ec229855c95432a8457b4abf8c3e18744f9808715892a866e18af89523058c543c01d150d26de4db87071d6126de0d88ca48adf0ae42b740e381c626da543c033081926de0cf813b02ea010c7ba81ce87af067c5e58132802b0ac4176400f801e00541eb49618ada25840e281c1127125864b081bd136d2a061ed8d9a8b1b186c5b8456f8ade16324fcc57f095215724fbc17502e23bf40978fa693eb11f44a0c9fb151227d423e894113f527be02a822e8aab14f42aa49418a4625024a1c94306d227ea4a1c9ef128627e24f7c367062e29dc4fb860913dd29de11285a913fb0cd44a2c6cb0b91250e30189ee87d31a242af856307d2366a293c9fd128a149c4a14a6b93fe283c294894c93fb14d429789fc91071a5c4414a69a23213e252bc25b1291269e1c289a694770e1411289a6945f0c146cb8661095e193416a8252940f0d948b749a786ca2e0a4c9c38705fe0f1a490c05514d518e615986388dd70f4402486ea923b0164967488f81ca06740ad47f5835a2a023e6c22f04a51d1e06487468393033c0e487ab934e01aa3d0c13d027636423cac61f05fe19823b7c3870fe91d5e04a81f88e630e1472946338c422a822f3c0cd0ead14ae3118c7a8a4b0f8c2f3448f80f2308a1cfc1a1073d11d65ab83ac88c7014c8ac8126881716bc2184405844220a21fcc6950a8a32e21aac38b091d0d1e029840a85b3037491f428d861a07c608383248313136408484ea817f16a461840478d26186c023838d044a18fa023c61b0032011c1c780950442223a023c0190986011a05ac3970db1011e00c84050c3632140f8804708020c1c2e785c70d121a2c33e84fd023202c401b8061017e0e8c1a340b180f6020424c4047803207c42028549008e009403080b50256078c3d088af002628ec60440478032101430d8c85008e171c34485ab016203f401b863b12d5) (q (ReplayFast.packedGroup 6 0x1f46a68d171ac6357c2a684a303520f4c4b484610f021e0c92891b5085a10ac3828501087a34bc6b08d5b09ee103a4b4c0811abe01ec68b802f003611dc23c840d1ab524fe05e8586927701fc6d94937817a02ec05986ab126d1d2e1c3874a926f090c2f9868b06c731ac1b14645904a24c4130886c86df347c6c982811b6105961b786451ba6059449b80fd127302f42c449378cfe1a242f9834300fa35d403f8db7126e377a0b2c07d1aea02040b2493786f221ca1b7c36f125711f4486c91f0bfa22c20b2c56102ca23fa1b7c92d06de374a2abc6210aad231e33e868113f91f1612182fb04a51ee630f8b9e838710040e186328f5700cc271879782c6158a3c6c3fb08d607e23c5c623080e1f123a7c5ad043218ca39cc6070ca50416188810506491cd634886950a8908de2a68a4a83cf079c11b47258cd60c8a38cc1d70b411c362248ce28dcf0364249870c8dc71a4c34a8b408d732564105899a8bcf270c08689ae85ef0bdc2bec23f04ad139e3558362890f0dc458944678d2a44b222cc35f1dba49ea20ec12f0ac5007e00f8baa813f012c04f44058b5218842e383fd0a610eee110862312550e7611083618c4617221a5c40109f10cbe187832483df0e9c15a81ee85b31b2c0cb42958d2a09c636086cc83a3014c27c41138c461012088c1d10222044a12fc6210b9d03ce07780f30abd09761b38b8283cb01fc16882d883a305d408941cd894a1b8a0e5c0c900d907261688276834712ac21b4171848609420aec0dd0b41056e7118eb902e23b3a089ce4b02de38f2088c1731f0103a648f882b0416213a022c0450502072c2f340e785ae1922065ccb7029a05047aa40438196023c0d8804309ee168425684f5025e28e2044c03b0111038e2568e3f099d032e0d8804309ee168408c808301161a54256838923221c948fd408f890a3282045c389032d010e0d880e70222052402185a10a723cea021c59909e2039c065808f010600a402184e70b160e9407180e90226358c0d181cd0e6a47e48a9808b08ee056c39c8d4c82b7358c0a7888f17360a52089c97509e2039c065808f0086162c1d280e900e61a543838b9b022606740e687350e6647e48a9888f0e9e022c044815d02ca017c3c9815b1baa15346ec41659be615346f7415d88aa37ec2518dee82b709e43cb82af04be056c6de854d1b71056e138834b03fd044e065870701ce04440748043010600a40478073074a162c6bd8d751ae235dc0d1805f07a6073439b87350e66454c5d88089055e09e408986e703ca09741388d6c82271c1c081834506ca35cc1ce89aa8223032c04780830052039c02184e70b160e9407180e90362074439b87350e32454c08984870116038423b811109e2166493d8d4d02d232842ae41118b42059429c8d4c81d3162c1d280cb01ce010c04781470d720742073c0830052023c07380e9007604440ad819d03461e2c3838eba82b7032c04780830052039c074803b074a162c0e68b910e6d04461d281110362166429c81651d4a3a640a6819d039104460cf8141039103a60d880e90b3214e46a28d2f028624da074c5a11a8e13c44ba89bb1a82141c69787071a62098c5cd87ab1379039e0d880830052023c2c580e70e0e0594287853d0b3203a40888d2f1a8e141c54489c6822303a42228707022224e409ac1411d510446222870712ea15f475440e98e0e25d46a08ea100760d82073c9750362032c0418029011e01cc1d2858b026a06740e687370e6a1ccc8a980e91a8200ec045808901ce16841318f150a1e14f489883bb1e21039e13c847700b206742cc84ad0a7213ec5c68f131d423ce40a680e71e2224ec22c84550dce1e4c0f2825d055e09c477440e9874a032c047858b026a06740e6873522a64be48fc8083005210741c9811101d2166429c88c681d3098c6a391310946350c1e9854d08ce056c0ae800301d208040444111874a032c047858b036204d40ce81cd0e6a47e4041802908860cbc2d082630a7a44c408887b90f1a49ec070815a8f733a9c1dd8ea2865f023c2c5803b0886166429c832f1d4910761d280cb011e162c09a819d039a1cd48fc841d0f71231e6a28d2f0286141449c47b994da039c0ad854b22621e342cc88db1449107602f83a50196023c2c58135033a073439a91f90e6625d4041802900e614e4131913113c21e344e2815d083a0e743c9478d8f1a11146a387ab8a9a350a3c6cf230a9a3c7229cc59909f6138493d43bb8a9a2a244e5413592ea1ee2047c1b102da05c40ba8539077625d4047813502ca3ae42218eb4826b023c29c83bb12ea05c40ba858b0b321eac0ba8707026a1e2e0d1819f1d4d04d60ba81348afb3c8c2838f16826b1c1c4ba83a5026a243475041358076032c4fb408f877625d40d880cb011e05b40b8873b02ea0e942c586951a8234c43838d2f033e059429e85991a8e128c283878b136e073c39b8733244e1e3409a89690af91e2e4ba8d410b32351c251850f00be01cc1d283af076a1b3469c84910f1646a40438a8915f91e2e15782b1056634dc69a81fd04ed1cfe13e82b105cd0eee29c816d02e2023c0d884f70b4204bc1dd83af084635c40b8893f08863e8a1ddc1b109ee16840b6812f0d2a14e406581710e76023c25683bb074a162c1e583450f16231c0cf81cf0e6e24bc4ba8bc10e7e) (ReplayFast.packedGroup 6 0x9ec1408207072a123c7314039803200e4192830d121d16160b288fd0c0a23ba01cc1650032078c14281b1007216143828877118217fc45e85a9073a1c3c4fa470582ca116c44489310bfe248c1d685a905c20e74411458582ca21f447e85ff11ea16a41ce870f103100e62c281e302ca0064040807f00fa1c1449880390bfe090c491470582ca00643828c810f6f148c474470582ca006405981b10176020403f85ff0e0a0eb444285a9073a0c24409905704c22142382c65117a5161600c81e3050a06c43db87dd0f961efc3ec845b064a0eb433586510c25078e0f181d70b0a1c1400c81650ede182c3c8c7bb020e1fb23b7c7dd020e2022382c01b00561f340f181d7024a0a14040807f00fa0dac7588ee71df61c141dc8ef506f2216c42a845b10d51c1603d8e1901023bec03f8ee71dde1c1413e88231032116c4fa4585803600ac3e681e303ae049400c8285010201f42c287dd11fa2024083836b1d623bec2a691331dfd16160f181d7050a06c40b286050fa61ff4477810722ee217a0f1c1b102ca078c3b786050fa61614481476f803205943ee8d131215078e05981e30f2201ec311876e8f230a140b280b303ba078c3e681b10f2220bc3e7911d11b920be417913f0f9520be1c4801b00fa14d46c78c808f2320f43d985858a6a165a00cc7cd050a06c40b280190b0a20f43d9883b0a6a2e622c2c58505b602cc00c81e3185607741c4828502ca01ec03f836b07860e4c3c8885d1036469c102827b18851e4646c8d130f951616059801903c630ac14280bd010201ec03f807d060a0dac2c29055210e3e648458e690a9a206442d827f234d00663e68285036202cc2618019124e076c3c882db06aa24e441783ad135621da417c3ad105d26ae040807f075a21f443f881310a222241058c0e927301ec03f8b6686ab006c01683548f2302cc49381db00321f3400d802d0f2208bc1c789aa8f2300640b2825304861e44470c8e10fa524d629b8a88924f0c1400d87cd003200b4615822f06d6096200cc019060a186c05e80bb005e198429f864c803302cc0ed84c30f9a059435680188b2b14bc2ca487982ca21fc302888a8f9b0a1405987cd03b60e346a581210202059449387b710fa29cc43c4927850a1f3405981db071a352c0808121124e06c478d492782ca215c3da8a7310b5243e0b2885f0c0a21b2486c5fb0c0a249a3e6c385134e0d944868a3b0f99243601583b9048e35a23e6c3c30726095c1218791122e2f3c48a479182ca18242fd88a88dfb0e1450342859882167414245f9980a008c03d802f0056006c0168375824e045c0954363804601ec017801b005a045a1aac2fb045d0a1605e808100fa3d6a141c2611b7509ae13f827d1db105960b280bd005e10c20f0c62522590596135836902ca09ac1b38283125a223451d8385123e17e449a8b1307262f3c499416584d60a0c1b4892d121a05941358283074a0da41b1890f10e60d9c18b8355105602cc03f85b5044a24cc12c80a504c20b6c49c880d03c20a1432781c1039611147e3436384d60a0c1b4887306ce0c5c1aa882b06c608944998259014a098416d8939101a0a14261808711850d8e141890d12590a0e135828306ea30fa141c26b10e60d9c18b824306aa095c12a882b05b60814141893284d702f405d847d04d622341b186fd04861f342f883050c911bf623e8363105609ac446887306d6006c016892d0dfa0c1412c822f0b1a24cc31485a707751bf623e892d06c620ac4398935126618362d3862b0777098430a436388fa09ac446836b00f60be461583bb04ae24d448f82430bf224b2135c47d109e01ec03f836304d60bec4db887284d711f4427826b0d56090c63b80e9142d09ae23e882b06c601fc49686fd13761834499887304c2197413546fd88fa006c016891f01d208bc499847d105601fc43982612002174c6dd460d88fa20ac2da893313760b6c125896906c6193c0b2807f050a072c222905e839700ec30681cb0f221bf24ddc47d125a24cc2d383630c3621cc1308de10cc10d8e1d2847d017a02ec059807f126a0d8c415830905c21f3449689330c8e18ac4b4905c8f9b006c01686ab048631dc3e6436388fa24d44de891f0bf224b412186ab0c8602f405d80b313760e4c1b149bb88fa26ec43949bd8c46088441489389377213c03d807f0752469c16d8205054526de4f182a2935701ec03f8c0292773f3c0a08f4c9257309c75648fb9c8e3df40b98ec08f07127461e416588fa05923c0c85b04c223ea135c9ab0baa174c814416582ca09ac382892b00fe24cc496882b0f0221cc13087828f0305941358705105624cc43982610f02092449d49aba0f21764816426b925611f4499892d12720bec415887304c201fc6db85d304d637024b4c26110e524e623e892d126a18044584937871e302a495cab902c91e0e6db85d91b451e0603d807f06df0dbc3c08d1d04f634823c0c27d04fe3652382c07b00fe30b2321c6810c85142617d82a28a0302ec1d1446198d60d7a0b2c165125611f4496416588c224dc1c9816508fa23b428485070db511862e88165010201ec017801b08c2140468b8d5f1272152c6028705081e356a382c3d3093a10f423c8ceb0855140649b80bd010201f42c483511e563e3a230c461005649ea230c5d102ca020403d802f0036)))) (q (q (ReplayFast.packedGroup 6 0xe408580b30046040c05f883b1092211c2fc85ff032621143f385a918020e74130880e817f008c085801902ca02fc2fc88fd0c16226a05fc0b30452040c011810b0032059403d807d03261bf416c85ff022e089405f86cb0c420cec34680fd0ff2206443e88b7010e1a72011c0230207042c0b2886d0c16214a011c023021600e408140238032008c059810b02ca08a416c85ff022e02fc365817b844a097208bc07b00fa064c4018923183a2082011c10b00720064011807b005e006c016817b03c6212408b880883c705ec01c801902ca008c03d802f0056006c016860b06ea20c409087ec82f70404059810b02ca00ac00d816d02a604940938229030e081c2ff917702f6078c3df80870f5d078e0c3854b0a1206f41428a3b03c50a1611488211036204c2d480431b5d081e412864505ba23020c3c621040d02ce0858165017a02ec05981870832243c1428585072a18143ee83631012054c24781010a12222c1b883170d56090c2304509837605da247c10b050a161420c890f02ca0e5430283631012054c00c836717ed0d8e20c801906c50e564708164850b042c20c890f0032059403d807d180a17e40c982850dfa21e424786050ffa0e543e9448f80f601f42fc81930fba0e544044419821600e40b288490c0a20fa16cc07b00fa064c404864518010a160b288d50c0a23320c3c165030e24642ff8914830f24340b2410b8216006c00c807b005a008c0178117003201ec03e810b032617e416c80390056006c41d89370256203c416884704c2061c41f82071066116c89086af0c52343c422410b82160a1401c87b302ca30144598836872b06ec1d285f90a6a3002142c019021617e41428419072a1424247859506ce45ba2cac38b0f5e09843ec448f803201ec03e81bb091e0d9c088448f803217e424745358bf202ec03d807d02123aac1bc83a317bd142600c85f9180a215c3da81090376123e1b38ec4872b0e5408544198032042c2fc8c01072b30143f981650f921fda142c6fd0fd6300442885090832098444441e3911221f443b82df10a1042e00c810b050a078c1ca850908321cc4444887d10ee21fc606885088331cc440943958032042c14281e3010201f42848535072a250c41188190f5e10644084395872a1654247439580fe01f445b88550f7e0e540a981bb1efd165603d807d010e1a742ca87d910d606ec0a98e368d3b01ec03f87cb0f0206ec7244595810e020403d8c0d08b61ed40dd8e508a6b1fe43f487fd0fde201460687e28a1301ec03f861f17c1123e040807d11de217c3e989170833054c0dd845b1f0d0b7e13082dc83c7042c01c80190056006c0f14285821600e400c802b00360a140f1c12503c50a1630d810b003208a414282df0fde201422d807f010208a43f188050fd209843f68db9089611ea16fc019010201f416f894310461ebc408845b02a630947c381bb164a204a16fc019010201ec16f8395010e10643da886b08b639445de81bb164a214220cc01900f601f40a98261046238dc3ec81bb164a22221cac85504c222fa16fc07f00fa0b7442a87bf02a6304c7bf81bb164a21da16ec08100f601fc03e80871cc638ec22d815310d50a1603d807f0f961fe445b8819010e1e047248baf03762c9443e41e390761f9c419884708b60a12085c03900320594356807b0056006c03e84c30c3a042c3d987e7024a20f429a815b03c620fc103854883c700e40c3c1650c1220c2085c1650986078c0c3810b0f76237c3f6410b82ca130c0f1818700321ab4301860902161ff446f87d282171874261807b0056006c03e8207024e15240ad810b1005056e20c815a83c7059444f86030c122424481810b844a365a01cc10b064200640b2802b0036078c602803902da049414282dd05be187410387d30c121eea16ec039020e059408581e3003600ac190816d024a00641428c81180a059416e811505bf1f2c3df845b0fb10a16040807b00fa1ca41428f8702ea390a16ec4c30a3500e600c816500f601f401c82dd0326040416f83130f690b7e0b2801900720b7403d807d0326040429b831310a50b763d685230fed00e6085801902ca01ec03e82dd0072064c555869d040a365c40142dd8216006403d807d05ba064c01cc10100710b760b2807b00fe1ff45ee8aab0fc6081428441e38642006c015812b05be006403d807d03261f0c0b281e305ba0c9418689e510ad0b7e0f181650032042c190801b005604ac03d807d03261f0c1ca82df0f5a14bc3f94395986e234a16fc285180202f405d807b00fa183c4948329040a365c32641e382ca00640f14285810201ec03e87291d6d078e190801b005604ac03d807d03261f0c640410b82ca042c305828503c61e4464042dd8fa614bc466428582ca042c30581150f75081e20080b083c7059408585ff003201ec03e82d903260404192830d0652218c530890e821705943ee87b7003200e403d807d0202064c3b740399902059200cc019007205943ee911d11d100e601c828502ca181430585ff11461eec454889b0b5232b41f684010b2a2252081c10302c900e600c87cd02ca00e4081c8490c1620c201cc019050a06c40b280b303c6076c01c81011a960e3c081860b102a1c3c43a4103810201ec03f87a911161f7447e88c110da20941d6810b0206469c16e82df0756) (ReplayFast.packedGroup 6 0x63c70b80f91c3e08ec71485e102be03e470f80111c1603841628e1501ee1fd20afc24102bd08ee0c78e170022382c0d680f91c3e141c34e80e105961f3c3728233806201dc3e941a98bc2003a0c7c7b702bf004470581ad01f2387c283869d0bf2003e38a800f0859009e013815f1c52009401582cb1412057c2578e28804f385c01382331c2600447058025005606a424d818f018906a670b87b702be38a40088e0b034a01d407c8e1f0d3a038437285070a0a38943228e22831f037468a879f1c1d009e3db815f1c5208cc70980111c16069407c8e1f0d3a038401980c305ae0b4470d8e1506f2009c3ee818e82bf057c70b87b70351057e15780c301f2387c1198e130bc2004470581a501c20b141648e151c3607ac3b783790e52141411d8e251c461d148fc857102bd06a607c8e1f094a004470581a50d3a01d411981a91c250abe07c8e1f094a08cc70985e10022382c0d280750d3a0bf4120c0f91c3e004470580e1004a00ac06380c5095a12a471285d71c4108ce07c8e1f0022382c0708025005608cc06387b71c2e0b1c64e842b036e12a47148e251c42389c2e985d68467053c11980111c16069403a80f91c3e1a741208e291c4e34542e992b8848301d40088e0b034a1a7402d814f0466117c8a380f91c3e03843fa8e2509761ea2119c0f91c3e0044012802b093612942518e291c4a0b54062831f01fe139471f418f81f2387c0088e0b00ea0694070869d0dca141471185071c4a016c51086d124c247e45ca8379140605b41cf83a50e02383a07cc4ab152d000600082fc81ef474c62740f587c2384a013c72b13a207ac11940118066009c71480f70ebe0bb40138e2905aa384c1688e1503d61a7400885f90469004617680271c520b54709805d01ea383416b8e1b05a238541bc82cb1c2e1edc00880c300ea1a7407080330e8a27448fc87dd24ad03de17680271c520b5470982d11c2a07ac1658e170f6e0b5c70d80c301ea383407c80f70d3a2e9c5d285d10bca387c3f186cf0469009e176818f1c2e0b141638e151c2609043a280270ba2313a013c2410e8a0bb40c78e17058e384c1628e1503d6009c17680c3006610e2120c0f51c1a0bb40c78e170592386c1628e1506f20b1c70981eb0022030c34e80e1006627248fc826d02be183c3ec418f831e387c2478e1305da030c01982410871063e2478e131a2a016407a8e0d05da0b4c70d82cd1c2a1edc00880b700ea1a7407084a51442063c910816d055e0e941d381db1c1d0abe3db82af1c4d123e3d987b7002203d470680750d3a0bb406180330862387c0d4c5e105f9004617680c3016e03d4706869d004a00ac05180ad0352069c7128e1b0ad20b4c7148d151c26004470f8525039900460088e2686930dec70a42ed85da123c70d42ed81ea383407080310e220bb48da8349097612d43c28e2486930bb48da87110f9e03d470683491c2603e407b8031174e2e943ea85d10bca387c3e987e3834e1a74070803306f2149c3eec15f093a1f662a592771c411f5632687108f0b38843aa83790fa51d7e3c28e1e85db00cc07b80f90e2203d470681a700ea1a741a48e1300ba1f3c22f802b004a126c06287d51c4a1d7c3a4803101ba06dc7078e17074e0bb432786470ba2313c3e947d5974e2e942518e1f0bca1e123e7c0250056031c91f4711804a00ac71487cf018e031425687108fa709dc70a47cf9c520d2470987cf0baa389a3e7c0f51c1a069c1a48e130d3a00c413b8e150a4e00cc25289df1c3d1f362e98e268f531fd409981371c4a14142c38e230b361ea470747b581ba383c68a8141088a4a6a34ec69d07c2385c15a87b48d3b009470982c11c5212bc34e47cb835a06a470587071c191ca616085070bc21ca2215c2cb247d01ae067814d00d5001e3a691ff0ef61bcc215800700dd1f0e8de8c4e8f7f10dc70f41ff83fe09da3dbc0d11a290abe15b82ae8f6b161470d47b3894a128470f87af924a38823d6c9751c391ea60a08d148e231b5471243e184963862157c65105d900460328019018a239415782d3059238547098e1703d6004411a874d0eda1c4430783e11c411e4606d8b808f03112c3b8c43907b23872008c0190bb2175470f8b791c5100360d5805b001a495c37289d1002208d2006c00b001a328a3b7c2af058e384c0f58729846a474c6364705a38601b2292c4451c4d0a6e14d84b7174e2e941a683530a491b7e0d082b50f251abe03b82bb24ad1a7615982b91c2e467470a4645895e37b22fcc5d91c4d16561e08e1885d309ec1744349869238622c2c3431c3114d64928e1e8a4f01dc64744b18032389a1f0c4b100ca17544728e15189e47fc37983e1090a38741f28d14891f0d1470c40018002003436f4461896e10662ce8586872b06ac3838e0a86eb382c4ae91ce86c7092470c4027804e387a1aac5e1079e12942164335866a45bc02881268223044461742dd8faa2ada16ccfd71b0a0514799414b828a052c0a68e9a850b033c3b84229845209fc13d8e2e845338ac13e8f40840f149c53541e39a2233cc2f08c74839701542084193809e1a4c34a8bb482cb0d541554117822e17542ec8cf6822f31e42e98c688217013c3714103888a072a07dc1bb1fb902fe07d816281670c1412c40238242008a01cc24304ad008e1c68d4a8033059403d807d0032)) (q (ReplayFast.packedGroup 6 0x16425580271c4e006406282d11c2a01dc02d92570a4e24bc2e883e5226a387202dc027000e387c03284ab1c4e006406282d71c36069c1ca8e0c804f001c70f8067004e388471480071c3e12ac032806300c2239470a860f0006384c0f5800f00020acc0068c4f0e8a1d344e492f90eda09b431e864f099e11dc232854b02aa016a031c0271c4201e403180071c3e019e2e881a280c7003c00080031c260acc3db82fc80c3386c25581af0342389420c8e0e804f001c29a400f800e387c0078e2909421eba007c00f00c23892007c0010006384c15987b71a2a01ac00780271c36001c70f8065094e127c7148e2105ae48a2007c06b1c16126c0038e1f00ca000468a87b31c52018c712849f1c4248a4209800f0c821c2470740638f6638a4030c06b1c16001c70f84610021001e0068061015a49ec00340619a2a00043db80031c260acc2fc80a71c4d001e00080031c260acc68a87b71c16001c2e880611c52389c25780a70946389420c801080c3345400080031c26382c15987b7039a12940d484430a0e388c3768e24800f00040018e1305661edc0038e290bc212940bc82fc800f382c00080031c260acc68a8e27095e176422281790c72297c52e8e211c4a00442ce80071c2a313c8ff86f307ca387424284cc800f22940f24003800e0b3470a82d51c5200043db8d151c4e19441b18e1100ce000c307875d1c4224bc04783e51c39001e03192291c4201840038e1e80c3018c2558060800f018c0038e25095a018625880c4800f018c71380011a2a006406284af1c52174c15b87cb14bd000e15882e88003385c71380f5000200642ea85d91c52387c16582a68003000468a80651c3e11140318e1300c2001c0018e11049a3862001c1e7007e1c12000c06f1c52006468a80af01c2384c2f882c101464bdc0628e1500060b2403b8c4f1c36274407b806b1c1606ac3d9800081ef34542258e1d08461ecc15f8e2481c3090c057c0f500de38a400c8d150582028c97b80c51c2a000c62791ff0de602bc70f84a5014d02be68a87811a2a01b4020877081470b0400c8d150186126c05180a70426387a053c44508ad028e68a806b000d01be00c8024804f382c0d58374800f001c70580190f6e385c00182131c3e11140678e0f018e009c5f58e250a0e25b2013c7b71c2e033c2ca8e0e800f033c70787b71c2e25742ca8b5c800734540678e0f0f6e385c05380c7001a030c16582c7058a38a47098e150baa313c3a6877b0006387c2228027000e0f4c1e78e211c3a49ec242895d0b3e1332001cd15000601ae006927a8007033c70787b71c2e382c70c83c100062d744ae40038f6e385c1638e13059638a42ea82c51c2a313c8ff86f30e92451c0518133000601bc22587ac80b7463c7064027888a207a012c0df085500467078d150282029c05680af0022018c8e78e12802312c400882cb036d00467078d151c2e003c0a080a7015a126c3cf8e130022386c1d380250b1616643a183d7039e388c32580030e6e17ac4978e1f11b601aa012c49b0b0d00467078d150f3e384c24d800f0b0e383c68a81410b321d0c711876b0bd6387c46d8abe801f0b543cf8e12801b00cc07c8e1f004e3834006849b094612740d68e24801b009c70680111c161a740708025005603dc712805b001a003c71482330976031406e82c31c1e385c68a81410929003e07c8e1f02d6384c2f080f71c4a00340af805b0022382c34e80250056003c0cf85db1c1d003602d816b1c2603e470f80111c161a740c78137047638a42f0800d1c360b3c70a8c4f0e9a1dec5df83551c4244c470e413780b605ac70980f91c3e004470580e101461edc70b82cb058a04dc7148e150e4617843e1423b80b60044705869d01c20b5c1688e1b1c2a06ac4da418f80b603dc71280271c1a0044705869d01c2156c7108079031e08ec71482d71c3606ac372423b831e009c70680f71c4a156c710854b00b605ac70980f91c3e0044705869d0bc200345e48e1b0c1e0b3c70a418f80b603dc71280111c16038405187b71c2e0b2c16281371c52385438e92f9031d016e0b58e1301ee389407c8e1f0022382c2828e2300b61edc0af8e170186166416582c50b0238a470a85e1189e39ac0c7405b81f2387c0088e0b0a0a388c07b8e25004a00ac02d819f1c1e176c06186e880b703e470f816b1c26016c11985f90d3a05ac17e8e1280b703dc71280271c1a00cc061805b00f206b6710855b24ed016e0b58e130022382c02d869d24ae27440d68e2905a20d220d6c0f91c3e1a742f0823882d703dc712816b059a385416a8e2900ee1a741638e170f6e0044705805b05a6386c0d58713062a47040c7c0271c1a03e470f854b0ab60af4710416b81ee38940af80271c1a03e470f80111c16016c34e80250056176c2568e0f018a067c68a814102d6141471185990b02156c71080790f261bcc3da8e2682d703dc71280271c1a03e470f80111c161a7407088bb067e01e421f8e211c3a156c898415f804a00ac063816a81ef03dc709815f05a6004470581ad01f2387c283869d01c2063c3728077248e38520c7c0f91c3e1f3c0c7415f81ee384c07c8e1f004a00ac0af80c70f6e385c21582c7031f38a43e6824082bf386c07c8e1f01c2004470587f5244e03dc70981ad0a0e016c34e86e50d5e3854166823281ef) (q (ReplayFast.packedGroup 6 0x4c0db421b8026086a062c013018900de00980368d43004c88c469d8f9225b2322c1bb075918f634b8317034d18e60a7825b13d5184610581ce8bf30be42de45f78c4a025415545e7959a38d457644cd8026393a247c4cd091d15c61fd84f88603004c08e8ed485e7004c04a85bd05e60c040cc84bf0ae117963108b248bb7187420b4577871215da030c12100c21a3427d413b828204ec5b441cd8c46119a009c01308fa22ba009c0130399175e09084fe8bab0e3c15245bd871e025431282ac8b3b04841c6859589fa1a3419b41918c4206422b7c56f1255161654f860714dd16065748b59119e2d8a2b8c07d018915be47d817502de38e22adc6950f3a341a2a9c9cb0ae6271a29ad11909f9149e1fb848289c7139427180368847269454f8423158514962a38c868a0f13dc0944505831646dc1ad426b84d60002034c03d019e051c03444d381be1342266c51b15ca14744bc44bb86ce200225ac371031912c634684df09c237a4030448f8a36264456d853316510e2e1c7848f1386271c1c589af0cee24f2247c38f0962123c25a84fd09ba27044e589c70a06275a25ac38f071626bc45c89b2891f0e3c4eb84bb071626bc4d9830d138e123c01984df07b61e5c25a448f871e275c25d838b135e26cc18689c7091e12d64e584db0d4619ba247c48f071e275c1c784f1096226cc4e383870d4612d44ea8113081a273c00e8c3b0f2e1f142298c5513b1123e1c784b1091e0e2c4d98387138e26bc26688b909f513364eb89c109ba272c0f9856502b912ee2d285a7139e044c4ea44b593720e5c31a86d88963123c261838f13660e1c4dc89c713b20e5c351829713ad12860d385f6892b0d2c3448632891f0e3c1c389b9139a26cc3e889c683931b2c17d8661071e1b2c11081c90f49122611082fb1b0619840e4c52b0dce0722232c1431a5d118603d82a2805700ac09244578006433a0aec15d03b61682084c4570bce04240838a3e88af260c49e810f12b110c605389a4885b0c346d2442b9da61e8479e442383763c6a1f4c6cb07d2173220cc16f1e35104e0e08f1a87cb0e5c5f943e189b615cc28543d781ba1e1a1e9c46b0f550f3e066873e8783186c517439f87623132002c0df00090e560b7888e86eb19ec34180570be612e4360915701ce01c21b2c0dd0dea1e1c00c91e9242232a21b1ccc70d82455c0384355a2b23a120fbc1f71ed10d2668186a0867f0c7c76e433b8d8a29e2193c01d0ee504fe09f8d8c862b0c7464a42fd959e15b456e42ed80a245aa174c1250252014c24b408984fa022216cc0cd10810b4e1d886cc85a3047c08c81c6859f0f6420642cd8c3e119a165c62f0ca50b1e1c4830303a60f2a160c2c114f909a61c4826900e90b0e0a985528583291434f86b30a46255215fc4d917c6154c15ec1011b990abe1b58074854f16a4319429f8486232214dc39711cd0a263498ccc850b1004646426d8c460e1c17c88f280df0e1c037424d82ba133a120d0671cf609f4847423b84762d8431a8b62847718b43178b5e846b24ec6e742338c4211ac1fe84988453021c14441c983920a8a0d5c4f7035506a60d482291c5904ae02984f722b204aa0f5c1eb0add084e123866083df11f450241cf8e4a16f20d6c1cf035a460c1c4836b06060f2a0f3c11f09ee34aa0e7d18322e6004c45781cd95922a242918896835b0b5c2b4807d01160e8a0d5c0531096103a0d4c08304523cfc1408f46834f0f8c218418f816e076a0bcc331122505ce0cb804b032905ae03c878282bf0c5c4418df682ab0e1c30f8294826f395423c8fe48267012c4b240038006134c09986090c062d4a099c4d316b616d42698e5c81f3137c29840f78b96173c34586cb067503d620184fc81c30e144d38051140d036e2e486cb170502e61c5821d04b902be1c28317134e0d9493383c2815b00cc0108124815312a42448470800f001c7378e5b04f6399a053c9d9020e296a051c6cb078501d61c48ade80df0bfc1e1406b8572149a033c0cb05b10196186820b1cae09841438173064d018e31586010ca501861c6877880b70fb42298756804f00dc88c8df080233cbc36b400f8d1619f41ad400d85ae0312005c17503dd001e003905b04fe4032003c28104fa401a002c2cb1789000e14f874107de2be2000c003000203d2001ce1700060ad470d82b30b0a384a001c003000a384c000c06b1c16000468a80dd01be383c3cf8e16800b001470f80ad00d6382c00080c71a2a0d8c70880dd1c1e0504006923311a2488471380070c2238a2003c00101be385c06e8e0f000a387c32884a70e16389414d8e1a800b01ac7058001094a128c06e8e2900223892001c0031c261614005400380d6382c0008d15000e01ac7058001004e00140cf8002800b003c70b806b1c16000406380b91a2a01643c992572346244437989d1000a4a6c11a84210ba21efa013c06b1c1600040638d150152473a007c06b1c1600040638d1501b639f4707400b8016386a006c133239a4a62005c0010016037c70b400b801e01d4706800b00d6382c0008d15001a037470783a70df24ada007c06b1c1606ac00080c71a2a01643c992570e66489c0358e0b0356000468a800d01ba037c7078e170dee0e9c70686f90509001e0a0800381ba383a000c00f000e387c03280010006384c1598d150f6e) (ReplayFast.packedGroup 6 0x1b7a16cc0790dd508b6116833c8137048437f802306e20b6425a809a843b0dc417c821c85e314dc28f898c8557187c20b4277855a0aac178827688231e0c237812f0f490d7e0298410843b087412c431b8a26151486742d9896237c4180407380e60b6216bc3170d560d9c121835b06be036c16b83850ee10b5e18b86ab06ce090c1ad835f14221a5c62683a301860b5c18d877109420ccc35a86ad0a1e13ec289431b86ce093a18cc0230c0503d618c876d01ea0c6a2a1c79d0a86433a270c371070a1a3427084df09991d3606d86b08e83075c01480ef01151ca6316865e8d4f0dc4134409b871a0dc40eb857706020be418180330042189c04d8b252322065a26ac62109a91a767a681451b9d014602884fe817f02fc09783368c0704843a04301867a088c10a8300867b0e34052833d023a0c6a180c38d06020c6c19b425f8802097a2ffc5470695122630f84888bf7054c1c145c38c4a105a29fc129000109160a78e5681ef16a400c83070b8e33e412280f68a471a4c2e187b48a2b0e3c14443d781be0c221a3c3fd195903c60788126868716a463b83d919f10bb612c834304a50b4631085fa81ef0ffc35340db85da036c1eb82d101ee148c07c853f07fe145207bc367044a2c1c07b834709ee1252291c5230bfe28c207bc22501ed0bb630182ed0c1617fc06d82d10d3a0ffc29f87288d3b180c176860b0bfe1a74394d11d15a91a7616880db07ae090c68780f906ea218454d84fc8c070bb430585ff01b60b4430183ff0a7e25ca301c2ed0c1617fc4b982d101b603e428ac77f22bd0bb628a83d705da180c39442ed87ae14543c3911d1661097e310819104be0464176466589c21bb228ac78707ae2674301897681b7145433282d101b617fc305869d14560d9c18b8a77223a2c4234ec8b30a29036e168869d06ce0c5c51d8225160e02940bd80db118e1b2c89b8053024e03b428b835f047e0e8a34ec2d107ae19943a6852394a6180c519451587ae1a7428a89810bfe25fa28ac69d05a2199428a85ff12a6148c4c58367044a2c1c26b88b48d3b19941eb82d10d56090c6878c7706ea12e431e869d147a182c515469d8d3a0f5c1688d0f0d56090c63b84b906ea18f44ab86658cca17fc3c3852315111e1e1eb82d10e9b1aac2d482431a1e31dc421853109720f6465684ce8d3b182c34e46658cca0f5c3a685148ccb199428ac3d713020f5c5448515131d1dce1b582f90aed1d1e311914c868f0d1c365825c8ddb089c10b803681ef00642e580f70b5b16ac2d6876c8d670ebc36646a78b52101c3764451895612bc22843d785a212dc30d87730d360f5c35680470986132404c82fb03921e8a34dc01d080e0bb43d743d785a21dcc3568047096e186c2618347060e0f5c29f84c109861a9c34d8f1f0cc20e440b384168d373d0c1c8841685db0c1c34980190b8e1a24341867d05d912de356869b0a261aca1ebc01906d60c142c6878705ae0f5c25b83ca80cf019c4c28e931c023ddc3a38fba868f321400c8367062e089489b85c9067216ac3b683468f6b13c434747b381da049402887af8032173c2e487ad880e1ba23d5cdd71dfa051c7eb44d5880213541a545fb8032173c1fe855680df1e541eb806e8a5f131c25f80c486bb49ec1ae42d18a5e0b4435685fb0c061c022fdcae719fa2caa297c6090bf60b4434d8ad5223625ca291c52f1622148c4bf452f8a5e14544c544b780321b2c5b884af096d1ea600e809a8f0f00641b583050f0e0f2425780dd018a0b5412b47a584c612cc3c1417382e6026c0454787814619823c2cb891522098a3c1c4dd08391e063b8835e8ddb1a5435086ec8ef31b2c3304771862e0d1493d80ed066d1db6091876c896f1324062440b8be217bc25b840a8e2b132426080c483a3074427d42ed85da13f2302c05504a50b4630286ad0f020b4437c87791512147c38a46f984861aac3b842d1864218143b986ad1512143c168851301f213ec27c80ad00a6130c20642d18a1e090c00c851301f213ec27c82d10df11e061b5877b860a00e23b8c31706ce1dc23bcca2d0c12290a3b9c51b15111dc61ad8c4d04ad05a607781688df314c41ec8f8e8c0b1be4302860915b21be43028609223a25da3b7ca111e851d3688e8b148df31be43a6476d823600da3b5c1d906d60c0c1e442c389b615cc16146f98c161be23afc2451f1d1d364cc911d16591d2608c80128e8b0b845fc4487870a121a17ec2fd0ad615cc5684743812a065a3a0c4b109f51c6617c824e84d3075c60c82690e311cfe1c384168e6f469c537473388ea05f2395caf912ee1ca688e8ad88e471a8427d471fa31e066238ed18f01151c5651a894f0a4628b2389caed12e2148c56947118e0e31c2384ca6f0e0b0c4c51a45f7871e17da07cc68901f11286344868d09411c0657686f992e244745694535824212ea09cc3030271004e009853489c7004c27142ed80260bb2258c01309610b4600982d087af004c1eb4269802609a20f3c01303cd071e00981c682bf004c0af46f7802648a237ac013124100960098024801b004c00640278026009a376c0131dc51ba60098a008273004c09c46e7802629a20f2c01303c908b6009822c8dcb004c743431b80260c6a368c0131c111b3e0098ebe8aaf004c2ab421180260842357c0130e3d15a60098568836f))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac76b411585ae0452059cc9b01650bc634b81230236121a08aca89096e143c08a848d01b612fc10a82230d420bc225fca89096e143c24680db097e19fc178c4f907da315c63182f115dd12fe12e86c5096e0d9c583811b15120c5c79b850f047a0d9c18b8b07022a122a109c6cb047e45f410944b581b6150a24bc4fb0986151a207c51b18b9019e2c18066816300bc20780b0800b001412c448d8d5a14dc389448b8236048c34b803713420cd2007cf61189a003c10144878d8a1b2c24385b3006e1a3c27a80b0890f1b2c1fd896316721262234c1c503762732215cb5916062d546848b3c881b2bdc31a8af2837b259c0de89b887e3259c4dc8ab3155a06f4480436f95ee2b1422d8ae082b32b0471889ec826b056409a42c989ee0b220d4c1a9027a0dba07ac9a30c5a269204dc09b01ea35221f5cf610ef10f7e1128f670d160ce219ac1230dcd0b260938334846b0b242cf823487bb04bc2cc826287af0f5c12c43c395260984509438591e212621b9cb3f15021e121b8cc5718c62d7a19bcbfd09d90cae195833716390d6e4508b211616241459a433787e20fd4581432b87e60fd457d431992d220aa17eca8319662812171c9470f7a252a164c69d215906f60de81bb15650936835909304fa39fa06fc24d01bd0a263078580849b182c3048998845b321c3c1421d934626544af899b12f630344a6421b97fa13aa0fdcb4d0ada2cd20fbcb19182e2bea0fac14d1fb1057e2c1815e834f45cc28f41679ab2157a0afcf2f219905664cf8b1f0a522d2a09ac9d5133e2c7c0c48b428243376c7ec81411ead03c623483ea81c306740cf85df233221a205fc4f708c502be3da8d24813710ac0a38134801b198426384bf001901863608f70804745cc04d853b00c202fc05780e106e209a401183fd1afe08b2011c385017e02bc0708371004609a424788f7134e0154030840f005e00cc1ee815f08ad008e01181210a65038605780bf14760c6420440af870a05ec05740b384e6080a057c0bf0d4e02fc2eb851300c20e141b884d30956056405780030919018605980bf00c2026c0b3837301c1018629d80b3017e0e1402381a70242018407884fa834f02fc02380b30a26102447b861d164902ce05980bf01360dcc2ce8167896a150204dc0bf0a8a026c2a340b3817e14ec1b8859d0a2623dc05981a309561aac31e40b3817e0dc4134853b0b3a144c47b8b250c3a0e1434b80b303ee056437e861d04d21d8c32d83cb0786074c0bf839307423a7c37b8f6305120bf488491130c1e420a05fc371017d03d63d08d6481e31a1426f80550bb61032037c06f19ad03861c2916d0d7e1a0427b8336817f269c05f80f101ea0e1434b86fd01c20c5c08d816709ea130c0d3840d090e0c141ef8f730d1e0d4c12b41a7986a0ffc42c80190435059e05f80f5043a1bf426180f102360c5c070869703f613e424b848b0cfe1a14344845903ea13840d381670f8507ee05f80f50b3e1cc20f6cafd0ae62bfa05fc0bf01e21bf408d81ed0b8a0ffc10d8b25003221620f6c0f1017e08740f6848b015e000c42c8b250922189a0f6c4f70df902fe07880f5017e13e433f86bd09be1a243428497070a1654195811b0246081434b845903ea1a840d381fb0b1209342f282470072059c45188ad0e0622a20b3c159022a1eba06fc9a50c0e266a05fc21d01e203d429e850f070a16540f6811b074a1a5c2cf83cb078a037c16480bf0dee49ec112824706b6059c0d180030f020b8c62e88b0899b26442b9899483db2aec38b40f581e20e1407a91730a8e123c47b85db0e62452c0f640f581e2180c07a448f899a123a301d1730a8d12362478057222a1f9424644cd8a361332171c60305c637246fe460385c61bac225843f1fd63edc3b08e8c81e303c430180b386e202ca3e3cff71c0605047bc433580a6103a078c3710f8e14ec28988f70c060e1434b8487060a089411182570dfa0cd401c835322ca03c23e3d1730a8901be615806e8f8722ac4488853102a1fb416f889a8f7f20d440e47bb89de2c82301c6030d5a144c2a280db06e2433a093c0330042049a3dbc0b703b91e0636683e38da2189a1adc385062e1aac1ad83170d561e020d3c3e303f6069a3dacdb504fe3662256c4ad0b411ebe3f0852111d91bfe88390fd0c1e41da375ce711bfa3f443b08fa08a670fec37f44cd899a14cc28c8990899b265c2908b2881eb132c6bf838509c213e427d83fb023603d426644178c42105a301c6030a1e14ec289460386e245cc2a2851f015f0e1418b86ab015e090c3c044d389a6202c1e5451f8476180a144cad724de2b8a0e1c6c10511045608a87c70a3e1eea026c1c3030e10043108f6d11c60134009874f167114de29b851f13110b1626e86eb07b6158a0ffc5bd0bee0b140ff441987ca106418947a587da120a3d1c0db23151e1e0e184010e9e08ac00941658c3e01fc03d81650551148e29184fa8eff03940f547718dd23d9a3a6c40117111bfe07a83368dd7137460882628dbf1a7c3a646b5823e0464374460380ae43422d6c43f1bb5155e30d913689e7021c1308e668963108483b43e18c66061c2d681c281eb1a3407a42f3871e0bca064c6a307c102260648088868f155c2d583468943137c6f841e789e6079a0b5c05f02d5057e34b815e866b0c5c19a433d81a6) (ReplayFast.packedGroup 6 0x1b5c2b284c5198a238c07986530dda0b42164c2bd060a1634257857d0c990af63558c8d04860d0a0b8c6c109ba186c18384e90d9e218410d40a38b52343c1218f8f0972028c17a86488147090c2d486ab0d26343c1ba833f1f1e12e40b886ed07b2171c07380a2853f05a424a8665069509ae130907884bb1eb4071405b98c6016c30942358b2e25842c7422d870a132a074c00104d60a04772402d80f6006c03f802d00fa03a4415822f0ade3b5c756826b06f20ee476d42259352041c4a6415382a6292a111ca0b135227a41618a04843b02b4250421b860a3d3c5b842158d960f2a065c0dd03b902c62bb82c705ea032c05842138d121a3422c411f82d21b94201811f09fd080e18f80ed0405083e49289750931059e26e81668407090c56541f7840a040417941e784861aac14f8e8324f505ce350817283cb01fc23041c380620c7411e8f36832f02541c787650386065a0d5c1ab0181077e12585ee83a31244249833b2251070e0778f84837b07943ca412386260af45f940cb89ba048a058c0cb0162463a0bdc1530e7505ce27d81d10f1213e20b4c4df0ae1057608c81e6826b1ecc09441278d22156a091cc1913f2031208ec38f0385046e2448390822b030c1d140e38d121ad427e40b18f5202c2065c1d7071205ca05cc6ab04860d0c67240b38d2618fa058c1d70e821c72057c0ad0821029628e8cda813f024441c405394ea116c546404f932a116c4bd404d954e2b0422d8ab080231d34026400f940a021c57e400580461be4002400d809e09da002c369001e0014006838d014a008c05c8367097605ec12e8101023a081410a80e30986354c3ce8301015e138c235863b0ab9003e29a800d801a0404059815d004602e405281270f3a032c04f83f1072e13ac483866d05f90036059800502ba0d9c052916f160e0f7c10a822309861e74261861d0162084c00884e3001e0d641cf800c8023106c02981350c6a0042059c15d000a1a5c05981150666046c3608b7c8237057400284c306ce0294247854702bd0456059836722de05741098005042a045425085b30d8a0c5c34b84590cfe125a059c0b902ba001418b836700462c1c12e81230d8a046c33e80b304aa0d5c0b483d3180a1db20b4c16909862ce40ef848f0a8e019a059c23d016505760ae80a506ce144c2a2851e82bb05741028005022a029405c802301c5062620d86d682bb0d9c05c802304aa08fc1eb4115844a0f82071c23b022a038c20d80b482370c5c00285db02360ccc79b83e1047a0bc2093c4c30009038e54c8a930e062a7a065ca7b15061d4c54740c1a18616b485c405393ae2d1c59081891345001623e8005014a02e41c6817b0a6a09741028f4b00a502be10d809f9dbe1dda029c4090a260cac2a29071063607da00fc41d1b3604bc2af400f841e059a002c47d014a003c2898545000a1024195801f0202049c21a90e709de2c5c58f84211599007e007836701720294002832b081215142898b07040a3d2c1ad81f720e1001600780050d820d9c18b822502f60ce43658463003d003e002800f0f06014c11683dd0a49014e091811b000a08940bd841107fe0f0a007c00509ba0d9c58384fd044a0dcc5438796800b11f405c8005044a02940074005814a02e4002800f819610ac1b880c10bfa275458487d71431001612e86cb000a123400780530aad003e12e86c50d960294002848d0202003c1f6801f8b9a19f41aa400f8476003c3df83370379003e11d821b037a1eea002c0a5000a089410280cb08d1001605280b905be123408d8123001e1dc400f80cb000a3cbc2c18547091e43ca002c023014a0d9c05c82df091a046c091800f0ee2032c00f821d013e038c11e8335000a16642cf80ae81c70d9c12a40cb8856106c06083f316122c2c57e85fd0fb5030620d840d07d102be0c58e6d08360e4c1a886db1bfa02bc8cb401f891a029405c82df0236048c0078771043a040401182c9003e3cbc2c181df081d007e1b3825d0d8a029405c82df091a046c091800f0ee2007c18b82c909161a641f6821d0202008c12a835706a608d406582dd01820dc40718a9913aa45dc5a140e38bfa18d41f440c195820e5c54e400f86ce123405280b90046003c2158101013e057411d80570006095407190271d2e062c27b908521f209fc2db8a1d13f6305c505400f8046097436581230236029405c82df02020c5c37485cd09ee121c071823d04063cbc2c181df091e030400791b71e19123623e8367160e0894052848d040a11a4195c32b0bcd12361b38b07014a02e416f822504460854102801307da11a618d842a881f123c06084691fe90fa656d8cf515c10f0e36583e90b9a01f437441f787862d620decb1f0b4e07da0aec21d022a11a40de815d02fa021c5868b0914ea183458542df92662034439882b11860b7c47f435582f61b2c34b8355226d0d7621086fe863716fc45085a316bd06f623489c7139a1aa44e5415d940a282c5078d55100d05662cf84fe822b2b0c55b8159157903064f689b9154e06f463340a5822a029406d86ad06ce08941f0831a814b04540bd86cb014a44da029c0530181029608a822506ce2c1c18b80a508c604541128367160e014c18b80a500460ffc08d84f70822057433e86e90a020d720aec0db1ece103c071c0e302b9121e1ff876c85af)) (q (ReplayFast.packedGroup 6 0x384443405d871e01743a1807d0eca03bc110834680bb02541c7805d000a069c019802107fa08cc3ab859f07ce1e3c38f41a780ba02541c786230d2612f436689e71e8501760d3805d0e5e202a0d3c38f008e01dc3dc41a58daa164a09fc13f1531063622d86628223469c10283a912920b6c12d8110828722e444e8764827f04fc8d38143157a0e5c4a481a504f6063450c41a582862fe455e418d82862af41cb818d033f0e3c0cecf1b0362048a0c8cbf905b6278c2de418d93aa050c20c8abc83173b84366417384ba172a0a1c13f02860c4c54c417186d61c9a0a1c99f02e20e2408081731696050c5a18b330a3a159c2c881b118a1050e08086fd0d82050a0b9c1010dfa24b40b98b430d82004a0b9c1710712075c0ca814f1b5a2cca0b8c9d5000a29540b88a99000a0c4c52a4171820e267a0afc05720cd052620d86d8828b1f0430a4143925a004a09fc00514a904e600282c0824b13dc7c241118c3e1752074c1a901d20b5a03dc56900f606b2079c0050025035e358869f019503562b980ca819f11f439540cb88fa1e8c56d40b1954a0e5c53740af8456086401b40978cfa1a2c4328516801b01540064089828605146c8401d803a10f42258d8880ff18b433186dd0a9a0f9203bc683073901d6349876680cf082c4504051929a09844af403d807a17a200fcf3b0296007c09f81491a9d007e0a584651a6500767ef84451b0d004e3d1836b002a00748b980130a8a144c134812902123bf200ed17306d6151c24782c922e60dac051851e80270dac00a801322e6014410e825704aa0c141818227014601d404b80f3016200740568435015e015c11d84731bba40dc8698e7b218a432c2ec897c803b1a4c00e84fd0b8a0b4c5f783590e0e0442009c013002a45cc1b5801f0a8a144c0948269008e12d41b58243034d007e3d18243002a45cc1b58051043a007c0238074803f0dac00a8051043a062c8b980130486007c182824701ae03cc05780570476419c8098e7b04fe088a00fc015002608f4028823f06d6096411386a10e2a0dac028821d015a062c8b9824301e618c400f805700cd01468b9836b0a8e123c14f815f02e2132a009c01522e60dac00985450a263bf403b836b00a101de8b985130a8a090c1b58109008e147a02ec2f9044216f2009c7a306d6005402e821d0486004c0c6807480270dac00a821d0316090c7b68435047a45cc03f8077069a0d4c12c82270d42148c009407f860a091c0c8863100ae08ec6ee90d32026431473d9067088a09fc4f9407786d6005402e823d0792096411386a100d7167c27d405da2e60dac2a3848f171a0172034c7a30211019e11d8241044501760af805181b6433a025c7a3047500c635c894c803b19fc1094015803a0dac018801500961c9c3bd8243074201441d8805d159619e43c0405d86d600c402587270486007402883b124f60c9c12a405186d600e2025c031048600741b583b904ad00c600e801522e600c4025836b04ae0c1409c8003093640d412a8ddb1fb2017491280cf20ca01dc1bd82b913a2495c0cf819d1eae1c1c7d4404b86d61c9c0c58351047a0e841c9858b00960e94182824700063f646ed8f5702424044067803f033e1e62025c7150006096409086f118920b8a018c01d06d60ee412b8015003a0e840ec80c506d645cc0eb83b9076608f402584c108ae144c12c8051043e170c0b9401d802a0dac033801d07920bd40db85a0803b0dac0f3801500ce0dac3a59173003a0c140018cbf17de0bd418283e2803b0dac3a5876b00d20d64127927b00620074117406986d608f411f80c50982014622b851304b208bc4f7805080cf0dac8b9804b03ce0dac1e482f5060a0f143a580031fb201a41b590af05ea0e94033835904aa40d438382911f521aec8324069893610dc32590c3094a434a033c18b20ca0aec03b8ddb048e404401f80cf0342247494781a3028e06ac780404b8b3e00568b9836b0a8e123c025838900ce005422b85d10d56090c0e1806906d63f5c04490331bae01fc06782f91ea604e4831849b00d502260cf819d1eaa1c1c7d3407f87120f2a034c36b20660e841d283b921120acc11c89d10eba40cc84482b31bae093c06882e704f22bac3788f64802b0e841c4836b060a2a1416380c51bae126c844864f19720e94068801520c646dc13c82cd0c3e0784177840917e212a43ad90b51cee431c8a9834e802b034402c816d00ee18dc158801520661d6c3ac835122a61e4c7aa8089034a39dc0c08fa680cf0dac03f8b1308ad012e8b9848f0a8e0dac0258457060a019c1d080cb042a14bc10d4067a15a0f243db914b0dc2433436a864d21a1012e1b586ab0486070c03f804b20c60a2c137404b86d6090c8198dd7074a0dec4e891ff0eba1bcc06a8fd700d23bf4101927d025e0494174804b00cd035697681dd01aa42241e78e7680ff0dac0f3402f817a00bc21c801900fe24b447688b105ba12c216fc0bd005e10e400c808100fe24cc49688ed06ba22c216ec31912650b4616e88e681e310bc07842758d121e2c350426b84b6357210ec22104da491c38c40b1937e275410e89d880eb0e2403a847d016208ec62f8416843b180416540f388fa028c3108401043a322c21a80110476015c13a826b083603ca135caf9143e2cdc5b08a9f16c6108413540f38c42) (q (ReplayFast.packedGroup 6 0x11c2444233846625341cb8005003a0c3410089a28467001400e8233072e00140cf801c8467106449e422f9322268c4bd8995099a07ca116c511132108ae2e18129012a3e22111c7a308fa088a112c36b0aed088e002884d0d6e21c205dc1c5173100ae009801b803600aa037c77b00de0c1412c8257047a088c00d80bb0b1a08ba111c1570025087e3d1813e835706ac05f40b3816628d210ec9c1154e0704580421b812a08b20a9c1531445086693c82ac80a7014c4ca4213a34e00720a6c0df01ad02263e38089029907d65ea8bd70d9907c611289dc829b35940a68f3c83db096c2fd41dd803a0c4c0a541b9965e0b4459e41b78d961b14233838714e106ce002810283570c4c04e41a58b26163c0d8850f033613fc04187a4831706941d5413d9e6a361c09e8ec882eb0fcc0b7c7250b7d0436086877c82b72fcc0b78312829711f409bc95f0dbe256a09ac3a9234e0b6c1028a57054904ce2b586dc81af11f406b897882570e1c03b841681e316bc078409f871e027a090c5b10ebd046e0c387868207291c52d40fd8846276207bc6ab01ed02ce06a847d01fa02cc06bc0db01ad02ce0598a6f020626fc06791a7040a046c414813f1cc21ef40f38aa4823729bc18688b106421b0c31189f315ee004c058820082070c4c083897881fb02cc06787a315ee03b631680ed15c902ce23e80b3040a469c3d18a6e8167186c23e804709120c841e08391016503b632f80ca81ab11f438040c186d61d2a05fca410dbe11f4526409d813a036c6648a7e813b11f4547409b872e2b0a007c00f138d02665ce807999e610fc671405383e2272a026c30d1b7e2cf2021c4750ff500e60838732805f26540278aa2803b077406d8cc912a1002630782c08003186c26180010012007400080fd098600e430d830516e20dac2648a51079215a42ae401d8002186c0ed8693023609c2004c4dd16a1000623e80470f4600142618053009e030400081071acd000626187a300a60dbc264802f0c3601e434d80990072338418389df0b42001400080091a66141c00e4009805e014c03c803919c2186c18389df0992130c34d8099000216843d180c1009e06ec0268009017e0862004c4c30f46014c1b78ce100f22c9c264802f0c361a6c04c830713be1a4c64685c7027e1a0c210914d1a4e062c6f9400189861e8c1b78ce10072168402780050c36000409a812b0896111400e81411ebd000601c8ce109861e8c060804f0c361a4c2da864f0002002402681bb1da212240c540098012040c765400980120354021844b088a3c2a03cc4c30f46014c060804f000a338401c8129021201e404d85451d9e1eac00f81bb102e0d14026815b132618c204dc1ed0296053440b8ed10a9a3aaa03cc7a3000a042409484c300a60304027807919c200e46998d47037606cc0dc849f009a04a40848d3b10ce1324261861b0d26193c36682030d662fa404e81ab1a7a34e41098d37057609f441382ea80a7186c2618a510f46001402981090a26026a029c61b0986294467080531bf600e46c583d5005e13243d18693060e1a6c2d089df013237bc69480d5087a379405f8d4302ea154a06ac979137e2b140dd8087154a45344f94053805e186c2618a510f460014670803900a63fbc076830713be3f9c22280d515c103b609481091d99014e2618ce1000a1e8c017861b14a2014c01c8147029a1c24225844501360c1c2d089df21ca02fc788409b8252151478c405392f2268c4bd899508963402017c61b09862944017804719c2443426487a3091202740c58e90805f011c670802f1c0e00e46c884c30f46013c42c861b0d2603040dd804d00a63524099914d031634b2029cd91020205bc04d88171af900be26187a3009e00146708039005e04040a3809b1ff2011c40b80c11f16041c11b402f808e00e40178ed30f46001467084c3026616842838c8d026e3f940d18ac5087e3faa017c4c30f46013c01788590992011c06081bb009a186c3498c35075e2fa41c380c100b201e4327809d0356014c4fd8b0b15fe29d4130824d08ba06dc82d405380b201e40298b47143a1154043824d036e39ba029c05308b613cc50540c193ae272c22d89c0805f216430d84c314a21e8c0028ce10072376c7ec90c9009e04840fa8147219e3c0409580c101da173c64685c70a2a244c01780e2809f013c4d140c1815a04cc73c85a10256277c85c80c108f22b1210cc043000107b64ca8b190a5a2b820e4c0051469046e002811a8317154c8cb808703d9025e31a82c08073186c2618a510072186c34986cd03160d9444c86608073072430d84c1012e0efc33082f70072193204bc0970442076c002839083b711f402341c988fa025c19683bd0392011c1c8409788fa025a0c7c5ab0b99025e10c81db1b2e186c260865d0f46172402382df031e1abc3c8809684330c140edc1db04b20edc1de818b8d26186c13884c30982062a05dc0bb017a19320edc0470992076a10ac9e9072e27b202dc62d00b5084e084853e84071a4c3a341e787260aba0eec47d12b107664e38421137d06661c78095033217da0e1c47d1636036c358869f161d06de385833d0eb104960768124835b2f9c5f286cc80b7169402d41ab8bba0faa051c36b0145066631c81988353138c74a8036834f00cc5438b8908d901fe1cb807e81c3) (ReplayFast.packedGroup 6 0xf42558033016219cc2258447172e013c05880330d261b2433986910d2a1a5c06f85490b3e032c0bc8031025208ac077809f099d00f601980b10d2619cc34886951716338c1098cdd009e2fec06f85490282167c61c403380662e14657805501aa32fc3718cb1007a17442e98cc1095e0b54323403d995e01543718cb10042325c06886930d921a54363869701b6072c1ed8cb5007a212c0fa40db8042325c0688caf090a089c5ff8cb481ab008412b4033970a32fc22580b080431a4434a80210162036c06a803309722edc1118b8a81ab035406d80330d2619d433886910be6197400140d58042035206dc021173900ce010803301ab092c5c240338066008406d8b9c806700cc0108691027e068c06a40338cea19c42f78bcd0d8e008434986910d2a091c5d08b9d16ee036c019820f08120cac5c5403381b600844928b930d261a44085879b17162dfc2dc860f16b1008633a86710276068c01081df01620394224813c804302c4072844b02761b1c49281f9041e042c4ef803303921d5c14781630532010434a80210d2e04b41e681a30ba21b242f58c75035a30a43bf8c9081cb04ec363892503f2083c08589df006607243ab828f02c60a64020869500421a5c09683cd034617441168c8317b6306c2f580e503d631920e4c13b0d8e07e41078083039108b609d86c703f2083c085892519b2020c349869119ce08b43cd8ce30392320c17d8288845b04ec0d186750ce217ba0fcc6930d2a10240fc4227995e124c5d9413d8d220fe209dc0b10d221a5409e8cf3088604ea09ec69501621a4422684450a8a33b203cc13d00f1088e22382178a8a2e5a0e4c1c912ea07e2109c44d0e1907e605886910d2a144c2a281ed99ba112c6834041808200fc62941c98162051e0a38b45032f026409ec13d087a11145c5414797862ee42228b64827b33542258b8e8277151468341338f460042092c6c90d8e1a5c5ce8c451a0e051c0a081ad024a301a06bca9f0c5a2a72065c0d70896032a06bc13d1716051c5ed40d596f62e3c2f08ba081972db409d8b7280130e5c2b58551195604cc333800906f902ce1cb8134816311f43d181c90166035405881f913e502c606b89bf071e035c4df80cb154a29bc058819c81db18cc2008227042e1d2437640d780c629ba065ca6f004628d406589bf01ae041c38240cf861a0c9472b91a70202053c102860d027e20a467286211b55032e57b80cb019e065c07641e7822609b4135813e832f008c51a8a6f03ae2bdc0aa817113e5055618681e70401032e0028a35032e27cc0aa80cb071607b2065ca6f15c20b0c0654197800a29bc0cb8a35186603520aac1c902aa27cc05980d503f3082c39b40b38b6a0c840594155839205541c781ed95ee29bc30f91a7040a0bec3e282a5027e103412d8e0482ab26fc537830d0f622b3420c81551549074e8d38a9c815f2a4c1058a2281270e240e9916301261fc2045c3890fe2022a006c5ab0a56188c0578037001a173a0eec7a308fa2aa20c7c3ff031d01de03b820283a308140028eea832f16d4059417b84464a3a0afc22323d50536111891c8297088c22f40178446005a09bc2231a0904ae11182ea823b088c8d44109994a004207ac6ab1aad019626a80010a8d018e18981070021009601285f080a300148d38a4a809f1cd41a0403182f20cc43a8402f800a005200ec9d90c5a275a008c075000a00c40088547171a04040ee401180ea265c008802f1321004601889a30466259c008801d13360a1409f85a70c6a04ac0288614803b001400e80310466259c008814b061a18744d185a5009e44ac64c8c6f129a081417f85bc809f268c002801d006208cc4b3801102960c3449e8065129a0e1c8d3815505fe08144ca81ed0e5900464d280f50ca6053407a89a50062268c11989670fc21004008805d01c618cc0288f4b18b60dac0af4011934600c4002801d0022040406b832900c60814153813e80630014018810900ea260c11d89968063013c4d1807500a2052c002801d0466259c1c4803108a6260c4cb89eb029e04744ca854d026e06c43ce82be826f001400e80751346013c0a58051132e27ac01884530466259c1c4814f023a26542a6879d0b2104762b185610f3a1394669404f806204dc02e811d009d04de09b8005012a00c422981f9032e06c403a89970f3a165a09bc99b12f601d44c1822d132d00c60bd825b0062268c0e889a50426122409b4213806205ec12d8983134604dc03a8997023a01744ca897b17da25e20e8c17b04b600c44d1873d1aba08e44cd417b8466259c0188387130605ec10281d113360be439682a312f6020c29341d18466259c136803082f700c40bd823304da259a0bdc23312ce00c44cd82f91346260c002801d0ab225ec1948c4b021100c64d180511346001403a89830482084c01886190cd2169c09f8ce50f3a369a09bc73d133501d603a822f0d8208fa03ac2410466259c002801d026e17e44a68075047a266a03ac23312ce090409b81d707121a4c03a86210d0607442e64137826e05ec0028313003905ee49e823312ce001400e8101021200444cd814b186625341c386250b860a540bd899484830814109423f8466259c00287e1002508f6619814a8427052c002821284771d4c4c8419982020662119c233026d08e6089813e846f)))) (q (q (ReplayFast.packedGroup 6 0x3d12016c7a3005908ce3d18e4481fb1e8c07e422f8f461612116c7a3071508ae3d1843083df1e8c0f740a78f46029a113c7a31dbd088e3d18a5884371e8c74442198f46324a10bc7a3109d084e3d1880c84231e8c476420f8f46235a0ffc7a3111907ee3d18b3683f31e8c54141f58f462ca20f6c7a3149107ae3d18a6483c71e8c55941e18f462b0a0efc7a3146d074e3d18afc83971e8c55341c98f462c320dec7a3160106e63d189c0835f1e8c4e641ad8f4627620d0c7a3135106663d189d6832f1e8c51341938f46288a0bec7a3147d05ee3d18ac082f31e8c4ff41758f46287a0b8c7a3141d058e3d189ec82ab1e8c50e41518f462d3a0a6c7a31539052e3d18a74828f1e8c4f441418f462a7a09fc7a314f504f63d1887282771e8c437412d8f4626e2095c7a31365049e3d18a04824b1e8c4ee41238f4626ba08ec7a3138d018e3d189c280231e8c08e80630ee62d3459a81fb0b1e147400840638f46275c54e802300c504763d180050582287408e80130416074a08ec7a3024600045b18933023a0e4c3de8124823b048c157811c82471e8c59a8b4d1266048c5b18af5024b028c09f4123808e04763d189d7153a0014031c0630581045e2fe80b08217021c073c0b107e6120a070c7a3153a2d8c21483ab143a06c41c7812281bb1e8c50f862d14390136026810281b325ac00540d589ba002a069c62d08b6318488f40d19712002a055c021059902a62ae800a8123098c005408b856e04da03dc2c51711008601086c307120be415292470b7a05c412886c1076e3dc2010c1570d8201ec03880a905f20e241e380710d821b0c3b982190552099c46280c30dea11c40de802080f71b0413c83a5076e022c1da8249068a038404880950526153c055923b241e274c03d88f901a2193c5b7812b093e0f52068c0ab074a039c24d811c8027004c06880d301b9034606a80d08027034c0098ab681ab03640084039837600e2069c0d301aa002a06cc9cf020e0362072cd190161034e5978a930d46039455b83970db615ec2bc80e5156e0e5c3518005149e246c1d583a90db2034c15b814b236a2fcc0028a4f0a960e5418940e5800a1b0448f801481bb2adc3b980dc81bf1a1c2828c7e81bb2adc0028a13149e2d640aa8a9281b73dac8d34013923e004a06cc313152503561d2854b037103460028a4e819f1e8c591409f80161b0404f40cd88fa032e3d18aac818f469c18982050331001e0038270816f001c0ff408d800e023204fc00703c1026600383148127001c1084083800e453203cc0070d9901d6003868e80db37ac05f40599492041c4e34013800a0dac00986c10b063cbc65e4055815a3db2029cbf904f6261a026c62d058100fe30080b080630e5c088400b88fa002a010c0930435002e3d180530162002c0108b3d007e2d22005c00b15fe008459e83f3040a00c4026838f0c3e0bec15680830905014e0058aff00422cf40028a4b00a305d4058404d94162a340028a4b00420132022c20b02dd00f61f980b080432d1c0188021008e2d22010c021022604fc54681e71cc22ac2010cb4714162a340108b49008a2ac401e8ce91a1d01160188389000a292c5058a8d00422d240678b468043011c018400b8062002c5a48021008e2cf2010c00700162d2430e8031008a0e2436680211416025417f91f5018101165468ab1072e00c40108a0b02860112010c0211519002e018800b167a01743108b4714162a3401e8829040a0142005c00b009f181c058400b8062002c02d8b46808b0014525403d8c1a04fa018c03d00621e8c23e807480830fd4058403d807a02c201fcb470c0e220201ec47d126a00f401f810706262a3201fc00508fa24d4525403d88fa24d44e5403b808a05f2018c47d006200ec3d18ab0807700ec3d18b3a80771e8c54680050076104c4d6403b8f4610644e540339a3602c2018d1730f4600145258a8d061a014a010c0051866292a005c005149618445054007800e1a4c3488695001602c439a80210dde1024261879d19da111409340218e6a02c40058975042607b2005c6910d2a085c34886950a25001e00386930d22002c00140078062001c01082ec800f001c005c0310042090c1294007806200840198007173a329c62c8ccf1a16034415a803f035e02c40058d070076084c89a8cf28017167c0d18c45173a00c462c803f19e6002c027403b8886128c0a64007899600c401086c90d8e001c15680d9092602c426884ab0131001e01d8007016e1342003c03300ae00ec018802104e6134406380dd01b22e746538ccf1a22342c622800700b20ad40d784a7007900ee23b80330062008424d84ab0162051c5ce8ca718b2333c685803b019a0a0402c82b5035e0542019c9b1173a00c462c8ccf00660104622841f009f06840108ca7056a0344679807900da053437d84a5093a48846888cff0bea15d4648404180822e2c0248b76806744d40188c59199e33cc4d8800b973a00fc0108ca7056a1a4c36486950d8e31140d08033093a33fc0c983db090a2f0c1af800b035900ce5ce8021194e03440a6803302f500f61d3811c8067110c0924031806600c412486710cea015437185f30d221e8c09f8057022e078a018c0b1032e00cc0588031173a084c0f6824918ea008465386730d221a540278c070a92167c3cf8c448063) (q (ReplayFast.packedGroup 6 0x7ec214812680d702040c540438086168202cc00503d9015e2818010808712b40e2402b91ce049a014c141013600140f081430205007e0a781c2803700a402180050036008c026401b8052006c0028043003e0dac00480590096015c7818cc300550166002801f06520c4c0a3813d014602ba00dc01b0449010e01480c1072600140038023003e0c4c19280d70cce1b6200dc36b00360c0c18284cf017a010a016c0410025006e17a801b18321b4200dc05905ea0be40148005003e1014368813d0426006c0164059805201ac02c407582f20494216814680d7087c1828005003e00fc054810280b300a417a830504ca012c1b590d280530ddc0148c190087055c0794029958e0db41bb8005003e04a478080291dee44d477c821d1a7500a610b81a31df1007e00f8029000a11f40344029820200a43b981d700860e240ca8059029e19ec118872100e20e8450a80df086603aa02ccc1901e5010e1c481d7060a47ea00fc02300d62b1c00f813302020dac03a800500b207dc351810902621c1c04884db00861432035c10102b2007c563813302020dac03a800500b207dc03580d509e2010c866401f82022b1c09985991362007a03acac703ae0e240ca87070211010e2b98058803f168429c801e804b010c03a897504860064012860480eb024c11580430b520ffc00c86ab0d9e028c07c84510ede01d2115c013009e010c00c822b150e0b3c0e38a948457024c002801307da03bc1fd8043045616c4298422b8926124404980050026040c1f680111142081413b838f045602a20f9c1f3002108067208010811f023c23d80ba83df004c2d285bf040202ba049c04301f207bc0498019048625d42f886410a5d024e12186ab003225d41a185f10c862a1c257864124aa024a0f7c24312ea17c432e860482ab2284008408f82de077c09287d70245010e021847d043e023c1f6803f022e05442008047037a08dc0d787d702e1010e23e808f0086045c2008cdf046e045c5dd83ed049e07bc0aa8162849f045c5dd8155039507be0238bbb0fae04b40aad17d0b19010e00283a508fa023c08b840119be011c11b81ef0372077c4a08155008507be23e8117011e337c023823707da039408e87d703dd093606a84fa81df004411988a081530c4c0a0408f8aaa087c08b803f000210040e480ef09e216640fd8011011e140c05440efa26a087c08b803f000213540e48133000a040c1ff84070032093464286a1006e1c8c07781fb03ee079c008808f21f6116c0c5424d8002087c89a85c50c4600440478b4502ea07ec0fb81e721f6406c745845b04fe03546fc804b0289045e10f81170025092e01e85ba8493077c3088940848f15b40e887de809b013409240b58002130c009810b03bd013602680b484830354054423d872e064a058c44f0161087622280b0843711040584217887a02c2101c43b016107de29080b083cf108405841d18a3202c20e2c54b0b11002e2af800a83871584005418b8ac6002a0b0c46b0015054e2bf800a81ef1b0400540d3a2e6079a037c47d03a1019623e80648013001403740078012040c011819703260e5c06986290c3e03dc005800707520b6c3bc40f78012040c0118161032d034e00481030046065c0c983970db21a8c0f6407782f6016a004c64f0012004c02687390161002600486c1032601dc00082030386040a03bc077010705f405f8cf103d901de03b807b817e07b4099851d156901de00486c10326188c000873f0206065c1cb80110f7a220402ac0f7043d00260c980770016002411b8103031602fc06981df0c461dcc041812323ba00440a9807b184a015423940d380ee077c0cb8397031a0042004c00b032605f426c80d3004600040cb8009017d034e03b81df0016034c0c941c3832e398411e40d382060044026818d01a60de4890407780ee065c02e81a9824604cc0dd8f1b032505861cb88e703d902d611c80110352064c00880b5032e08e410b80a302c102d605a83970cce08020d4c04d1c0a087a0d2cc5b043d066600082bd0476086c0c4418b80221ca40f6417b8162097c30380128087077c0de81b9039608740214167807204ca001c04b00ae000c88340b3816604aa0b2c1a10382058a0b0cdbb002505560838132819708b415540bb83be082c4a0407b88ee114c22d800b0f0601ea05bc1c303ba45a403140ab98c60042011c02306d601ba04ac0cb046e0e3c0b28095015502660b0800a812b02c404a8155013a07e428c865f04361aac05d800b0d8213743c68167013202dc4658c9f02c21bd40d440bb817604ca0aac0c7017e05363e881ec815702ac0cb81eb234e07dc18940cb8c3e02ac065838f029a055405f87d103250556055838f0c3e032c0a680b3013a197c0c581c5026505360e5819703c607ac2b6831302020692065c38f03da032c05981f881c30a3409940db837604ca008c0050022036c0bd8199058210640a640db81c205540a6801102f60e5c1d4800501b60b0209cc4050025038609c801102f605341cb811101c108fe0e08042847b044c10f40138f46004a06bc7a301ad01663d1805883a31e8c0e840af8f4602ba0f3c7a303cd08ee3d1896e83e31e8c0f841098f46042200ec7a3003908763d1821c82a71e8c0a9409b8f46026a007c7a3001d08563d1821483b31e8c0ec42398f46) (ReplayFast.packedGroup 6 0xc8c02288eb0ae6140c188830f08f2224c36982868097005c0098083010e00140254087802e004c00282170491020e085801280db005c018c0310036004c004806d019a04b40e586a311ce021c36d8565007a0904229848080db004c00480db023a239c00280d51bd6048a018c01b02c6036c0d040178026002400b808300da0224008809b03f600c40d988e7008d026e0278de28113049c35180dd0db101b6041801b002e01b40b181a122d20652036c0830026022400480050986239c93780d500d9022600d80cd023a45a426181f48107020c04d82030111026e04d8083002e004c0548611024e03940ca40b38036001411e81968153001400d8123032e1c6c26180be81471914099409b8106005c009809b02ea18440d9409b8106220400840898156004a041c0170026013c10d82170106001407740838986001400d8215046a042200bc0130036005c08b804f042e001400380fd0f8a08140b74059839e0824106806f020a057a00bc01300b2087c00b8011184208143e28881028101fe0048dd10121005e00d8005000e005c03ac0e10259005e1cb8017045a105402c821f001201d409981b701f5005e0028017000d01d600d8de7074501660f381d903f2016400d8419019901a62a3824c8043093493e80888037006c010402f80120124011862d03861b5c2b28219001a11fc120400f81ca003c241402383f603940a840218042008c6bf80a3004635fc1b5802f0a8e123c65d404b83be02ec0b7404983a603940de404781aa371a010c0230036002401085650432024407b807d01e500860258188802b0354097400d82e215b40934009801a001400d80830012011c00a809d015208fc09f401580120c8403483128013002400680490ee6005404e80210226087c317865f03f1008609980130092005409f802102960fdc0068773013a14a466540218092005409f800d05f216f41028dcb026500564f18049001a0be40f2807500420c8400a4075801a0024069801080c70a5c0084049801a006c02480090c9e00340318075041e028a03ac21d0135018e004821f007e0b2a024c0490266372c8d3813e8093003400d8013041605e40b38170801300241b5800c80130034004804880b708cc8d34049819e011c0a88cf103f5011e00d800c80630014119402d843e012c8c9400d805a00340184041845a02ca00bc625026900360238041005a00340238017001a00140d440178022016c316810f0652018c1cb839902761ec45068105065e051433580490c260f4416c8017236a49fc45386670eea1d5436b406f85ca06fc1d640638db2199c3d8405b802204ac00e839707ca01fc33186dd029e114c0a14047827e00140ee800d00c610640be4041801a04b406c80cc801b0014008804100de016c00681df0296250400fc38f00330e5c0ce400d80320034009806f07ee04cc086800700e90066020806f02fa04fc0bc8227033d0036023804100de016c00681df0296250403f83e5029e188c0eb800b0ffe062a006c62d110200341cb86630db2063436e84530cce159400f837e801b00640a38221001901060ee81eb000a08740cb400d8c4618b41c783610b9e20a400683ed06923404020406f80de016c0e5804703d6004431682612242185430b87690cd6114c2b2801f070502de6cf801080df00446cf804680b7001402d806f018e001a037c01100b6011c03780b7017a169409c40bd80b6011c31683ba816f037c008406f802200b410a80dd0292016c0bc8005024a0c3420281270026135c35185a50cdd016e0f5802d008e016c0a382e101ae195a02dc05d002600b40238053802208bc02d4047805a00c60d9802d019e08740a0402d800a01bc023802d017e05340c9402d80de011c05b8031005a0c348d380bd00a605e205ed1a7061a02f48ad8053040d02f60298126816f011c04dc13f02ca0272018c02d0136011c037813f044e00c405b404780de0014023817d017a05e409f8031046102f6023800502fa0004009802d0089011e037802d000a011c0c98397017a130c0ef40bd800e000405e856501810366623813280df00140cb81dd008f00b404d40418aca0362016c005005a065c0ee8213019900b61f68005005a010409f817d006205e409f80f90c3601bc2e74041805a01040238012832b130c0b8416799e2049a0b2ccf103f100b61128167005a0fb4127819502ca33bc0934195800a093c0d48223032900b60168166849f001405f81af02e22a2c3d38013040a360a0b3c225000a05e4031816702f908960028007044a04fc118c41900c508960028007044a08c4054823f8ea607e2118c005000e0c4c00280070c3e08c2112c005000e187c11283130463043c1cb822b845a04d2112c09d005b000401641c183820272111c10f047d04be097800a843b10b409942138cee04ca0e0c1c1025507be0a785650121075e3118b508017062c6cd800a838706bc32f811c832b33c408e4159800a001a06dc0db0755055e1058170828715940e141298626051c04e81eb1b02050204bc011024a088c04b8dba8213004c05f8c33013903e6619801281d706b40f084190281037e306821e817b001c0928001017a004c0c9801104463714531838108a6007a060c1250db6199c0f78010817b08f400d8196815304ac087813e813704340994093819a))) (q (ReplayFast.packedGroup 6 0x5c00681af03ea1a8c00286db017e106411d4031802600ae01e8154805300340148017072e039404e400f802600f4001800e803f000c00981df0176469a00ec0f70119006600b80030026011c02440178006002400b8019072602cc00e80610196007c070802a803f005c00e82fb0012000c00c839300c21304155801f022e1de42648641018900ae001801300221694125814a803f00341cb813c803b0064059801300360854001800d072e00740a54019800a004c004801903da001c47380110472025c6dd821f0c521aac12185f10816249412040198032005c00f8003002600ac0e9803d001a004c0228111024d00ae0048019001a017c0a783e48033005c004801f000a000c00981f90296064c00c88e7028e03546f5401f800a005c006802b003e036c095402b8246001c05a8124803f005c0068003083200c430f822a803b00f40224017800a007400b800d00260494081804f0cb1005e00e800d0006007c00b89410e8a072200bc01300b6004c01e800d0266005c0278659024e07dc058401f8006004c0a3814b045e00f42e0401d8006005c0098007003a04cc00f81f9029608bc0fb803d0161007e003801f001900760068063001a000c0098419029608bc023400d803604cc00980030396033400b803d03ee00340584019811a015c07b400d8026006c00681eb000a065c8d38205009e045c3e281e0801b004c00d816303d6001461981968007003400e80190052000c0414029872e07e2001c019003a000c1cb82470139006600180190432005c00d80cd13e2136c351850a803b003400280290032000c02083ab003a070414d811c8053000c006801b017e048c0cb824703d900660018019003600340018029013a08ec0f581f9038200ca014c01b000600a41cb80508053006c006800300521a8c066811d22d207d2014c04b00fd00761d5806d0381000e014801d000500a60ac8028803b130c00680390082018c100841903f1000e0148009000a001c00184c3001a004c120801108a646ec06b80e10039000e01480090056130c0098005000e000c06a824d09f204041f6801118c60c4c11740418036033409682c303d5000e0158003008500e600d80fc805700ac2b28029002e00242878133000a170c003822d020e0c4c1928d0d03f100ae0068009002e03dc01c802b06c612840598321015900e600d81150389000e261801b0012005c2cd8169054200e433d86830056460c2f68002807300a400481b70b8500ae03884b31e8500a6002800d0036002400b8133005206840928163024e07c40fb83250a12343406481ee805300a4099800d0026082c26186110652013c0534029803604cc0068123032e049405a8038801b0034014802b000a0102015c00d02b100a60068019800a01ea006c01b00a60064190800900260044006809500ee00a2006c0130642005c004800d03f2051c057809d03a2032406a8c73193d00361cb800d186600aa006c3970012035464f83ed00ce049c0068cd080a70164029800901f20044261817502f6220202cc053028e130c00c8013028208bc06b8da880a7016400984c300a501660c88019802e006c0668059026607dc00c4059803607ac18680131b7e058a00cc0c9013d005e00d801700320146066802783c627c455a4017804e014402c801b002e004c00c80cd039601bc0f980f680df006c004816d019607840278047807a02aa00cc06f002e01641c78019008d009e028806f002e01641c78047003618940c8813303fe033435181e703ee1b6c10f8393013e136c2868131004e1a1403c40278012005c20a8121023e232c0428027006e071c27b80f1098603d2042c0170012046418f871101fd014602c801700121594037801b008e05b400980850ae603dc12080cb08a601440f08c55002101461cb8050810b0e3c00d8019019901be0fc806f03ce087a037c059002601bc10280850296004401e87c5045e318a042c017002601bc10280590f8a014e029814080df004c037804680b3004c0238059041601be0e7821702dd017e35186db0aca15cc04840598036011c0048215028e049c028c6a30db615942b980910097053c5f94047808e00140038124808f00140f68013032610540f3821f002221ec14140418986013200bc0050096006c0038017025a03840f540178096001c028861f0082012c00380e10096001c02880170026052c00481f904f2016467d8047040a079c3e2821e80b3193c0fc805907360e64252805f010a039a02fc64f00be04dc05140598d46017c1d483ab0db206d40df84a501150146025801700b20014003806301c205040fc86a300a2035c36c4051802601bc082800907260e641cd8051048604cc0dd8107014a0c94194832f035605dc185820d02d6053c27388eb012203540a9927b24fa069c0c5406d82b60eaa031c11d035a04ac351839700c5016600d812d03d603840ac404b802e004c00d800900da012c02c8087019a04b40f081cb000a065c308820b008e08a43288cfa810f00140398083872e04aa039c133007306ec38780390205016600d821500d9014602f821f07de109c2128058809701b400b801b0026012c0b183990736001400d81a11282058c327812500a200f4051894100be120c047849d00e5012e036801700260024025811d03720014091820b008e) (q (ReplayFast.packedGroup 5 0x11dc02e811b01d60404007862d0652051418983250caa07a40f5812b0cce0a5c1d3803a8027002c003801b002a07ac03a801b002a033400881cb0a06004a00ac00d0012000c00580010c4600540a081f901ae080407b8653007e015200ac00b001a001c00180010c460e5c4f188290059003600d8009001a02040ff8211127e04f414d8240801b0034265800b046e000a006c00b0006003400440138012000c00580f7039900363a782750bfd002e00280030036002400580cd001a072c00981e1001e004462d821f0d4a079c31585a70bc5004e001801b0016003400981ca801b006c00580cd000600340008026801b0044005801b02c6078400480cd0d46065c6d085030aca024412281ea80170054001800d0002002c0d080b70359005600a812501c2051a00ac003001a0004039400d80f6003400480690032002c00680170006186c0048101065208140c780150011005e00c80170022002c351802e802f002c00b81268017003400580090006035400e801f013209744a2800d0032000c0ed804d003600840128023020204a40994023801203440cd8d510045009600680090042007c0bf80688047000c0048d230b0e0902010c009001a035400e8003003e026412e802100161722010c009001a0354099801f004613e412680a1004a0082011c009003e003438381330032006c00181db0016008c0d881d50b3605fc0c082411eda11bc0618273061203a478d81468047007c011819b001213dc001800b001a035400e801f013205ca011c009001a035404c800b0006007400c818501a23db42038037053a094c0fe8182803f0044006800b0012000c06a818b08a602e450d821e80170024001800b1eda04040ed820506520132005c009001a035400c801f0132002a00fc0090006003406a86ed003b01f40354019801200340018401030e006407180ed000600240c3840101c603545ba834b006a058462d81a302b9006600680f70006002400d8391082d005e0fa811d191207ea009c0650011003e0048003007e0692006c003001a07e435185730dae066406b400d8036000c1cb829b03da024c03681db0239000e0148003001a003c93781d2801f003c018400d8066003c00b800d013a00148d380be801b003c009800d000a00ac001801f0295003e00c81170026013c0018205001e072400287c50175003e00980190052013c00b800f004607d40a888e7000a00740ab80be8047003c00980190b7200a4006800501ca120c0fc812703da09fc4a4400d800a00a40098019009e005c006800701ca008c08881f8801f004c00c8205022e013c00b8033001e1f1401140338052) (ReplayFast.packedGroup 0 0x11f4002800b000e006c001800d000216d400480110026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38011 : (runProg 6 (evenMask 217) (s38011,get4 s38011 0) p38011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h68 h76 h79 h84 h91 h93 h100 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38011 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4103,Z7505,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z5277 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,Z6210,Z1755,Z1755⟩,⟨Z2672,(R Z6878 u68 68),Z2672,Z2672⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4450,Z7677,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1088,Z1088⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6460,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),Z7009,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,Z4650,(R Z7828 u116 116),Z440⟩,⟨Z1224,Z5736,Z1224,Z1224⟩,⟨Z2194,(R Z6668 u116 116),Z2194,Z2194⟩,⟨Z3373,(R (R Z7135 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z680,(R Z4865 u76 76),Z680,Z680⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5984 u68 68),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z6780 u68 68),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3665,(R Z7297 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4236,Z7553,(R u65 Z23 65)⟩,⟨(R u84 Z903 84),(R (R Z5336 u93 93) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,Z6268,Z1773,Z1773⟩,⟨(R u126 Z2815 126),Z6895,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4490 u100 100),Z7719,(R u7 Z302 7)⟩,⟨Z1121,(R (R Z5589 u100 100) u107 107),Z1121,Z1121⟩,⟨(R u7 Z1993 7),Z6510,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7046,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z485,(R Z4695 u117 117),Z485,Z485⟩,⟨Z1288,(R Z5784 u117 117),Z1288,Z1288⟩,⟨Z2251,(R Z6720 u68 68),Z2251,Z2251⟩,⟨Z3427,(R Z7168 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4898 u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u91 Z1584 91),(R Z6026 u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6804 u68 68) u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3868,(R Z7354 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4294,Z7612,(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R Z5383 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1826,Z6328,Z1826,Z1826⟩,⟨Z2858,Z6925,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z329 71),Z4544,(R Z7751 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z5648 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2064 104),(R Z6566 u28 28),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7068,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z551,(R Z4773 u76 76),Z551,Z551⟩,⟨(R u91 Z1370 91),Z5829,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z6741 u68 68),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3491,Z7204,Z3491,Z3491⟩⟩,⟨⟨Z774,Z5010,Z774,Z774⟩,⟨Z1649,Z6092,Z1649,Z1649⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6828 u68 68),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4010 u76 76),Z7405,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4403 u93 93),(R Z7646 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z5513 u93 93),Z1032,Z1032⟩,⟨Z1893,(R Z6412 u28 28),Z1893,Z1893⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6972 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z387,(R Z4600 u107 107),(R Z7785 u116 116),Z387⟩,⟨Z1197,(R Z5685 u100 100),Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z6620,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z7101,Z3318,Z3318⟩⟩,⟨⟨Z632,(R (R Z4829 u76 76) u107 107),Z632,Z632⟩,⟨(R u91 Z1392 91),Z5866,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2345 u110 110),(R Z6760 u68 68),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3550,Z7266,Z3550,Z3550⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z5223 u93 93) u100 100),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u65 Z1698 65),Z6148,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z6850 u68 68),Z2632,Z2632⟩,⟨(R Z4044 u76 76),Z7462,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4112,Z7516,(R u1 Z10 1)⟩,⟨Z873,Z5287,Z873,Z873⟩,⟨(R Z1759 u100 100),(R Z6228 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2680,(R (R Z6883 u68 68) u116 116),Z2680,Z2680⟩⟩,⟨⟨Z268,(R Z4456 u117 117),(R Z7693 u28 28),Z268⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5562 u93 93) u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1954 104),Z6470,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2961 121),Z7016,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z453,Z4656,Z7837,Z453⟩,⟨Z1232,Z5745,Z1232,Z1232⟩,⟨Z2209,Z6700,Z2209,Z2209⟩,⟨Z3382,(R Z7143 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z686,(R (R Z4870 u76 76) u107 107),Z686,Z686⟩,⟨(R u126 Z1542 126),(R Z5996 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z6786 u68 68),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3727,Z7303,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4246,Z7571,(R u65 Z27 65)⟩,⟨Z908,(R Z5352 u100 100),Z908,Z908⟩,⟨Z1787,(R Z6286 u116 116),Z1787,Z1787⟩,⟨Z2825,Z6900,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),(R Z4496 u100 100),(R Z7733 u28 28),(R u7 Z308 7)⟩,⟨Z1126,Z5615,Z1126,Z1126⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6528 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7051 u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4702,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5800 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2255,(R Z6725 u68 68),Z2255,Z2255⟩,⟨Z3443,Z7181,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),Z4935,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6040,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),(R Z6811 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3962,(R (R Z7360 u28 28) u116 116),Z3962,Z3962⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4304,Z7619,(R u1 Z45 1)⟩,⟨(R u84 Z998 84),(R Z5388 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1833,Z6348,Z1833,Z1833⟩,⟨(R (R Z2875 u117 117) u127 127),Z6934,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4562,(R (R Z7757 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z5665 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2076 104),Z6578,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3206 126),Z7074,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z559,(R (R Z4780 u76 76) u117 117),Z559,Z559⟩,⟨(R u91 Z1375 91),Z5835,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z6746 u68 68) u116 116),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3503,Z7232,Z3503,Z3503⟩⟩,⟨⟨Z779,Z5031,Z779,Z779⟩,⟨(R Z1657 u128 128),Z6104,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2608 u116 116),(R Z6833 u68 68),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R Z4018 u76 76),Z7428,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4407 u93 93) u117 117),Z7654,(R Z162 u20 20)⟩,⟨Z1046,(R (R Z5522 u93 93) u100 100),Z1046,Z1046⟩,⟨Z1898,Z6422,Z1898,Z1898⟩,⟨(R u57 Z2945 57),(R Z6982 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4612 u107 107),Z7800,(R u1 Z404 1)⟩,⟨(R Z1205 u20 20),(R (R Z5694 u100 100) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6628,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3322,Z7111,Z3322,Z3322⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4838 u76 76) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u91 Z1424 91),(R Z5958 u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2403,(R Z6764 u68 68),Z2403,Z2403⟩,⟨Z3610,Z7274,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),(R Z5233 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z6168,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z6860 u68 68),Z2656,Z2656⟩,⟨(R Z4068 u93 93),Z7470,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4200 u93 93),(R (R Z7529 u28 28) u116 116),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R Z5299 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1763,Z6244,Z1763,Z1763⟩,⟨Z2738,Z6887,Z2738,Z2738⟩⟩,⟨⟨Z287,(R Z4472 u100 100),Z7699,Z287⟩,⟨Z1107,(R (R Z5573 u93 93) u117 117),Z1107,Z1107⟩,⟨(R u104 Z1962 104),(R Z6486 u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7025 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z461,Z4674,(R Z7849 u116 116),Z461⟩,⟨(R u57 Z1245 57),(R Z5756 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2243,(R Z6710 u116 116),Z2243,Z2243⟩,⟨Z3388,Z7152,Z3388,Z3388⟩⟩,⟨⟨Z695,(R (R Z4874 u76 76) u107 107),Z695,Z695⟩,⟨(R Z1547 u93 93),(R Z6004 u68 68),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6791 u68 68) u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3756,Z7325,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4268 u100 100),(R Z7591 u28 28),(R u65 Z31 65)⟩,⟨Z917,(R Z5358 u100 100),Z917,Z917⟩,⟨(R (R Z1813 u100 100) u107 107),Z6304,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2831,Z6910,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z317 7),(R Z4508 u100 100),(R Z7741 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5630,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z6542 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7058 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z493,(R Z4712 u117 117),Z493,Z493⟩,⟨Z1328,(R Z5808 u107 107),Z1328,Z1328⟩,⟨Z2259,(R Z6732 u68 68),Z2259,Z2259⟩,⟨Z3449,(R Z7186 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z758,(R (R Z4967 u93 93) u100 100),Z758,Z758⟩,⟨Z1634,Z6060,Z1634,Z1634⟩,⟨(R u121 Z2548 121),(R Z6818 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z3986 u76 76),Z7370,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4372 u93 93),Z7627,(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5408 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1840 u40 40) u164 164),Z6368,(R (R Z1840 u40 40) u164 164),(R (R Z1840 u40 40) u164 164)⟩,⟨Z2885,Z6940,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z340 7),Z4571,(R Z7765 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R (R Z5673 u100 100) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6596 u116 116),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u63 Z3229 63),Z7079,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z606,(R (R Z4790 u76 76) u107 107),Z606,Z606⟩,⟨(R u91 Z1384 91),(R Z5853 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6750 u68 68),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3519,(R Z7250 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z784,(R Z5047 u117 117),Z784,Z784⟩,⟨(R u1 Z1666 1),Z6124,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R (R Z6840 u28 28) u68 68),Z2613,Z2613⟩,⟨(R Z4026 u76 76),(R Z7445 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4415 u93 93),Z7663,(R Z166 u20 20)⟩,⟨(R Z1072 u117 117),(R Z5534 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1921 u117 117),Z6436,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2949 121),(R Z6993 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4630,(R Z7806 u116 116),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),(R Z5699 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2164,Z6644,Z2164,Z2164⟩,⟨Z3326,Z7122,Z3326,Z3326⟩⟩,⟨⟨Z654,(R (R Z4843 u76 76) u100 100),Z654,Z654⟩,⟨(R u84 Z1431 84),(R Z5968 u68 68),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2412,(R (R Z6769 u28 28) u68 68),Z2412,Z2412⟩,⟨Z3642,Z7280,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z828 1),(R Z5253 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1723,Z6188,Z1723,Z1723⟩,⟨(R Z2662 u116 116),(R Z6865 u68 68),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4082,(R Z7477 u116 116),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4224,Z7546,(R u65 Z19 65)⟩,⟨Z897,Z5305,Z897,Z897⟩,⟨Z1767,Z6260,Z1767,Z1767⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6891 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z295,(R (R Z4480 u100 100) u107 107),(R Z7710 u116 116),Z295⟩,⟨Z1114,(R Z5579 u93 93),Z1114,Z1114⟩,⟨(R Z1975 u110 110),(R Z6496 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3018,Z7037,Z3018,Z3018⟩⟩,⟨⟨Z473,Z4684,Z473,Z473⟩,⟨(R u121 Z1270 121),Z5766,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2247,(R Z6715 u68 68),Z2247,Z2247⟩,⟨Z3415,Z7159,Z3415,Z3415⟩⟩,⟨⟨(R Z703 u110 110),(R Z4891 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u63 Z1562 63),(R Z6016 u68 68),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u104 Z2485 104),(R Z6798 u68 68),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3824,(R Z7343 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z35,(R Z4278 u107 107),Z7599,Z35⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5373 u107 107),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1817 u107 107),Z6318,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2840 63),Z6918,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4530,(R (R Z7746 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5643 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z6554 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7064,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4742 u76 76) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1338,(R Z5819 u117 117),Z1338,Z1338⟩,⟨Z2264,(R Z6737 u68 68),Z2264,Z2264⟩,⟨Z3472,Z7196,Z3472,Z3472⟩⟩,⟨⟨Z769,Z4989,Z769,Z769⟩,⟨Z1640,Z6074,Z1640,Z1640⟩,⟨Z2576,(R Z6823 u68 68),Z2576,Z2576⟩,⟨(R (R Z4002 u76 76) u100 100),Z7384,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4390 u93 93),Z7639,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z5413 u117 117),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1876,(R Z6394 u116 116),Z1876,Z1876⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6955,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4590 u107 107),Z7778,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1177,(R (R Z5677 u100 100) u107 107),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z6606,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7084,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z620,(R Z4797 u76 76),Z620,Z620⟩,⟨(R u91 Z1388 91),(R Z5858 u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2334,(R (R Z6754 u28 28) u68 68),Z2334,Z2334⟩,⟨Z3545,Z7258,Z3545,Z3545⟩⟩,⟨⟨Z804,Z5054,Z804,Z804⟩,⟨(R u65 Z1689 65),Z6136,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R (R Z6845 u28 28) u68 68),Z2623,Z2623⟩,⟨(R (R Z4036 u76 76) u117 117),(R (R Z7451 u28 28) u116 116),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4432,Z7672,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5544 u93 93),Z1076,Z1076⟩,⟨Z1931,Z6446,Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4634 u117 117),(R Z7817 u116 116),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),(R Z5705 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2183 u110 110),Z6652,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3355,(R Z7130 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4847 u76 76) u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1461,(R Z5976 u68 68),Z1461,Z1461⟩,⟨(R u63 Z2418 63),(R Z6775 u68 68),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3649,(R Z7288 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z845 65),Z5263,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z6200,Z1735,Z1735⟩,⟨Z2667,(R Z6870 u68 68),Z2667,Z2667⟩,⟨Z4092,(R Z7486 u116 116),Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4104,Z7506,(R u1 Z5 1)⟩,⟨Z859,(R Z5280 u107 107),Z859,Z859⟩,⟨Z1756,Z6212,Z1756,Z1756⟩,⟨Z2674,(R (R Z6879 u68 68) u116 116),Z2674,Z2674⟩⟩,⟨⟨Z247,Z4451,Z7682,Z247⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5557 u93 93) u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6462,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2958 121),Z7010,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z443,Z4652,Z7829,Z443⟩,⟨(R u84 Z1225 84),Z5741,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2196,Z6672,Z2196,Z2196⟩,⟨Z3375,(R Z7136 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z681,(R Z4866 u76 76),Z681,Z681⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5988 u68 68),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z6782 u68 68),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3666,Z7298,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4240 u117 117),(R Z7555 u116 116),(R u65 Z24 65)⟩,⟨(R u84 Z904 84),(R Z5338 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1777,Z6270,Z1777,Z1777⟩,⟨(R u126 Z2816 126),Z6897,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4492 u100 100),(R Z7721 u116 116),(R u7 Z304 7)⟩,⟨Z1123,(R Z5591 u100 100),Z1123,Z1123⟩,⟨(R u7 Z1995 7),Z6512,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7047,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z486,(R Z4696 u117 117),Z486,Z486⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5786,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2252,(R (R Z6721 u28 28) u68 68),Z2252,Z2252⟩,⟨Z3428,(R Z7170 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4899 u76 76) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z6028 u68 68),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R Z6806 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z3895 u76 76),(R Z7355 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4295,Z7614,(R u1 Z40 1)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5384 u107 107),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1827,Z6340,Z1827,Z1827⟩,⟨(R (R Z2872 u117 117) u127 127),Z6926,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4548,(R (R Z7752 u28 28) u116 116),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5650,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2070 104),(R Z6568 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3197 126),Z7070,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z553,(R Z4774 u76 76),Z553,Z553⟩,⟨(R u91 Z1372 91),Z5830,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6742 u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3498,Z7220,Z3498,Z3498⟩⟩,⟨⟨Z776,Z5019,Z776,Z776⟩,⟨(R Z1654 u128 128),(R Z6094 u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2596,(R (R Z6829 u28 28) u68 68),Z2596,Z2596⟩,⟨(R Z4012 u76 76),Z7416,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4404 u93 93),(R Z7648 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1034,(R (R Z5517 u93 93) u117 117),Z1034,Z1034⟩,⟨Z1894,Z6416,Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z6976,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4602 u107 107),Z7791,(R u1 Z389 1)⟩,⟨Z1198,(R (R Z5689 u100 100) u117 117),Z1198,Z1198⟩,⟨(R u121 Z2126 121),(R Z6622 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z7105 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4830 u76 76),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u91 Z1393 91),(R Z5869 u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2346 u110 110),(R Z6761 u68 68),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3606,Z7269,Z3606,Z3606⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5227 u93 93),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u65 Z1700 65),Z6160,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u179 179),(R Z6856 u68 68),(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨Z4056,Z7465,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4114,Z7518,(R u1 Z12 1)⟩,⟨Z882,Z5290,Z882,Z882⟩,⟨(R Z1760 u100 100),Z6232,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2683,Z6884,Z2683,Z2683⟩⟩,⟨⟨Z269,Z4460,(R Z7694 u28 28),Z269⟩,⟨Z1103,(R Z5563 u93 93),Z1103,Z1103⟩,⟨Z1956,Z6472,Z1956,Z1956⟩,⟨(R u121 Z2962 121),Z7018,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z454,Z4664,(R Z7838 u116 116),Z454⟩,⟨Z1235,(R Z5748 u117 117),Z1235,Z1235⟩,⟨(R Z2210 u171 171),(R Z6702 u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3384,Z7145,Z3384,Z3384⟩⟩,⟨⟨Z689,(R (R Z4871 u76 76) u107 107),Z689,Z689⟩,⟨(R u126 Z1544 126),(R Z5998 u68 68),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2454,(R Z6787 u68 68),Z2454,Z2454⟩,⟨Z3729,(R Z7305 u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4248,Z7572,(R u65 Z28 65)⟩,⟨Z909,(R Z5353 u100 100),Z909,Z909⟩,⟨Z1788,(R Z6288 u116 116),Z1788,Z1788⟩,⟨Z2826,Z6903,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4500 u100 100) u117 117),(R Z7735 u28 28),(R u7 Z314 7)⟩,⟨Z1127,(R Z5618 u107 107),Z1127,Z1127⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6532,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7053,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4703,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1322,(R Z5802 u107 107),Z1322,Z1322⟩,⟨Z2256,(R Z6727 u68 68),Z2256,Z2256⟩,⟨Z3445,Z7182,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),(R Z4938 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6044,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),(R Z6812 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z3974 u76 76),Z7364,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4306,Z7620,(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),Z5395,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1834,Z6352,Z1834,Z1834⟩,⟨(R Z2876 u127 127),(R Z6936 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4566,(R Z7758 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R (R Z5668 u100 100) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R Z2077 u100 100) 104),Z6580,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u126 Z3208 126),Z7075,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z561,(R Z4781 u76 76),Z561,Z561⟩,⟨(R u91 Z1377 91),Z5845,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2295,(R Z6747 u68 68),Z2295,Z2295⟩,⟨Z3505,Z7242,Z3505,Z3505⟩⟩,⟨⟨Z780,Z5034,Z780,Z780⟩,⟨(R Z1658 u128 128),Z6108,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2610 u116 116),(R Z6835 u68 68),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R Z4020 u76 76),Z7437,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4408 u93 93) u117 117),(R Z7658 u116 116),Z163⟩,⟨Z1047,(R (R Z5525 u93 93) u100 100),Z1047,Z1047⟩,⟨Z1902,Z6424,Z1902,Z1902⟩,⟨(R u57 Z2946 57),Z6986,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4614 u107 107),(R Z7801 u116 116),(R u1 Z405 1)⟩,⟨Z1206,(R Z5695 u100 100),Z1206,Z1206⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6632,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3323,Z7112,Z3323,Z3323⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4839 u76 76) u100 100),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5960 u68 68),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u63 Z2404 63),(R Z6765 u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3611,Z7275,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z823 1),(R Z5243 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z6172,Z1706,Z1706⟩,⟨Z2658,(R (R Z6861 u68 68) u116 116),Z2658,Z2658⟩,⟨Z4072,(R Z7472 u116 116),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4204,(R Z7530 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),Z5301,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1764 u100 100),Z6248,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6888,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z288,(R Z4474 u100 100),(R Z7703 u116 116),Z288⟩,⟨Z1108,(R Z5575 u93 93),Z1108,Z1108⟩,⟨(R u104 Z1963 104),(R Z6488 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7031,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z462,Z4675,Z7850,Z462⟩,⟨(R u57 Z1253 57),(R (R Z5757 u107 107) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2244,(R Z6712 u116 116),Z2244,Z2244⟩,⟨Z3390,Z7154,Z3390,Z3390⟩⟩,⟨⟨(R Z700 u110 110),(R Z4876 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1553,(R Z6006 u68 68),Z1553,Z1553⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6794 u68 68),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3800,Z7326,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4272,(R Z7593 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5360 u100 100),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1814 u100 100),Z6308,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2833 63),Z6911,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4514,(R Z7742 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5636,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z6544 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7059,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4716 u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1331,(R Z5809 u107 107),Z1331,Z1331⟩,⟨Z2260,(R Z6733 u68 68),Z2260,Z2260⟩,⟨Z3469,(R Z7192 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z759,(R Z4977 u93 93),Z759,Z759⟩,⟨Z1635,(R Z6062 u28 28),Z1635,Z1635⟩,⟨(R Z2556 u117 117),(R (R Z6819 u28 28) u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R Z3988 u76 76),Z7377,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4376 u93 93) u100 100),(R Z7628 u116 116),(R u65 Z70 65)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5409,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1871,Z6370,Z1871,Z1871⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6942,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4576 u117 117),(R (R Z7768 u28 28) u116 116),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R (R Z5674 u100 100) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6600,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u63 Z3230 63),(R Z7080 u116 116),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z609,(R Z4794 u76 76),Z609,Z609⟩,⟨(R u91 Z1385 91),Z5854,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6751 u68 68),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3521,(R Z7251 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z798,Z5048,Z798,Z798⟩,⟨(R u1 Z1672 1),Z6128,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,(R (R Z6841 u28 28) u68 68),Z2619,Z2619⟩,⟨(R Z4028 u76 76),(R Z7446 u28 28),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4416 u93 93),Z7667,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5538 u93 93) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1922 u117 117),Z6440,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2950 121),(R Z6994 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4631,Z7812,(R u65 Z422 65)⟩,⟨Z1212,(R Z5700 u100 100),Z1212,Z1212⟩,⟨Z2166,(R Z6646 u116 116),Z2166,Z2166⟩,⟨Z3351,(R Z7126 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z657,(R (R Z4844 u76 76) u100 100),Z657,Z657⟩,⟨Z1433,(R Z5970 u68 68),Z1433,Z1433⟩,⟨(R u63 Z2413 63),(R Z6770 u68 68),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3644,(R Z7281 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z830 1),(R Z5256 u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1724,Z6192,Z1724,Z1724⟩,⟨(R Z2663 u116 116),(R Z6866 u68 68),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4084,Z7478,Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4228,Z7548,(R u65 Z20 65)⟩,⟨Z899,(R Z5307 u117 117),Z899,Z899⟩,⟨Z1768,Z6262,Z1768,Z1768⟩,⟨(R u126 Z2809 126),Z6892,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z296,(R Z4484 u100 100),Z7712,Z296⟩,⟨Z1116,(R (R Z5581 u93 93) u117 117),Z1116,Z1116⟩,⟨Z1977,Z6500,Z1977,Z1977⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7038,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z476,Z4685,Z476,Z476⟩,⟨(R u121 Z1271 121),Z5772,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,(R Z6716 u68 68),Z2248,Z2248⟩,⟨Z3422,Z7160,Z3422,Z3422⟩⟩,⟨⟨(R Z704 u110 110),(R Z4892 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u63 Z1563 63),(R Z6020 u68 68),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2487,(R Z6799 u68 68),Z2487,Z2487⟩,⟨Z3825,Z7347,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4284,Z7605,(R u1 Z36 1)⟩,⟨(R Z943 u27 27),Z5375,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1820,Z6322,Z1820,Z1820⟩,⟨(R u63 Z2842 63),Z6920,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4535,(R Z7747 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z5644,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z6556 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7065,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z547,(R Z4743 u76 76),Z547,Z547⟩,⟨Z1339,Z5821,Z1339,Z1339⟩,⟨Z2268,(R (R Z6738 u28 28) u68 68),Z2268,Z2268⟩,⟨Z3473,Z7198,Z3473,Z3473⟩⟩,⟨⟨Z770,(R (R Z4993 u100 100) u107 107),Z770,Z770⟩,⟨Z1643,Z6076,Z1643,Z1643⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6825 u68 68),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4004 u76 76) u100 100),Z7392,(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4392 u93 93),(R Z7641 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z5415,Z1023,Z1023⟩,⟨Z1879,Z6400,Z1879,Z1879⟩,⟨(R u104 Z2907 104),(R Z6957 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4594 u107 107),(R Z7780 u116 116),(R u71 Z368 71)⟩,⟨Z1182,(R (R Z5678 u100 100) u107 107),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6608,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7086,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z621,(R (R (R Z4817 u76 76) u93 93) u107 107),Z621,Z621⟩,⟨(R u91 Z1389 91),Z5860,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2336,(R Z6756 u68 68),Z2336,Z2336⟩,⟨Z3546,Z7259,Z3546,Z3546⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5196 u100 100),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u65 Z1692 65),Z6138,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,(R (R (R Z6846 u28 28) u68 68) u116 116),Z2629,Z2629⟩,⟨(R Z4038 u76 76),Z7455,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4434 u107 107),Z7674,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z5549 u93 93),Z1077,Z1077⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6448,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2954 121),(R Z7000 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4636 u117 117),Z7819,(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),Z5715,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2185 u110 110),Z6660,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3357,(R Z7131 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4857 u76 76),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1464,(R Z5978 u68 68),Z1464,Z1464⟩,⟨(R u63 Z2420 63),(R Z6776 u68 68),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3651,(R Z7290 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,Z6202,Z1743,Z1743⟩,⟨Z2668,(R Z6871 u68 68),Z2668,Z2668⟩,⟨Z4098,Z7494,Z4098,Z4098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4108 u117 117),Z7508,(R u1 Z6 1)⟩,⟨Z864,(R Z5283 u107 107),Z864,Z864⟩,⟨Z1757,Z6224,Z1757,Z1757⟩,⟨Z2677,(R Z6880 u68 68),Z2677,Z2677⟩⟩,⟨⟨Z262,Z4452,(R Z7687 u116 116),Z262⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5560 u93 93),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1951 104),Z6464,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2959 121),Z7012,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z446,Z4654,(R Z7830 u116 116),Z446⟩,⟨(R u84 Z1226 84),(R Z5743 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2198,Z6692,Z2198,Z2198⟩,⟨Z3376,Z7138,Z3376,Z3376⟩⟩,⟨⟨Z683,(R (R Z4868 u76 76) u107 107),Z683,Z683⟩,⟨(R u126 Z1539 126),(R (R Z5990 u28 28) u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z6783 u28 28) u68 68),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3668,Z7300,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4244,(R Z7562 u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),(R Z5348 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1779,Z6272,Z1779,Z1779⟩,⟨(R u126 Z2818 126),Z6898,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4494 u100 100),Z7727,(R u7 Z305 7)⟩,⟨Z1124,(R Z5596 u100 100),Z1124,Z1124⟩,⟨(R u7 Z1996 7),Z6524,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z7049,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z487 u76 76),Z4699,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5792 u107 107) u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2253,(R Z6723 u68 68),Z2253,Z2253⟩,⟨Z3430,(R Z7172 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),(R Z4901 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z6030,Z1606,Z1606⟩,⟨(R u57 Z2512 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3907,(R Z7356 u28 28),Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4296,(R Z7616 u116 116),(R u1 Z41 1)⟩,⟨(R u91 Z958 91),(R (R Z5386 u107 107) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1828,(R Z6342 u116 116),Z1828,Z1828⟩,⟨(R (R Z2873 u117 117) u127 127),Z6928,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4554 u107 107),(R Z7753 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1158 71),(R Z5661 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2071 104),Z6572,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3199 126),(R Z7072 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z555,(R Z4777 u76 76),Z555,Z555⟩,⟨(R u91 Z1373 91),(R Z5832 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6744 u68 68),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3500,Z7221,Z3500,Z3500⟩⟩,⟨⟨Z777,(R Z5021 u107 107),Z777,Z777⟩,⟨(R Z1655 u128 128),(R Z6096 u116 116),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2605,(R Z6831 u68 68),Z2605,Z2605⟩,⟨(R (R Z4014 u76 76) u107 107),Z7417,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4405 u93 93) u117 117),(R (R Z7650 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R Z5519 u93 93),Z1041,Z1041⟩,⟨Z1895,Z6418,Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z6978,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4603 u107 107),Z7797,(R u1 Z392 1)⟩,⟨Z1202,(R Z5691 u100 100),Z1202,Z1202⟩,⟨(R u121 Z2128 121),(R Z6624 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,Z7107,Z3320,Z3320⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4834 u76 76) u117 117),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u91 Z1421 91),(R Z5954 u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,(R (R Z6762 u68 68) u116 116),Z2401,Z2401⟩,⟨Z3608,(R Z7270 u116 116),Z3608,Z3608⟩⟩,⟨⟨Z811,(R Z5230 u93 93),Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z6162 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R Z6857 u68 68),Z2651,Z2651⟩,⟨Z4058,(R Z7466 u116 116),Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4116,(R Z7520 u116 116),(R u1 Z13 1)⟩,⟨Z884,Z5293,Z884,Z884⟩,⟨(R Z1761 u100 100),Z6236,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2692 u20 20),Z6885,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z270,Z4464,(R (R Z7695 u28 28) u116 116),Z270⟩,⟨Z1104,(R Z5564 u93 93),Z1104,Z1104⟩,⟨Z1957,Z6480,Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z7020 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z456,Z4666,(R Z7840 u116 116),Z456⟩,⟨(R u57 Z1242 57),Z5750,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u171 171),(R Z6704 u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3385,Z7146,Z3385,Z3385⟩⟩,⟨⟨Z690,(R (R (R Z4872 u76 76) u107 107) u117 117),Z690,Z690⟩,⟨(R u126 Z1545 126),(R Z6000 u68 68),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2461,(R Z6789 u68 68),Z2461,Z2461⟩,⟨Z3750,Z7313,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4260 u93 93),Z7577,(R u65 Z29 65)⟩,⟨Z910,(R (R Z5354 u100 100) u107 107),Z910,Z910⟩,⟨Z1791,Z6292,Z1791,Z1791⟩,⟨(R u63 Z2827 63),Z6905,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4504 u100 100),(R Z7737 u28 28),(R u7 Z315 7)⟩,⟨Z1128,(R Z5623 u107 107),Z1128,Z1128⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6536 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3071,Z7054,Z3071,Z3071⟩⟩,⟨⟨Z491,Z4704,Z491,Z491⟩,⟨Z1325,(R Z5804 u107 107),Z1325,Z1325⟩,⟨Z2257,(R (R Z6729 u68 68) u116 116),Z2257,Z2257⟩,⟨Z3446,Z7184,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),Z4944,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6052,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R Z6814 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z3976 u76 76),Z7366,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4307,(R Z7621 u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),Z5401,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1838,Z6360,Z1838,Z1838⟩,⟨(R (R Z2877 u117 117) u127 127),Z6937,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4568,(R Z7763 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5670 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6592,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7076,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z564,(R Z4782 u76 76),Z564,Z564⟩,⟨(R u91 Z1378 91),(R Z5848 u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2310,(R Z6748 u68 68),Z2310,Z2310⟩,⟨Z3506,(R Z7248 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z782,Z5040,Z782,Z782⟩,⟨Z1659,Z6112,Z1659,Z1659⟩,⟨Z2611,(R (R Z6837 u68 68) u116 116),Z2611,Z2611⟩,⟨(R Z4022 u76 76),Z7438,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4412 u93 93),Z7660,(R Z164 u20 20)⟩,⟨Z1049,(R (R Z5529 u93 93) u100 100),Z1049,Z1049⟩,⟨Z1919,Z6426,Z1919,Z1919⟩,⟨(R u57 Z2947 57),Z6988,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4616 u107 107),Z7802,(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),(R Z5696 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6638,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3324,(R Z7116 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z652,(R (R (R Z4840 u76 76) u100 100) u107 107),Z652,Z652⟩,⟨(R u91 Z1427 91),(R Z5962 u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u63 Z2407 63),(R Z6767 u68 68),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3613,(R Z7276 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z825 1),Z5245,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,Z6176,Z1712,Z1712⟩,⟨(R Z2660 u116 116),(R Z6862 u68 68),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4076 u100 100),Z7475,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4208 u100 100),Z7533,(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R Z5303 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,Z6252,Z1765,Z1765⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6889,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z293,(R Z4476 u100 100),Z7705,Z293⟩,⟨Z1110,(R (R Z5577 u93 93) u117 117),Z1110,Z1110⟩,⟨(R u104 Z1966 104),Z6492,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7032 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z465,Z4676,(R Z7851 u116 116),Z465⟩,⟨(R u57 Z1254 57),(R Z5758 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2245,(R Z6713 u68 68),Z2245,Z2245⟩,⟨Z3412,Z7155,Z3412,Z3412⟩⟩,⟨⟨(R Z701 u110 110),(R Z4881 u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1556,(R Z6008 u68 68),Z1556,Z1556⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),(R Z6795 u68 68),(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,⟨Z3821,Z7336,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4274,(R (R Z7595 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R Z5361 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6312 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u63 Z2836 63),(R Z6915 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4518 u107 107),(R Z7744 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5639 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z6546 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7061,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z515,Z4724,Z515,Z515⟩,⟨Z1336,(R (R Z5812 u107 107) u117 117),Z1336,Z1336⟩,⟨Z2261,(R Z6735 u68 68),Z2261,Z2261⟩,⟨Z3470,Z7194,Z3470,Z3470⟩⟩,⟨⟨Z761,(R Z4979 u100 100),Z761,Z761⟩,⟨Z1637,(R Z6064 u28 28),Z1637,Z1637⟩,⟨Z2560,(R Z6821 u68 68),Z2560,Z2560⟩,⟨(R (R Z3996 u76 76) u93 93),Z7379,(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4380 u93 93),(R Z7633 u28 28),(R u65 Z71 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5410,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1873,Z6380,Z1873,Z1873⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6944 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z362 71),Z4580,Z7770,(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R (R Z5675 u100 100) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6602,Z2083,Z2083⟩,⟨(R u63 Z3231 63),Z7081,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z615,(R (R Z4795 u76 76) u117 117),Z615,Z615⟩,⟨(R u91 Z1386 91),Z5855,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6752 u68 68),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3522,(R Z7253 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z799,Z5049,Z799,Z799⟩,⟨(R u1 Z1677 1),(R Z6130 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2620,(R (R Z6842 u28 28) u68 68),Z2620,Z2620⟩,⟨(R Z4030 u76 76),(R Z7447 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4424 u100 100),Z7669,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5540 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1923 u117 117),(R Z6442 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2951 121),(R Z6995 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4632,(R Z7813 u116 116),(R u65 Z424 65)⟩,⟨(R u84 Z1213 84),(R (R Z5702 u100 100) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2171,(R Z6648 u116 116),Z2171,Z2171⟩,⟨Z3352,(R Z7128 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z663,(R (R (R Z4845 u76 76) u100 100) u117 117),Z663,Z663⟩,⟨(R u84 Z1435 84),(R Z5972 u68 68),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u63 Z2415 63),(R Z6772 u68 68),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3645,Z7282,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z840 65),(R Z5259 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,(R Z6194 u28 28),Z1726,Z1726⟩,⟨(R Z2664 u116 116),(R (R Z6867 u68 68) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4086 u107 107),Z7483,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4234,Z7549,(R u65 Z21 65)⟩,⟨(R u84 Z901 84),(R Z5308 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1770,Z6264,Z1770,Z1770⟩,⟨(R u126 Z2812 126),Z6893,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z297,(R Z4486 u100 100),Z7714,Z297⟩,⟨Z1118,(R (R Z5582 u93 93) u117 117),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6504,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z7040,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z483,Z4686,Z483,Z483⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5777,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2249,(R Z6717 u68 68),Z2249,Z2249⟩,⟨Z3424,(R Z7161 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),(R Z4895 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1568 63),(R (R Z6022 u68 68) u116 116),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u104 Z2489 104),(R Z6800 u68 68),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3854,Z7349,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4288,Z7606,(R u1 Z37 1)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5379,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1821,Z6324,Z1821,Z1821⟩,⟨Z2848,(R Z6922 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),Z4536,(R Z7748 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),Z5645,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2058 104),(R Z6560 u28 28),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z3120 u128 128),(R Z7066 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z548,(R Z4749 u76 76),Z548,Z548⟩,⟨Z1340,Z5826,Z1340,Z1340⟩,⟨Z2280,(R Z6739 u68 68),Z2280,Z2280⟩,⟨Z3488,(R Z7200 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z771,(R Z4994 u100 100),Z771,Z771⟩,⟨Z1644,Z6080,Z1644,Z1644⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6826 u68 68),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z4006 u76 76),(R Z7393 u116 116),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4396 u93 93),Z7642,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1024,(R (R Z5509 u93 93) u100 100),Z1024,Z1024⟩,⟨Z1885,Z6404,Z1885,Z1885⟩,⟨(R u104 Z2914 104),Z6959,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4596 u107 107),Z7783,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1184,(R Z5680 u100 100),Z1184,Z1184⟩,⟨(R u121 Z2115 121),Z6614,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7089,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z623,(R (R (R Z4822 u76 76) u93 93) u117 117),Z623,Z623⟩,⟨(R u91 Z1390 91),(R Z5863 u117 117),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2342 u110 110),(R Z6757 u68 68),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3547,Z7262,Z3547,Z3547⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5206,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u65 Z1694 65),Z6144,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2630,(R (R Z6847 u28 28) u68 68),Z2630,Z2630⟩,⟨(R Z4040 u76 76),(R Z7459 u116 116),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4440,Z7675,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z5551 u93 93) u107 107),Z1079,Z1079⟩,⟨(R (R (R Z1946 u40 40) u46 46) u166 166),Z6452,(R (R (R Z1946 u40 40) u46 46) u166 166),(R (R (R Z1946 u40 40) u46 46) u166 166)⟩,⟨(R u121 Z2955 121),Z7003,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4640,(R Z7821 u116 116),(R u65 Z431 65)⟩,⟨Z1222,(R Z5723 u107 107),Z1222,Z1222⟩,⟨(R Z2187 u110 110),Z6664,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3359,(R Z7133 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4859 u76 76) u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5980 u68 68),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2423,(R (R Z6777 u68 68) u116 116),Z2423,Z2423⟩,⟨Z3661,Z7293,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),Z5270,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z6206,Z1744,Z1744⟩,⟨Z2669,(R (R Z6872 u68 68) u116 116),Z2669,Z2669⟩,⟨Z4100,Z7495,Z4100,Z4100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4110,(R Z7510 u116 116),(R u1 Z7 1)⟩,⟨Z869,Z5285,Z869,Z869⟩,⟨Z1758,(R Z6226 u116 116),Z1758,Z1758⟩,⟨Z2678,(R (R Z6881 u68 68) u116 116),Z2678,Z2678⟩⟩,⟨⟨Z267,(R Z4455 u117 117),(R Z7691 u28 28),Z267⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5561 u93 93),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1953 104),Z6468,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2960 121),(R Z7014 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z452,Z4655,(R Z7832 u116 116),Z452⟩,⟨(R u84 Z1227 84),Z5744,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2207,(R Z6694 u116 116),Z2207,Z2207⟩,⟨Z3378,Z7139,Z3378,Z3378⟩⟩,⟨⟨Z684,(R (R Z4869 u76 76) u107 107),Z684,Z684⟩,⟨(R u126 Z1541 126),(R (R Z5992 u28 28) u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),(R Z6785 u68 68),(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3670,Z7301,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4245,(R Z7566 u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),Z5350,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1782,Z6284,Z1782,Z1782⟩,⟨(R Z2821 u117 117),(R Z6899 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4495 u100 100),(R Z7728 u116 116),(R u7 Z306 7)⟩,⟨Z1125,Z5606,Z1125,Z1125⟩,⟨(R u7 Z1997 7),(R Z6526 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z7050,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4700,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5794 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2254,(R Z6724 u68 68),Z2254,Z2254⟩,⟨Z3441,Z7179,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),Z4932,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,Z6032,Z1614,Z1614⟩,⟨(R u57 Z2518 57),(R Z6810 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3955,(R Z7358 u28 28),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4300 u117 117),Z7617,(R u1 Z42 1)⟩,⟨(R u84 Z997 84),(R Z5387 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1832,(R Z6344 u116 116),Z1832,Z1832⟩,⟨(R Z2874 u117 117),Z6932,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z334,Z4558,(R Z7755 u28 28),Z334⟩,⟨(R u71 Z1161 71),(R (R Z5663 u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2072 104),Z6576,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3204 126),Z7073,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z557,(R Z4779 u76 76),Z557,Z557⟩,⟨(R u91 Z1374 91),(R Z5833 u117 117),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z6745 u68 68),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3501,Z7227,Z3501,Z3501⟩⟩,⟨⟨Z778,(R Z5027 u107 107),Z778,Z778⟩,⟨(R Z1656 u128 128),Z6100,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2607 u116 116),(R Z6832 u68 68),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R (R Z4016 u76 76) u107 107),Z7427,(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4406 u93 93) u117 117),(R Z7651 u28 28),Z152⟩,⟨Z1044,(R (R Z5521 u93 93) u100 100),Z1044,Z1044⟩,⟨Z1897,Z6420,Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z6980 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4610 u107 107),Z7799,(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),(R Z5693 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,Z6626,Z2136,Z2136⟩,⟨Z3321,(R Z7108 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4836 u76 76),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5956 u68 68),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2402,(R Z6763 u68 68),Z2402,Z2402⟩,⟨Z3609,Z7272,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5231 u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z6164 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z6859 u68 68),Z2655,Z2655⟩,⟨Z4060,Z7468,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4192,(R Z7525 u28 28),(R u1 Z14 1)⟩,⟨(R Z885 u20 20),Z5296,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1762 u100 100),Z6240,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2735,Z6886,Z2735,Z2735⟩⟩,⟨⟨Z271,(R Z4470 u100 100),(R Z7696 u28 28),Z271⟩,⟨Z1105,(R Z5570 u93 93),Z1105,Z1105⟩,⟨Z1960,Z6484,Z1960,Z1960⟩,⟨(R u121 Z2964 121),Z7023,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z459,Z4668,Z7841,Z459⟩,⟨(R u57 Z1244 57),(R Z5754 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,Z6708,Z2242,Z2242⟩,⟨Z3386,(R Z7150 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z692,(R (R Z4873 u76 76) u107 107),Z692,Z692⟩,⟨(R u126 Z1546 126),(R Z6002 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6790 u68 68),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3754,Z7314,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4264,Z7582,(R u65 Z30 65)⟩,⟨Z915,(R Z5356 u100 100),Z915,Z915⟩,⟨Z1803,Z6300,Z1803,Z1803⟩,⟨(R u63 Z2830 63),Z6906,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4506 u100 100),(R (R Z7739 u28 28) u116 116),(R u7 Z316 7)⟩,⟨Z1129,(R Z5628 u117 117),Z1129,Z1129⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6538 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7056,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4709 u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1326,(R Z5805 u107 107),Z1326,Z1326⟩,⟨Z2258,(R Z6731 u68 68),Z2258,Z2258⟩,⟨Z3447,Z7185,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),Z4950,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1633,Z6056,Z1633,Z1633⟩,⟨(R u121 Z2547 121),(R (R Z6816 u68 68) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z3984 u76 76),Z7367,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4308,Z7622,(R u65 Z68 65)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5406,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R (R Z1839 u40 40) u164 164),(R Z6364 u28 28),(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,⟨Z2878,Z6939,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z339 7),Z4570,(R (R Z7764 u28 28) u116 116),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R (R Z5672 u100 100) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z6594 u116 116),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u63 Z3228 63),Z7078,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z599,(R (R Z4787 u76 76) u100 100),Z599,Z599⟩,⟨(R u91 Z1379 91),Z5850,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2313,(R Z6749 u68 68),Z2313,Z2313⟩,⟨Z3517,(R Z7249 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z783,Z5045,Z783,Z783⟩,⟨(R u1 Z1663 1),Z6120,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u116 116),(R (R Z6839 u28 28) u68 68),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z4024 u76 76),(R Z7444 u28 28),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4413 u93 93),Z7661,(R Z165 u20 20)⟩,⟨(R Z1070 u93 93),(R (R Z5530 u93 93) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1920 u117 117),Z6428,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6990 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z418 65),Z4628,Z7804,(R u65 Z418 65)⟩,⟨(R Z1208 u20 20),(R (R Z5698 u100 100) u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6640,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3325,(R Z7118 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z653,(R (R Z4842 u76 76) u100 100),Z653,Z653⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5964 u68 68),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u63 Z2411 63),(R Z6768 u68 68),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3641,Z7279,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z827 1),(R Z5247 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1713,Z6184,Z1713,Z1713⟩,⟨(R Z2661 u116 116),(R Z6863 u68 68),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4080,Z7476,Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4218 u107 107),Z7540,(R u1 Z18 1)⟩,⟨(R u84 Z894 84),Z5304,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1766,(R Z6256 u28 28),Z1766,Z1766⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6890,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z294,(R (R Z4478 u100 100) u107 107),Z7706,Z294⟩,⟨Z1112,(R Z5578 u93 93),Z1112,Z1112⟩,⟨Z1969,(R Z6494 u28 28),Z1969,Z1969⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7036 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z472,(R Z4680 u117 117),Z472,Z472⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5759 u107 107),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2246,(R Z6714 u68 68),Z2246,Z2246⟩,⟨Z3413,(R Z7156 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R Z702 u110 110),(R Z4887 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u63 Z1557 63),(R Z6014 u68 68),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z6796 u28 28) u68 68),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3823,Z7337,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4276,(R Z7596 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5371,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6316,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u63 Z2839 63),Z6917,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4524,(R Z7745 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z5641,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z6548 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3107,Z7062,Z3107,Z3107⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4739 u76 76) u100 100),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1337,(R Z5814 u107 107),Z1337,Z1337⟩,⟨Z2262,(R Z6736 u68 68),Z2262,Z2262⟩,⟨Z3471,Z7195,Z3471,Z3471⟩⟩,⟨⟨Z762,(R Z4982 u107 107),Z762,Z762⟩,⟨Z1638,Z6068,Z1638,Z1638⟩,⟨Z2570,(R Z6822 u68 68),Z2570,Z2570⟩,⟨(R Z4000 u76 76),(R Z7381 u116 116),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R Z4384 u93 93),Z7637,Z88⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z5412 u117 117),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1874,Z6392,Z1874,Z1874⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6953,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z363 71),Z4584,Z7776,(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z6604,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7083,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z618,(R Z4796 u76 76),Z618,Z618⟩,⟨(R u91 Z1387 91),(R Z5857 u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6753 u68 68),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3524,(R (R Z7255 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z800,(R Z5052 u117 117),Z800,Z800⟩,⟨(R u1 Z1678 1),(R Z6132 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2622,(R (R Z6844 u28 28) u68 68),Z2622,Z2622⟩,⟨(R Z4031 u76 76),(R Z7449 u28 28),(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4428,(R Z7671 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5542 u93 93) u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1924,(R Z6444 u116 116),Z1924,Z1924⟩,⟨(R u121 Z2952 121),(R Z6997 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4633 u117 117),(R Z7815 u116 116),(R u65 Z427 65)⟩,⟨(R u84 Z1215 84),(R (R Z5703 u100 100) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2177,Z6650,Z2177,Z2177⟩,⟨Z3353,(R Z7129 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4846 u76 76) u100 100),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),(R Z5974 u68 68),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 Z2417 63),(R Z6773 u68 68),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3647,Z7287,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z843 65),Z5262,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R Z6196 u28 28),Z1729,Z1729⟩,⟨Z2665,(R Z6868 u68 68),Z2665,Z2665⟩,⟨(R Z4088 u107 107),(R Z7484 u116 116),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4235,(R Z7550 u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),Z5310,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1771,Z6266,Z1771,Z1771⟩,⟨(R u126 Z2813 126),Z6894,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z298,(R Z4488 u100 100),(R Z7716 u116 116),Z298⟩,⟨Z1119,(R Z5584 u93 93),Z1119,Z1119⟩,⟨(R u7 Z1992 7),Z6508,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),(R Z7043 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,Z4688,Z484,Z484⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5781,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2250,(R Z6719 u68 68),Z2250,Z2250⟩,⟨Z3425,Z7162,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),(R Z4896 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u27 27),(R (R Z6024 u68 68) u116 116),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u104 Z2498 104),(R Z6802 u68 68),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3866,(R Z7353 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4292,(R Z7610 u116 116),(R u1 Z38 1)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5380,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1822,Z6326,Z1822,Z1822⟩,⟨Z2857,Z6923,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z328 71),(R Z4540 u117 117),(R Z7750 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R Z5647 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2059 104),(R (R Z6562 u28 28) u116 116),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7067,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z550,(R (R Z4772 u76 76) u100 100),Z550,Z550⟩,⟨(R u91 Z1368 91),(R Z5828 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6740 u68 68),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3489,Z7203,Z3489,Z3489⟩⟩,⟨⟨Z772,(R Z5000 u100 100),Z772,Z772⟩,⟨Z1646,Z6088,Z1646,Z1646⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z6827 u68 68) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4008 u76 76),Z7404,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4400 u93 93),(R Z7645 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,(R Z5510 u93 93),Z1025,Z1025⟩,⟨Z1888,Z6408,Z1888,Z1888⟩,⟨(R u104 Z2920 104),Z6965,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4598 u107 107),Z7784,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1196,(R Z5682 u100 100),Z1196,Z1196⟩,⟨(R u121 Z2117 121),Z6616,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,Z7100,Z3317,Z3317⟩⟩,⟨⟨Z625,(R (R Z4824 u76 76) u93 93),Z625,Z625⟩,⟨(R u91 Z1391 91),(R Z5864 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2344 u110 110),(R Z6758 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3548,Z7265,Z3548,Z3548⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5222 u93 93),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u65 Z1695 65),Z6146,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2631,(R Z6849 u68 68),Z2631,Z2631⟩,⟨(R Z4042 u76 76),Z7461,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4448,(R Z7676 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R Z5552 u93 93) u107 107),Z1082,Z1082⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6456 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),(R Z7007 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,Z4644,Z7827,Z436⟩,⟨Z1223,Z5730,Z1223,Z1223⟩,⟨(R Z2188 u110 110),(R Z6666 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3372,(R Z7134 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z679,(R Z4863 u76 76),Z679,Z679⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5982 u68 68),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2429,(R Z6779 u68 68),Z2429,Z2429⟩,⟨Z3663,Z7295,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z854 65),Z5275,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z6208,Z1746,Z1746⟩,⟨Z2671,(R Z6873 u68 68),Z2671,Z2671⟩,⟨Z4102,(R Z7502 u28 28),Z4102,Z4102⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38011 ok38011)
