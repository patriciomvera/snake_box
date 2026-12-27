import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s30164 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 702645112269930520) (lf 90117) (lf 90117)) (node (lf 53328528777233) (lf 864791188845625398) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033746499) (lf 1130500273425743892) (lf 5033746499) (lf 5033746499)) (node (lf 131407076245678) (lf 1071957876316946452) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 221195) (lf 1117009266021662744) (lf 221195) (lf 221195)) (node (lf 1450151) (lf 136353669611578) (lf 1450151) (lf 1450151)) (node (lf 981897982156300426) (lf 1130511269750145062) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3326211) (lf 111061009776666) (lf 3326211) (lf 3326211))) (node (node (lf 12013707411) (lf 8412724189696705167388) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 1008926169741606984) (lf 16040452263) (lf 16040452263)) (node (lf 6510288969) (lf 7305586267904576503816) (lf 6510288969) (lf 6510288969)) (node (lf 83571943604235) (lf 909828291207708714) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 101715094462613) (lf 1117018063456993324) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 1117018066544001114) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 7969732107153134878732) (lf 15369789635) (lf 15369789635)) (node (lf 123154631229498) (lf 118760409858116) (lf 123154631229498) (lf 123154631229498)))) (node (node (node (lf 1597575) (lf 8043591147639215128600) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 8412634131997808754742) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 1130507970141470742) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023603) (lf 8191048005539336503318) (lf 2023603) (lf 2023603))) (node (node (lf 112710479093893) (lf 1035911484293300248) (lf 112710479093893) (lf 112710479093893)) (node (lf 32438747504683) (lf 136354877718586) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 138001058758704) (lf 5302214727) (lf 5302214727)) (node (lf 3178773) (lf 122058139484192) (lf 3178773) (lf 3178773))) (node (node (lf 86321931657363) (lf 8043591158634331406380) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686289) (lf 7517061192) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 7305703361494888349704) (lf 1794139) (lf 1794139)) (node (lf 1008889888743620632) (lf 7231979457584931782704) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 85232590831888008332066826) (lf 981883680853540916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614280857) (lf 136354475147360) (lf 136901614280857) (lf 136901614280857)) (node (lf 61029808365607) (lf 999900281742016524) (lf 61029808365607) (lf 61029808365607)) (lf 136352327884864))) (node (node (node (lf 2483200005) (lf 864774695634288664) (lf 2483200005) (lf 2483200005)) (node (lf 12148056227) (lf 8486529194683838267446) (lf 12148056227) (lf 12148056227)) (node (lf 4899528771) (lf 1130512368456482842) (lf 4899528771) (lf 4899528771)) (node (lf 141303956299993) (lf 12349259798) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1433745) (lf 819740897981153308) (lf 1433745) (lf 1433745)) (node (lf 24741830492172) (lf 954868681233039424) (lf 24741830492172) (lf 24741830492172)) (node (lf 14698586323) (lf 138004682702958) (lf 14698586323) (lf 14698586323)) (node (lf 3227941) (lf 96768029491236) (lf 3227941) (lf 3227941))) (node (node (lf 6641530511650192507012) (lf 864785691287486508) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 1035940071595622476) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 7969885227341442498568) (lf 1826911) (lf 1826911)) (node (lf 819749693805658123) (lf 972885284000301124) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 144131132739452940) (lf 8412670159695316156468) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 35738356211759) (lf 1130494775062216712) (lf 35738356211759) (lf 35738356211759)) (node (lf 2040037) (lf 122055186694156) (lf 2040037) (lf 2040037)) (lf 119853881704455))) (node (node (node (lf 319495) (lf 954846689523990552) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 105560230330426) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166948361) (lf 138004682096672) (lf 48933166948361) (lf 48933166948361)) (node (lf 901182) (lf 891797393312579610) (lf 901182) (lf 901182))) (node (node (lf 2214731785) (lf 864776897476165660) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 1035933474525855808) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070630109332) (lf 1130534361910591562) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244351) (lf 909828290939273254) (lf 3244351) (lf 3244351))) (node (node (lf 711652314142883974) (lf 1117004869317263404) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307581975) (lf 1026937270790029396) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690018337) (lf 7453160222693544607756) (lf 53332690018337) (lf 53332690018337)) (node (lf 981883680853491723) (lf 1071978769453793374) (lf 981883680853491723) (lf 981883680853491723))) (node (node (lf 2080595991) (lf 1035926877456089140) (lf 2080595991) (lf 2080595991)) (node (lf 105015575691422) (lf 1130494775330652172) (lf 105015575691422) (lf 105015575691422)) (node (lf 62129856929871) (lf 738671705165398036) (lf 62129856929871) (lf 62129856929871)) (lf 7517061131)))) (node (node (node (node (lf 286731) (lf 774702702684110872) (lf 286731) (lf 286731)) (node (lf 87046200935750735069642768) (lf 8412580088802280210486) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 1130512368053829652) (lf 13624713411) (lf 13624713411)) (node (lf 925744) (lf 107762072190996) (lf 925744) (lf 925744))) (node (node (lf 1269899) (lf 981868288764755992) (lf 1269899) (lf 1269899)) (node (lf 12416589989) (lf 119853881704506) (lf 12416589989) (lf 12416589989)) (node (lf 42336231399437) (lf 16845684774) (lf 42336231399437) (lf 42336231399437)) (node (lf 3260681) (lf 11006148640) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 1117015863359963164) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 1026943867054456904) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287332377) (lf 84671522357256) (lf 53332287332377) (lf 53332287332377)) (node (lf 702645114081869848) (lf 1071957877793341482) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 119307280490633) (lf 94565517049900) (lf 119307280490633) (lf 119307280490633)) (node (lf 136901614297269) (lf 119854284488794) (lf 136901614297269) (lf 136901614297269)) (node (lf 1035953273856082082) (lf 7010528436916257636364) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 9329000506) (lf 122059079008326) (lf 9329000506) (lf 9329000506)))) (node (node (node (lf 1335443) (lf 810731503327019032) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 8412670160794827784246) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 16442900502) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859795) (lf 10066591766) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 136349643309080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884532267569981440010) (lf 954868679756546112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 16443113520) (lf 7449731143) (lf 7449731143)) (node (lf 3227927) (lf 12751192096) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670547) (lf 7084369473998944649260) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 8265096220299510841420) (lf 3691421747) (lf 3691421747)) (node (lf 51683154083914) (lf 891813890416492552) (lf 51683154083914) (lf 51683154083914)) (node (lf 136349643530264) (lf 108863462883376) (lf 136349643530264) (lf 136349643530264))) (node (node (lf 120407194837147) (lf 8486367063997741006900) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 125351842627684) (lf 16711622809) (lf 16711622809)) (node (lf 16040911075) (lf 7453340366678639755276) (lf 16040911075) (lf 16040911075)) (lf 126452897726536))) (node (node (node (lf 11074084997) (lf 1035911484024504344) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 1035927976967716918) (lf 12148121765) (lf 12148121765)) (node (lf 6912811079) (lf 1130534358689366042) (lf 6912811079) (lf 6912811079)) (node (lf 17249018041) (lf 8191210135125922136086) (lf 17249018041) (lf 17249018041))) (node (node (lf 1695883) (lf 8412535038512355262492) (lf 1695883) (lf 1695883)) (node (lf 130303739125901) (lf 8412697187890150195264) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569875) (lf 1130525565012131902) (lf 14698569875) (lf 14698569875)) (node (lf 3227943) (lf 999900283352629284) (lf 3227943) (lf 3227943))) (node (node (lf 7822230220957683957892) (lf 864785693569187884) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140413874196) (lf 8265123246295321624660) (lf 29140413874196) (lf 29140413874196)) (node (lf 778331) (lf 122054918258696) (lf 778331) (lf 778331)) (node (lf 954857688331354156) (lf 13289062470) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 17594132365324) (lf 8265123228703135580212) (lf 17594132365324) (lf 17594132365324)) (node (lf 34638576148527) (lf 1130507969201946632) (lf 34638576148527) (lf 34638576148527)) (node (lf 58830516477995) (lf 675621310113693716) (lf 58830516477995) (lf 58830516477995)) (lf 123152416636939))) (node (node (node (lf 1368199) (lf 83569997840408) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 125351037042746) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 138001058660388) (lf 58829174317131) (lf 58829174317131)) (node (lf 17249018049) (lf 7010528444612839030810) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879456909) (lf 136349911416860) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 136352327614528) (lf 7449468971) (lf 7449468971)) (node (lf 6376071191) (lf 16846274670) (lf 6376071191) (lf 6376071191)) (node (lf 3211591) (lf 7231979452087373643814) (lf 3211591) (lf 3211591))) (node (node (lf 1253401) (lf 8486457131592242069548) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 1117019165652992084) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510280736) (lf 6272586616372495335436) (lf 6510280736) (lf 6510280736)) (node (lf 136351522578484) (lf 8781532989073698357310) (lf 136351522578484) (lf 136351522578484))) (node (node (lf 6375596055) (lf 136351522308148) (lf 6375596055) (lf 6375596055)) (node (lf 4362584096) (lf 1130507969470382092) (lf 4362584096) (lf 4362584096)) (node (lf 7584211023) (lf 9932374036) (lf 7584211023) (lf 7584211023)) (lf 16644137072)))) (node (node (node (node (lf 1106053) (lf 8264916047727113371672) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 954863182198407222) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1130534358286712852) (lf 14161600707) (lf 14161600707)) (node (lf 6577340466) (lf 118757188632596) (lf 6577340466) (lf 6577340466))) (node (node (lf 42333143965709) (lf 8486511163792654336024) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515685) (lf 1035951066443415610) (lf 1515685) (lf 1515685)) (node (lf 130305886871693) (lf 1130500274902138922) (lf 130305886871693) (lf 130305886871693)) (node (lf 3244301) (lf 11811553312) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 1035913683316555804) (lf 1220629) (lf 1220629)) (node (lf 62126769446929) (lf 136354475016264) (lf 62126769446929) (lf 62126769446929)) (node (lf 136903762026649) (lf 9127067656) (lf 136903762026649) (lf 136903762026649)) (node (lf 83566776221707) (lf 7969849217236121141290) (lf 83566776221707) (lf 83566776221707))) (node (node (lf 972878684850667668) (lf 7084369478396991160372) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416639129) (lf 1026943867457142880) (lf 12416639129) (lf 12416639129)) (node (lf 55531914428452) (lf 8191120057635816423436) (lf 55531914428452) (lf 55531914428452)) (node (lf 105562176553024) (lf 122060286967896) (lf 105562176553024) (lf 105562176553024)))) (node (node (node (lf 1089541) (lf 819738699897421848) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 8265123229802647207990) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 137999044313114) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040053) (lf 91269531746326) (lf 2040053) (lf 2040053))) (node (node (lf 253969) (lf 8486276978811053899804) (lf 253969) (lf 253969)) (node (lf 95668988559498) (lf 136352327336000) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040714443) (lf 138001461477438) (lf 16040714443) (lf 16040714443)) (node (lf 3195163) (lf 972886377069330464) (lf 3195163) (lf 3195163))) (node (node (lf 117108525703317) (lf 819749697698054188) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959873587) (lf 1117009269511323724) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066955) (lf 999900281473581064) (lf 122610245066955) (lf 122610245066955)) (node (lf 918820090991050763) (lf 882809992917844030) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 981871590655615114) (lf 954862082686779444) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 32439015923739) (lf 136354877751398) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911015) (lf 8781505939988143390732) (lf 16040911015) (lf 16040911015)) (lf 112157300195339))) (node (node (node (lf 13221601413) (lf 864774696171208728) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 136351656525878) (lf 15369412773) (lf 15369412773)) (node (lf 113263053914246) (lf 138000520839200) (lf 113263053914246) (lf 113263053914246)) (node (lf 2056411) (lf 111060741341206) (lf 2056411) (lf 2056411))) (node (node (lf 1433759) (lf 981870486714007580) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 1117012567240949824) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 396363501956268052) (lf 1130525565414785092) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3195179) (lf 8781505953182282924068) (lf 3195179) (lf 3195179))) (node (node (lf 1677910035) (lf 981879282807144492) (lf 1677910035) (lf 1677910035)) (node (lf 101716973625493) (lf 981901274516242516) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025195679) (lf 6051198665889813790732) (lf 123710025195679) (lf 123710025195679)) (node (lf 1035922481624170540) (lf 13557497930) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 10537353356) (lf 8412724202890844700724) (lf 10537353356) (lf 10537353356)) (node (lf 96111964126363120197550110) (lf 16845438984) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 58830449360938) (lf 7969669061156398088212) (lf 58830449360938) (lf 58830449360938)) (lf 125351842578443))) (node (node (node (lf 79791760533807327459983364) (lf 8412634115505134338072) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 954875276826345530) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 16443015204) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3187075) (lf 909828290133966874) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 8486457122796149047324) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 112157300195400) (lf 11879702699) (lf 11879702699)) (node (lf 6375923735) (lf 5534689829625983565832) (lf 6375923735) (lf 6375923735)) (node (lf 3195211) (lf 7969885243834116915238) (lf 3195211) (lf 3195211))) (node (node (lf 18143619768329) (lf 8486484153190006341676) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 8412724223781565628506) (lf 105015642742935) (lf 105015642742935)) (node (lf 140752589668568) (lf 7453178237092054122508) (lf 140752589668568) (lf 140752589668568)) (node (lf 100064618414134) (lf 118760007204926) (lf 100064618414134) (lf 100064618414134))) (node (node (lf 14966579355) (lf 954863182198292534) (lf 14966579355) (lf 14966579355)) (node (lf 106115624272048) (lf 16845471756) (lf 106115624272048) (lf 106115624272048)) (node (lf 7449960527) (lf 828753600833699860) (lf 7449960527) (lf 7449960527)) (lf 7084252369413516525592)))) (node (node (node (node (lf 1597573) (lf 6715425574329711493144) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 100063074910262) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 1130494776001740822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2007219) (lf 6272586621870053474326) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017446539126980612) (lf 8486529178191163850776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450121) (lf 125351842578490) (lf 1450121) (lf 1450121)) (node (lf 129756131049612) (lf 1130514568553513002) (lf 129756131049612) (lf 129756131049612)) (node (lf 3211535) (lf 108863999754272) (lf 3211535) (lf 3211535))) (node (node (lf 46732801155093) (lf 136349911695388) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678096) (lf 136354743484488) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1117015867454554264) (lf 828753600028393480) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 954846689523597323) (lf 12349472816) (lf 954846689523597323) (lf 954846689523597323))) (node (node (lf 1269787) (lf 8412535051706494795828) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 1035951067114553440) (lf 106115288703129) (lf 106115288703129)) (node (lf 15906676901) (lf 882806691430170636) (lf 15906676901) (lf 15906676901)) (lf 105560230330379))) (node (node (node (lf 4630585349) (lf 8412535036313332006936) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275589) (lf 981884781841825846) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026932878448541828) (lf 1130500273828397082) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712130791) (lf 7969786155846221561878) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 8412526031313100505116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 1117004870659440704) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 2056376) (lf 1728595) (lf 1728595)) (node (lf 3244321) (lf 15972810784) (lf 3244321) (lf 3244321))) (node (node (lf 99516339626117) (lf 981879282807029804) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 8486529206778466173004) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967331868874) (lf 104462731952136) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 85771235967004) (lf 972881985465417790) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 18143888236565) (lf 98963563282484) (lf 18143888236565) (lf 18143888236565)) (node (lf 32438948806682) (lf 1130484879457419272) (lf 32438948806682) (lf 32438948806682)) (node (lf 9076870067985174806694) (lf 8781541968785162420236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 116557561544788))) (node (node (node (lf 7231862348606289805445) (lf 8486367048604578218008) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 981890277923356730) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035941177349128326) (lf 138002265882656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007277) (lf 8191327228716233981974) (lf 2007277) (lf 2007277))) (node (node (lf 1187857) (lf 8043645193033766928412) (lf 1187857) (lf 1187857)) (node (lf 1062946280693858444) (lf 1117015865775882304) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307530389) (lf 1130525565549002822) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211569) (lf 118758262374436) (lf 3211569) (lf 3211569))) (node (node (lf 84022336846697872777953286) (lf 94565516771372) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098977826827436180) (lf 1008922872280514644) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008928926708908190) (lf 81373255860236) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 136350985707564) (lf 14899675230) (lf 136350985707564) (lf 136350985707564))) (node (node (lf 2214846491) (lf 1117015864970575924) (lf 2214846491) (lf 2214846491)) (node (lf 105565935550638) (lf 1130485979237498892) (lf 105565935550638) (lf 105565935550638)) (node (lf 130307430383788) (lf 828747003763834900) (lf 130307430383788) (lf 130307430383788)) (lf 126450951569419))) (node (node (node (lf 10268844169) (lf 8412670144302153367576) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 1008922871206674490) (lf 11208532105) (lf 11208532105)) (node (lf 120410282221763) (lf 1130496976098770982) (lf 120410282221763) (lf 120410282221763)) (node (lf 3252619) (lf 7231979445490303877146) (lf 3252619) (lf 3252619))) (node (node (lf 3422773267) (lf 8412697168098940895260) (lf 3422773267) (lf 3422773267)) (node (lf 11745452199) (lf 1035944469373550664) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 7969660047360073564168) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 828759099868315690) (lf 3285391) (lf 3285391))) (node (node (lf 48930482233365) (lf 8412724198492798189612) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651925158) (lf 1117015867520712794) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 101164465258508) (lf 6913040483) (lf 6913040483)) (node (lf 9060286522) (lf 8781623061066245931070) (lf 9060286522) (lf 9060286522))) (node (node (lf 999903581552459926) (lf 1035927976698921014) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441873584) (lf 137998641659924) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040902862) (lf 855785094202769428) (lf 16040902862) (lf 16040902862)) (lf 8264843990133075312664))))) (node (node (node (node (node (lf 155653) (lf 1116978479695626264) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 7822284278442500816950) (lf 53330676293661) (lf 53330676293661)) (node (lf 5570650179) (lf 138001058529300) (lf 5570650179) (lf 5570650179)) (node (lf 131407076245678) (lf 7231979442191768993812) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 352267) (lf 8265123213309972791320) (lf 352267) (lf 352267)) (node (lf 12416508041) (lf 1008926169741606970) (lf 12416508041) (lf 12416508041)) (node (lf 981896882577490058) (lf 1130512369261789222) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3178761) (lf 122056126218266) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 8486511165991677591580) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 1026940568519524424) (lf 16040583343) (lf 16040583343)) (node (lf 6510288921) (lf 82472499068936) (lf 6510288921) (lf 6510288921)) (node (lf 105562176487435) (lf 12349423658) (lf 105562176487435) (lf 105562176487435))) (node (node (lf 119307280507029) (lf 1035922479409578028) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719541) (lf 1035947768177016922) (lf 106115288719541) (lf 106115288719541)) (node (lf 15369789603) (lf 7010510422517748121612) (lf 15369789603) (lf 15369789603)) (node (lf 125353654517818) (lf 122058944790596) (lf 125353654517818) (lf 125353654517818)))) (node (node (node (lf 1204363) (lf 8264952076524132401176) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 918834387058524214) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 1130511268676403222) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056419) (lf 792716001010778134) (lf 2056419) (lf 2056419))) (node (node (lf 112711552835717) (lf 1117019161626460184) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831877675) (lf 7517061178) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1130507971886301232) (lf 6375989323) (lf 6375989323)) (node (lf 3195157) (lf 130854232637472) (lf 3195157) (lf 3195157))) (node (node (lf 99516071190675) (lf 8486313016404165951532) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460881) (lf 16643866696) (lf 12953460881) (lf 12953460881)) (node (lf 52232909905995) (lf 96766150443016) (lf 52232909905995) (lf 52232909905995)) (node (lf 1035911486239457304) (lf 7453340386469849055280) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 85232590957989897477251082) (lf 136351521914932) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 1035953265735155812) (lf 12953526425) (lf 12953526425)) (node (lf 56631493189671) (lf 1071957875780075532) (lf 56631493189671) (lf 56631493189671)) (lf 116557292929096))) (node (node (node (lf 4630814725) (lf 83567716024344) (lf 4630814725) (lf 4630814725)) (node (lf 15369281699) (lf 1026920777712959542) (lf 15369281699) (lf 15369281699)) (node (lf 56629748359235) (lf 1130514567479771162) (lf 56629748359235) (lf 56629748359235)) (node (lf 16712130777) (lf 972878684648833046) (lf 16712130777) (lf 16712130777))) (node (node (lf 1695889) (lf 7084369465202851627036) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 954868681635692608) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 1130512370872401982) (lf 14295916739) (lf 14295916739)) (node (lf 3309861) (lf 7969786163542802956324) (lf 3309861) (lf 3309861))) (node (node (lf 7822122132367603810436) (lf 7822284272944942678060) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 29140413874196) (lf 1117019165116121164) (lf 29140413874196) (lf 29140413874196)) (node (lf 6510338139) (lf 8191246156226359771144) (lf 6510338139) (lf 6510338139)) (node (lf 94561892663307) (lf 999906881764573252) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 17594132414484) (lf 8486457135990288580660) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362592311) (lf 1130496974085505032) (lf 4362592311) (lf 4362592311)) (node (lf 16644882660) (lf 8191327223218675843084) (lf 16644882660) (lf 16644882660)) (lf 119856096428122))) (node (node (node (lf 581639) (lf 1008889885857742872) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 105560632983610) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48383411142724) (lf 1130494776941264932) (lf 48383411142724) (lf 48383411142724)) (node (lf 770110) (lf 909811792090497050) (lf 770110) (lf 770110))) (node (node (lf 3288473609) (lf 1116998271173656604) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 1035933474928508992) (lf 7449485359) (lf 7449485359)) (node (lf 1098995421161226388) (lf 16443441240) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277119) (lf 12349390886) (lf 3277119) (lf 3277119))) (node (node (lf 819738705199775878) (lf 8043735273822407524396) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34088551858214) (lf 1117018066141347924) (lf 34088551858214) (lf 34088551858214)) (node (lf 6510329944) (lf 82472767504396) (lf 6510329944) (lf 6510329944)) (node (lf 1026919677798285323) (lf 7305793463174249873470) (lf 1026919677798285323) (lf 1026919677798285323))) (node (node (lf 4228112411) (lf 1035926877858742324) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 1130496974353940492) (lf 1581121) (lf 1581121)) (node (lf 62129856929839) (lf 101165002129428) (lf 62129856929839) (lf 62129856929839)) (lf 16643866635)))) (node (node (node (node (lf 286739) (lf 774702703623634968) (lf 286739) (lf 286739)) (node (lf 87046201075363972919820312) (lf 8486367065097252634678) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 14161584323) (lf 1130514567077117972) (lf 14161584323) (lf 14161584323)) (node (lf 811091) (lf 108861583835156) (lf 811091) (lf 811091))) (node (node (lf 1400971) (lf 981868289167409176) (lf 1400971) (lf 1400971)) (node (lf 11879620745) (lf 119854284357690) (lf 11879620745) (lf 11879620745)) (node (lf 5167988748) (lf 1130522264866586662) (lf 5167988748) (lf 5167988748)) (node (lf 3293449) (lf 11140382752) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 8486529180390187106332) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605713) (lf 1035951066443415624) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972287513) (lf 792708304429383688) (lf 48933972287513) (lf 48933972287513)) (node (lf 774702701744422923) (lf 7231979454286396899370) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 119309428007061) (lf 136350985437228) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526455) (lf 136354072445018) (lf 12953526455) (lf 12953526455)) (node (lf 1876069) (lf 7305676342096147333132) (lf 1876069) (lf 1876069)) (node (lf 7516667915) (lf 130855172161606) (lf 7516667915) (lf 7516667915)))) (node (node (node (lf 1597587) (lf 1116991673835356184) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 8486457137089800208438) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 16845553686) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859763) (lf 972859988789952534) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 6641602571436743295004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 783720904639398026) (lf 1026926274868215872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 16845766704) (lf 7449862223) (lf 7449862223)) (node (lf 3277079) (lf 972881979022753824) (lf 3277079) (lf 3277079))) (node (node (lf 117110136283283) (lf 819749695013699628) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 8486457149184428113996) (lf 3959857203) (lf 3959857203)) (node (lf 51683154083866) (lf 909828288926007304) (lf 51683154083866) (lf 51683154083866)) (node (lf 774704900767711243) (lf 111062486171696) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 120407060603027) (lf 864790091615698996) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115755) (lf 136354743533668) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007367) (lf 104463000387596) (lf 15504007367) (lf 15504007367)) (lf 9060565064))) (node (node (node (lf 13221568645) (lf 83569997725720) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 1035927977370370102) (lf 11611185285) (lf 11611185285)) (node (lf 6912794691) (lf 137999715434528) (lf 6912794691) (lf 6912794691)) (node (lf 141303956054201) (lf 107762206408726) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302663) (lf 819740901605031964) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 8486484164185122619456) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 1130534361105285182) (lf 1744981) (lf 1744981)) (node (lf 3260711) (lf 7231979450987862016036) (lf 3260711) (lf 3260711))) (node (node (lf 7822230220957885309060) (lf 864785693971841068) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557064724) (lf 8412697198885266473044) (lf 3557064724) (lf 3557064724)) (node (lf 778319) (lf 130851011411976) (lf 778319) (lf 778319)) (node (lf 981879286095626284) (lf 972886383511928902) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 86322065875085) (lf 8486484157588052852788) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148511) (lf 1130512367248523272) (lf 34638576148511) (lf 34638576148511)) (node (lf 60480320979018) (lf 828744804740546580) (lf 60480320979018) (lf 60480320979018)) (lf 123152819290123))) (node (node (node (lf 1630343) (lf 83570400493592) (lf 1630343) (lf 1630343)) (node (lf 12282290339) (lf 7114129466) (lf 12282290339) (lf 12282290339)) (node (lf 58829979623499) (lf 1130507971080994852) (lf 58829979623499) (lf 58829979623499)) (node (lf 17248821441) (lf 93468823470106) (lf 17248821441) (lf 17248821441))) (node (node (lf 11879456905) (lf 1117004868243521564) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 136352327663680) (lf 4228243495) (lf 4228243495)) (node (lf 5973270551) (lf 1130525566756962392) (lf 5973270551) (lf 5973270551)) (node (lf 3227975) (lf 7969849215037097885734) (lf 3227975) (lf 3227975))) (node (node (lf 18143619768341) (lf 954857686519414828) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841255) (lf 116555749605460) (lf 105015642841255) (lf 105015642841255)) (node (lf 141302345490649) (lf 828747003226963980) (lf 141302345490649) (lf 141302345490649)) (node (lf 100059450884107) (lf 108864402407486) (lf 100059450884107) (lf 100059450884107))) (node (node (lf 6375858207) (lf 136351522357300) (lf 6375858207) (lf 6375858207)) (node (lf 4362469408) (lf 1130512367516958732) (lf 4362469408) (lf 4362469408)) (node (lf 7584210991) (lf 972858889278324756) (lf 7584210991) (lf 7584210991)) (lf 6346382606463792283672)))) (node (node (node (node (lf 1138821) (lf 8486276976612030644248) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 1026920777310076982) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1130488178931875862) (lf 15235342531) (lf 15235342531)) (node (lf 2023669) (lf 122055723565076) (lf 2023669) (lf 2023669))) (node (node (lf 42334217805837) (lf 1008889886529028120) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351817) (lf 123152819290170) (lf 1351817) (lf 1351817)) (node (lf 130305886822541) (lf 138001058709546) (lf 130305886822541) (lf 130305886822541)) (node (lf 3260685) (lf 972874282441244704) (lf 3260685) (lf 3260685))) (node (node (lf 29139004465171) (lf 1035913683719208988) (lf 29139004465171) (lf 29139004465171)) (node (lf 11215908654132681342992) (lf 1035953265466703944) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136904298930329) (lf 972852292208558088) (lf 136904298930329) (lf 136904298930329)) (node (lf 83572212318232) (lf 8191210146121038413866) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 7969822186296669536392) (lf 819754093060210740) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711622839) (lf 1026943867859796064) (lf 16711622839) (lf 16711622839)) (node (lf 6778552356) (lf 8781415867995595816972) (lf 6778552356) (lf 6778552356)) (lf 1008911876090232843))) (node (node (node (lf 872488965) (lf 7822239225953552613400) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 8412697182392592056374) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1130493676758532122) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007269) (lf 828755799991205910) (lf 2007269) (lf 2007269))) (node (node (lf 647185) (lf 1116987276057215004) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 7822338327135587500096) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 138001998348358) (lf 14966972615) (lf 14966972615)) (node (lf 3277083) (lf 13556596768) (lf 3277083) (lf 3277083))) (node (node (lf 99516071190661) (lf 1116992774689177644) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959840787) (lf 8265123241897275113548) (lf 3959840787) (lf 3959840787)) (node (lf 122610245066907) (lf 1071957875511640072) (lf 122610245066907) (lf 122610245066907)) (node (lf 954848888546885643) (lf 891817192172601406) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 981870491076804746) (lf 1008905279020531764) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 34088820293674) (lf 136354877800550) (lf 34088820293674) (lf 34088820293674)) (node (lf 16577781959) (lf 7453376395475658784780) (lf 16577781959) (lf 16577781959)) (lf 112157702848523))) (node (node (node (lf 11074183301) (lf 7822284261949826400280) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 136351656575030) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 16845832224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2105595) (lf 118757322850326) (lf 2105595) (lf 2105595))) (node (node (lf 1695903) (lf 1026906483658801180) (lf 1695903) (lf 1695903)) (node (lf 1062946280693907620) (lf 8412724209487914467392) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 46734747664404) (lf 1130514570432561222) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244331) (lf 107763145932836) (lf 3244331) (lf 3244331))) (node (node (lf 30238650343447) (lf 1008900880974020652) (lf 30238650343447) (lf 30238650343447)) (node (lf 1098979476296319140) (lf 1117012568583127124) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123160269373646) (lf 828743704692031500) (lf 123160269373646) (lf 123160269373646)) (node (lf 94565113888779) (lf 999910180299456586) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 86321998758028) (lf 8486511179185817124916) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115691372719) (lf 1130522262853320712) (lf 106115691372719) (lf 106115691372719)) (node (lf 15906676941) (lf 6051225691885624573972) (lf 15906676941) (lf 15906676941)) (lf 136354743484423))) (node (node (node (lf 9740205138888510980100) (lf 1117004867975086104) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 981896874993221690) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 16845668388) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3195139) (lf 12349292570) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 954848890426392604) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 112157702848584) (lf 11879702695) (lf 11879702695)) (node (lf 51682952757318) (lf 666607513789169672) (lf 51682952757318) (lf 51682952757318)) (node (lf 3342667) (lf 111061815083046) (lf 3342667) (lf 3342667))) (node (node (lf 48930482233367) (lf 981879283881033772) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505322647) (lf 8486511200076538052698) (lf 135802505322647) (lf 135802505322647)) (node (lf 17181712606) (lf 8191048000041778364428) (lf 17181712606) (lf 17181712606)) (node (lf 136351656763446) (lf 122058542137406) (lf 136351656763446) (lf 136351656763446))) (node (node (lf 12819095703) (lf 981884780365168694) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231119024) (lf 1130525561656688652) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449927759) (lf 91269397528596) (lf 7449927759) (lf 7449927759)) (lf 702645109585575960)))) (node (node (node (node (lf 1138823) (lf 7084360455804573614104) (lf 1138823) (lf 1138823)) (node (lf 3422904355) (lf 136351656247350) (lf 3422904355) (lf 3422904355)) (node (lf 1613893) (lf 1130496975025029142) (lf 1613893) (lf 1613893)) (node (lf 2056439) (lf 828747003898052630) (lf 2056439) (lf 2056439))) (node (node (lf 95118293082253) (lf 1026904285038542872) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515657) (lf 136354743484474) (lf 1515657) (lf 1515657)) (node (lf 1062962225558880396) (lf 16845717546) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3244303) (lf 111063023042592) (lf 3244303) (lf 3244303))) (node (node (lf 46732801187861) (lf 136349911744540) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 126450951569480) (lf 11879702701) (lf 11879702701)) (node (lf 136354006204568) (lf 91268592222216) (lf 136354006204568) (lf 136354006204568)) (node (lf 981868287690473483) (lf 972878686393663536) (lf 981868287690473483) (lf 981868287690473483))) (node (node (lf 50031738724379) (lf 819754095341912116) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184565) (lf 1117019166458298464) (lf 136902151184565) (lf 136902151184565)) (node (lf 15369543845) (lf 909828289194442764) (lf 15369543845) (lf 15369543845)) (lf 105562445267008))) (node (node (node (lf 1409392645) (lf 8486322012608304431128) (lf 1409392645) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 1117012566569861174) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276495052932) (lf 138001058578458) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712130743) (lf 855785094336987158) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187979) (lf 8486313007608072929308) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 8265096213702441074752) (lf 26941055082509) (lf 26941055082509)) (node (lf 696403) (lf 134704671424600) (lf 696403) (lf 696403)) (node (lf 3277089) (lf 999917870841004064) (lf 3277089) (lf 3277089))) (node (node (lf 117108525670533) (lf 1026915279751823404) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 1026932872340865100) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868826) (lf 7969849198544423469064) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 85769423388683) (lf 999903583229689918) (lf 85769423388683) (lf 85769423388683))) (node (node (lf 18143888236557) (lf 136351522029620) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 1130485978969063432) (lf 1564735) (lf 1564735)) (node (lf 16711999717) (lf 8191264172823892541452) (lf 16711999717) (lf 16711999717)) (lf 136353670062164))) (node (node (node (lf 1105927) (lf 864774698452910104) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1008911876090232890) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 2007072) (lf 48933166964805) (lf 48933166964805)) (node (lf 140754267570412) (lf 738675003700281370) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1140957193) (lf 8265006121918684200988) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1026926275271098432) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 1130534361642156102) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244337) (lf 122056797306916) (lf 3244337) (lf 3244337))) (node (node (lf 100615582834835) (lf 136350985158700) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098979476296204436) (lf 1117015867118059604) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123160269275294) (lf 6272568601973985820684) (lf 123160269275294) (lf 123160269275294)) (node (lf 864790088797028363) (lf 15973417070) (lf 864790088797028363) (lf 864790088797028363))) (node (node (lf 2214846487) (lf 8486529193584326639668) (lf 2214846487) (lf 2214846487)) (node (lf 105565935550622) (lf 1130488178260787212) (lf 105565935550622) (lf 105565935550622)) (node (lf 1957999) (lf 7010456383720266088468) (lf 1957999) (lf 1957999)) (lf 126451354222603))) (node (node (node (lf 684626317392527492) (lf 8486457120597125791768) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1368229) (lf 1026937269984591930) (lf 1368229) (lf 1368229)) (node (lf 120410416439491) (lf 1130500274633703462) (lf 120410416439491) (lf 120410416439491)) (node (lf 3260675) (lf 8191210137324945391642) (lf 3260675) (lf 3260675))) (node (node (lf 5570256915) (lf 8486484144393913319452) (lf 5570256915) (lf 5570256915)) (node (lf 12819226795) (lf 116555346772040) (lf 12819226795) (lf 12819226795)) (node (lf 6510288981) (lf 675614713043927048) (lf 6510288981) (lf 6510288981)) (node (lf 3252619) (lf 7969786166841337839658) (lf 3252619) (lf 3252619))) (node (node (lf 48929945329673) (lf 8486511174787770613804) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 8486529214475047567450) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 855760899175350284) (lf 7181475939) (lf 7181475939)) (node (lf 119855827861562) (lf 8781650082664010203198) (lf 119855827861562) (lf 119855827861562))) (node (node (lf 35736342732825) (lf 100062672142390) (lf 35736342732825) (lf 35736342732825)) (node (lf 1597507) (lf 1130493676355878932) (lf 1597507) (lf 1597507)) (node (lf 16040902830) (lf 12349243412) (lf 16040902830) (lf 16040902830)) (lf 8412417942723020161048))))) (node (node (node (node (node (lf 286725) (lf 6641602569237720039448) (lf 286725) (lf 286725)) (node (lf 53330676293657) (lf 8043645207327418089526) (lf 53330676293657) (lf 53330676293657)) (node (lf 6644392003) (lf 1130507970007253012) (lf 6644392003) (lf 6644392003)) (node (lf 925806) (lf 104463537258516) (lf 925806) (lf 925806))) (node (node (lf 614411) (lf 8412697165899917639704) (lf 614411) (lf 614411)) (node (lf 1515687) (lf 1026940568519524410) (lf 1515687) (lf 1515687)) (node (lf 981897982089117834) (lf 1130514568285077542) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3211529) (lf 8191327230915257237530) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 1008892085552283676) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 119854284357704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973286937) (lf 7969669054559328321544) (lf 5973286937) (lf 5973286937)) (node (lf 16644136967) (lf 972878685991010346) (lf 16644136967) (lf 16644136967))) (node (node (lf 119307280507017) (lf 1035922479812231212) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639157) (lf 1035947768579670106) (lf 12416639157) (lf 12416639157)) (node (lf 15504007363) (lf 8191102043237306908684) (lf 15504007363) (lf 15504007363)) (node (lf 7114014727) (lf 111063962566726) (lf 7114014727) (lf 7114014727)))) (node (node (node (lf 1335435) (lf 8412526029114077249560) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 1117004869988352054) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 1130512368188047382) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056403) (lf 101165136347158) (lf 2056403) (lf 2056403))) (node (node (lf 112711552966797) (lf 83570400772120) (lf 112711552966797) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 16643866682) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 1130512369932877872) (lf 7449731147) (lf 7449731147)) (node (lf 3293461) (lf 882809985133166624) (lf 3293461) (lf 3293461))) (node (node (lf 117108257235091) (lf 1116991675177533484) (lf 117108257235091) (lf 117108257235091)) (node (lf 864788446912544912) (lf 16643915848) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 7969786148149640167432) (lf 52232909840411) (lf 52232909840411)) (node (lf 83572212711448) (lf 7969849220534656024624) (lf 83572212711448) (lf 83572212711448))) (node (node (lf 85232590957989897410068490) (lf 864790089333997620) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 1035953266137808996) (lf 16711688377) (lf 16711688377)) (node (lf 61029808136231) (lf 7231979437793722482700) (lf 61029808136231) (lf 61029808136231)) (lf 123154362794056))) (node (node (node (lf 9463472261) (lf 954846689523875864) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 1026920778115612726) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302198343) (lf 16845586458) (lf 5302198343) (lf 5302198343)) (node (lf 16712130745) (lf 999900282413105174) (lf 16712130745) (lf 16712130745))) (node (node (lf 1302667) (lf 7822239228152575868956) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 1117009268706017344) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 1130514569895690302) (lf 14295916691) (lf 14295916691)) (node (lf 3162407) (lf 12349374500) (lf 3162407) (lf 3162407))) (node (node (lf 7822230220957885309074) (lf 8043645201829859950636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557179428) (lf 136353132920908) (lf 3557179428) (lf 3557179428)) (node (lf 6510338139) (lf 111059801817096) (lf 6510338139) (lf 6510338139)) (node (lf 94567328596012) (lf 1071964475802632260) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 17594132414476) (lf 954862084565925940) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362592303) (lf 1130500272620437512) (lf 4362592303) (lf 4362592303)) (node (lf 61030076801099) (lf 8781650055176219508748) (lf 61030076801099) (lf 61030076801099)) (lf 136354072313867))) (node (node (node (lf 1122439) (lf 1026904284635660312) (lf 1122439) (lf 1122439)) (node (lf 10847144912192639614982) (lf 136352327270458) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48383411126280) (lf 1130496975964553252) (lf 48383411126280) (lf 48383411126280)) (node (lf 7382745150) (lf 8191102050933888303130) (lf 7382745150) (lf 7382745150))) (node (node (lf 3288604689) (lf 954848888547246108) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 1117019164310814784) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070629994644) (lf 16846094424) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3350935) (lf 972878685722574886) (lf 3350935) (lf 3350935))) (node (node (lf 819742003801809030) (lf 8265096202707324796972) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 34088551858198) (lf 1035944469642133588) (lf 34088551858198) (lf 34088551858198)) (node (lf 53332622901280) (lf 8781325796003048243212) (lf 53332622901280) (lf 53332622901280)) (node (lf 98963160465419) (lf 107764890763326) (lf 98963160465419) (lf 98963160465419))) (node (node (lf 6375596059) (lf 1117019163505508404) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 1130500272888872972) (lf 35738356162593) (lf 35738356162593)) (node (lf 7584211047) (lf 855765297221861396) (lf 7584211047) (lf 7584211047)) (lf 16644137066)))) (node (node (node (node (lf 548899) (lf 7822194189957278826520) (lf 548899) (lf 548899)) (node (lf 87046201075363972919787536) (lf 864791191127326774) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235326147) (lf 16845537300) (lf 15235326147) (lf 15235326147)) (node (lf 811059) (lf 7969885233938512265236) (lf 811059) (lf 811059))) (node (node (lf 1663115) (lf 1117012564556595224) (lf 1663115) (lf 1663115)) (node (lf 1450149) (lf 136354072313914) (lf 1450149) (lf 1450149)) (node (lf 5167939596) (lf 1130525563401519142) (lf 5167939596) (lf 5167939596)) (node (lf 3178765) (lf 11408850976) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 1026906484464451612) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 123152416637000) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930389) (lf 101164196823048) (lf 136904298930389) (lf 136904298930389)) (node (lf 774702708119928856) (lf 7453340383171314171946) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 828746454143238280) (lf 136350985486380) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719513) (lf 136354072494170) (lf 106115288719513) (lf 106115288719513)) (node (lf 6778798148) (lf 7453250294686092181516) (lf 6778798148) (lf 6778798148)) (node (lf 16643473415) (lf 8781623065464292442182) (lf 16643473415) (lf 16643473415)))) (node (node (node (lf 1597603) (lf 819738698957897752) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 954863184077553718) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 1130525562327777302) (lf 125908377247941) (lf 125908377247941)) (node (lf 1728691) (lf 828752501456273430) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980976582794) (lf 774704902646890524) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95669055742090) (lf 105560230395968) (lf 95669055742090) (lf 95669055742090)) (node (lf 13893198023) (lf 1130525564072607792) (lf 13893198023) (lf 13893198023)) (node (lf 3293463) (lf 13153894432) (lf 3293463) (lf 3293463))) (node (node (lf 86321931657349) (lf 8043600165833586163756) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187619) (lf 954875278302806092) (lf 3557187619) (lf 3557187619)) (node (lf 51683154018330) (lf 12349145096) (lf 51683154018330) (lf 51683154018330)) (node (lf 774704907143184412) (lf 118759067680816) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 711654513434574986) (lf 864790092018352180) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638576115739) (lf 136354743582820) (lf 34638576115739) (lf 34638576115739)) (node (lf 16577847527) (lf 7969849200743446724620) (lf 16577847527) (lf 16577847527)) (lf 9060614216))) (node (node (node (lf 10000375941) (lf 83570400378904) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 1117019163639726134) (lf 15369347237) (lf 15369347237)) (node (lf 6912860231) (lf 137999849668640) (lf 6912860231) (lf 6912860231)) (node (lf 16711884985) (lf 108861718052886) (lf 16711884985) (lf 16711884985))) (node (node (lf 1433735) (lf 1116992773615435804) (lf 1433735) (lf 1433735)) (node (lf 130304007577741) (lf 981890278997311552) (lf 130304007577741) (lf 130304007577741)) (node (lf 48384216547396) (lf 16443277380) (lf 48384216547396) (lf 48384216547396)) (node (lf 3309863) (lf 104464611000356) (lf 3309863) (lf 3309863))) (node (node (lf 1237015) (lf 1116998272247398444) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 8486484175180238897236) (lf 101716973740181) (lf 101716973740181)) (node (lf 778271) (lf 8191327221019652587528) (lf 778271) (lf 778271)) (node (lf 1008900880973791243) (lf 999907981276201030) (lf 1008900880973791243) (lf 1008900880973791243))) (node (node (lf 86321998758028) (lf 981883682330198068) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228341815) (lf 1130514566271811592) (lf 4228341815) (lf 4228341815)) (node (lf 60480320978986) (lf 7453160227091591118868) (lf 60480320978986) (lf 60480320978986)) (lf 136354475335776))) (node (node (node (lf 1122313) (lf 136349642981400) (lf 1122313) (lf 1122313)) (node (lf 12282355879) (lf 7516782650) (lf 12282355879) (lf 12282355879)) (node (lf 58829979639883) (lf 1130512369127571492) (lf 58829979639883) (lf 58829979639883)) (node (lf 141303889002688) (lf 828759098794573850) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1204243) (lf 8043735265026314502172) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 1026932871938015304) (lf 7449468967) (lf 7449468967)) (node (lf 6376022087) (lf 1130534363252768862) (lf 6376022087) (lf 6376022087)) (node (lf 3293511) (lf 107763280150566) (lf 3293511) (lf 3293511))) (node (node (lf 13745439023113) (lf 1117009267363840044) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841239) (lf 136353669791828) (lf 105015642841239) (lf 105015642841239)) (node (lf 140752589668568) (lf 7010456379322219577356) (lf 140752589668568) (lf 140752589668568)) (node (lf 864791188308672523) (lf 7969885257028256448574) (lf 864791188308672523) (lf 864791188308672523))) (node (node (lf 10671579287) (lf 864791188308705334) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 1130514566540247052) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449960551) (lf 828752501322055700) (lf 7449960551) (lf 7449960551)) (lf 6715317487938654404632)))) (node (node (node (node (lf 1204357) (lf 774702706307989528) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 1035927976699035702) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 137998775877654) (lf 14161633475) (lf 14161633475)) (node (lf 2056437) (lf 130851816718356) (lf 2056437) (lf 2056437))) (node (node (lf 80999653353768227677749252) (lf 1008889886931681304) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589961) (lf 136354475016250) (lf 12416589961) (lf 12416589961)) (node (lf 129756131049668) (lf 1130507971483648042) (lf 129756131049668) (lf 129756131049668)) (node (lf 3293453) (lf 104465953177632) (lf 3293453) (lf 3293453))) (node (node (lf 29139004497941) (lf 1117019161894895644) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 125351439925320) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136354476007636) (lf 7231862342004387381256) (lf 136354476007636) (lf 136354476007636)) (node (lf 83571943997464) (lf 8781505956480817807402) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 972878684850667656) (lf 7822239241346715402292) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 136901614297241) (lf 1117018066946654304) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369789637) (lf 96766418878476) (lf 15369789637) (lf 15369789637)) (lf 1026926274868150283))) (node (node (node (lf 1409359877) (lf 8043600154838469885976) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 8486484158687564480566) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276964839618) (lf 1130494776270176282) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2007253) (lf 93468555034646) (lf 2007253) (lf 2007253))) (node (node (lf 385035) (lf 810733699665920028) (lf 385035) (lf 385035)) (node (lf 26941055131685) (lf 8412634137495366893632) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 138002266783818) (lf 16040714439) (lf 16040714439)) (node (lf 3178785) (lf 14496235552) (lf 3178785) (lf 3178785))) (node (node (lf 117108257235077) (lf 864785690750566444) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 1117012568046256204) (lf 12282405043) (lf 12282405043)) (node (lf 122610245001371) (lf 7231979435594699227144) (lf 122610245001371) (lf 122610245001371)) (node (lf 981870490002604060) (lf 909831590682116158) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 981871590588432522) (lf 1035926877187407924) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34088820293658) (lf 16643915882) (lf 34088820293658) (lf 34088820293658)) (node (lf 15503777959) (lf 108861046964236) (lf 15503777959) (lf 15503777959)) (lf 136353133158476))) (node (node (node (lf 13221666949) (lf 8043645190834743672856) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 105557948629050) (lf 125906229502117) (lf 125906229502117)) (node (lf 126457193447558) (lf 138001460477984) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056429) (lf 122055857782806) (lf 2056429) (lf 2056429))) (node (node (lf 1695919) (lf 136349911302172) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907596) (lf 8486511185782886891584) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48384216432660) (lf 16443293766) (lf 48384216432660) (lf 48384216432660)) (node (lf 3309867) (lf 108862657576996) (lf 3309867) (lf 3309867))) (node (node (lf 3691192343) (lf 1026915279751938092) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296319124) (lf 8486511196778003169364) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1008928926708908190) (lf 7010429357724455305228) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 94567328989228) (lf 1071967774337515594) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 10537304204) (lf 1008905279691817012) (lf 10537304204) (lf 10537304204)) (node (lf 106115691372703) (lf 1130525561388253192) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906676909) (lf 6272586620770541846548) (lf 15906676909) (lf 15906676909)) (lf 136354743484427))) (node (node (node (lf 9740205143287027277830) (lf 8043735262827291246616) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637157) (lf 1026932871938015290) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 1130525563267301412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3219847) (lf 972878684917268506) (lf 3219847) (lf 3219847))) (node (node (lf 3422740499) (lf 1117009266290098204) (lf 3422740499) (lf 3422740499)) (node (lf 12819243183) (lf 136353132675144) (lf 12819243183) (lf 12819243183)) (node (lf 51682952757270) (lf 828743704423596040) (lf 51682952757270) (lf 51682952757270)) (node (lf 3318163) (lf 118758396592166) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 981879284283686956) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968320663) (lf 1008926170412744794) (lf 135801968320663) (lf 135801968320663)) (node (lf 17181712600) (lf 8781343810401557757964) (lf 17181712600) (lf 17181712600)) (node (lf 136351656796214) (lf 130854635290686) (lf 136351656796214) (lf 136351656796214))) (node (node (lf 14966579351) (lf 1008906378532044854) (lf 14966579351) (lf 14966579351)) (node (lf 140750441922744) (lf 1130485979774369812) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927727) (lf 828759098391920660) (lf 7449927727) (lf 7449927727)) (lf 7822122132363240767512)))) (node (node (node (node (lf 1204359) (lf 810731500642664472) (lf 1204359) (lf 1204359)) (node (lf 6644129827) (lf 7822338321638029361206) (lf 6644129827) (lf 6644129827)) (node (lf 55530505150531) (lf 1130500273559961622) (lf 55530505150531) (lf 55530505150531)) (node (lf 2023651) (lf 7010456384819777716246) (lf 2023651) (lf 2023651))) (node (node (lf 112710479126669) (lf 1026904285441196056) (lf 112710479126669) (lf 112710479126669)) (node (lf 828759099600830600) (lf 126450951569466) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129756131000460) (lf 1130525563669954602) (lf 129756131000460) (lf 129756131000460)) (node (lf 3260687) (lf 1507360) (lf 3260687) (lf 3260687))) (node (node (lf 83417800140907063963435012) (lf 810742495758942252) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460911) (lf 126451354222664) (lf 12953460911) (lf 12953460911)) (node (lf 136354476007576) (lf 7969741112153366380552) (lf 136354476007576) (lf 136354476007576)) (node (lf 981868290979348504) (lf 999900284157935664) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 50031738740763) (lf 819754095744565300) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622745) (lf 123152819372128) (lf 12416622745) (lf 12416622745)) (node (lf 9003074083391570215076) (lf 12349177868) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 105560632983563))) (node (node (node (lf 2483134469) (lf 819738702581776408) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 8412724203990356328502) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276964839556) (lf 1130507970409906202) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577781943) (lf 891813891356016662) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 810733702350274588) (lf 1187975) (lf 1187975)) (node (lf 26391299309604) (lf 8412670166292385923136) (lf 26391299309604) (lf 26391299309604)) (node (lf 6107603027) (lf 138003206307928) (lf 6107603027) (lf 6107603027)) (node (lf 3178789) (lf 828755800930730020) (lf 3178789) (lf 3178789))) (node (node (lf 117110136348821) (lf 94565114003500) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 1026932872743518284) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331803290) (lf 107761266884616) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136349911965724) (lf 1071961177267748926) (lf 136349911965724) (lf 136349911965724))) (node (node (lf 15944730714125) (lf 1117004869854134324) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 1130488177992351752) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892581) (lf 8781559983183671934988) (lf 1892581) (lf 1892581)) (lf 1008926169741606923))) (node (node (node (lf 73735) (lf 864774698855563288) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 1026926274868150330) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 2056224) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449862207) (lf 101165404782618) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214731789) (lf 8412580074508629049372) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1026926275673751616) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 16845979722) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260721) (lf 96768163708966) (lf 3260721) (lf 3260721))) (node (node (lf 100615985504407) (lf 7822338316140471222316) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 8486529211176512684116) (lf 1499191) (lf 1499191)) (node (lf 122610177917086) (lf 828744804203675660) (lf 122610177917086) (lf 122610177917086)) (node (lf 918833285130780683) (lf 999917876880851032) (lf 918833285130780683) (lf 918833285130780683))) (node (node (lf 4228128799) (lf 1026919678603984948) (lf 4228128799) (lf 4228128799)) (node (lf 105565935485086) (lf 137998104789004) (lf 105565935485086) (lf 105565935485086)) (node (lf 62129856929895) (lf 7305604288900155785236) (lf 62129856929895) (lf 62129856929895)) (lf 136354878021734))) (node (node (node (lf 1138699) (lf 954846691000483864) (lf 1138699) (lf 1138699)) (node (lf 12416589991) (lf 1035944469373550650) (lf 12416589991) (lf 12416589991)) (node (lf 8043708269824413548682) (lf 138001058676774) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3293443) (lf 108861986488346) (lf 3293443) (lf 3293443))) (node (node (lf 10134659219) (lf 981870488190664732) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 116555749425224) (lf 16040452267) (lf 16040452267)) (node (lf 5973385289) (lf 6493929528659879837704) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 855785095679164458) (lf 3187075) (lf 3187075))) (node (node (lf 48930482233353) (lf 1117015864433705004) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076626847213796245654) (lf 1026940568922259546) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6778806339) (lf 891789696731185164) (lf 6778806339) (lf 6778806339)) (node (lf 119852807700491) (lf 108864805060676) (lf 119852807700491) (lf 119852807700491))) (node (node (lf 53328528777241) (lf 100063074795574) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 1130494775867523092) (lf 4765294659) (lf 4765294659)) (node (lf 131407076245678) (lf 972878684514615316) (lf 131407076245678) (lf 131407076245678)) (lf 8486204919017992585240))))) (node (node (node (node (node (lf 548869) (lf 6715389545532692463640) (lf 548869) (lf 548869)) (node (lf 87045020344130017658339344) (lf 8265006136212335362102) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13356277955) (lf 1103489670777962516) (lf 13356277955) (lf 13356277955)) (node (lf 7584202800) (lf 8191210134026410508308) (lf 7584202800) (lf 7584202800))) (node (node (lf 1155211) (lf 8486484142194890063896) (lf 1155211) (lf 1155211)) (node (lf 1368201) (lf 1035947767908483130) (lf 1368201) (lf 1368201)) (node (lf 1679437) (lf 16443031590) (lf 1679437) (lf 1679437)) (node (lf 3227913) (lf 8781650062872800903194) (lf 3227913) (lf 3227913))) (node (node (lf 12013723795) (lf 1008892085954936860) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 136354072313928) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 8191029983444245594120) (lf 53332287332425) (lf 53332287332425)) (node (lf 16644104203) (lf 999900283755282474) (lf 16644104203) (lf 16644104203))) (node (node (lf 119309428007063) (lf 1117019162968637484) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 1117019166055645274) (lf 101717107974297) (lf 101717107974297)) (node (lf 15504007331) (lf 828755799320117260) (lf 15504007331) (lf 15504007331)) (node (lf 7114014731) (lf 118760544075846) (lf 7114014731) (lf 7114014731)))) (node (node (node (lf 1597579) (lf 8486313005409049673752) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 8043735279319965663286) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 1130514567211335702) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056371) (lf 891795194289324054) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 136349643259928) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 16643915834) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 1130514568956166192) (lf 6375989319) (lf 6375989319)) (node (lf 3162391) (lf 909831583300042784) (lf 3162391) (lf 3162391))) (node (node (lf 99516339626131) (lf 819749694074175532) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 8043735291414593568844) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 855785093397463048) (lf 50033349713947) (lf 50033349713947)) (node (lf 136349643497496) (lf 107763951239216) (lf 136349643497496) (lf 136349643497496))) (node (node (lf 87421711769747) (lf 8043645206227906461748) (lf 87421711769747) (lf 87421711769747)) (node (lf 136902151184537) (lf 1117019166726733924) (lf 136902151184537) (lf 136902151184537)) (node (lf 60480052543558) (lf 7305766414088694906892) (lf 60480052543558) (lf 60480052543558)) (lf 125353386082376))) (node (node (node (lf 10000343173) (lf 1026904284635545624) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436579) (lf 1117018064128081974) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151028807) (lf 1130525562596212762) (lf 56630151028807) (lf 56630151028807)) (node (lf 17249018073) (lf 1071957876451164182) (lf 17249018073) (lf 17249018073))) (node (node (lf 1433739) (lf 8043600157037493141532) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 8265123235300205346880) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 16845881406) (lf 14698569923) (lf 14698569923)) (node (lf 3211559) (lf 972878685588357156) (lf 3211559) (lf 3211559))) (node (node (lf 7822230218758660702340) (lf 8412580083304722071596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557179412) (lf 136353132970060) (lf 3557179412) (lf 3557179412)) (node (lf 794719) (lf 118756383326216) (lf 794719) (lf 794719)) (node (lf 864785690750451723) (lf 909835988728627270) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 15944663597068) (lf 1117009267900710964) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362592287) (lf 138001058430984) (lf 4362592287) (lf 4362592287)) (node (lf 61030076604459) (lf 5682272796012252938260) (lf 61030076604459) (lf 61030076604459)) (lf 136354072715354))) (node (node (node (lf 1237127) (lf 1035911484024619032) (lf 1237127) (lf 1237127)) (node (lf 10847144912193109417990) (lf 123151745351738) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1663051) (lf 1130500274499485732) (lf 1663051) (lf 1663051)) (node (lf 17249018081) (lf 828755800259641370) (lf 17249018081) (lf 17249018081))) (node (node (lf 9731940489) (lf 85769423749148) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 105560633327680) (lf 4228243499) (lf 4228243499)) (node (lf 6376071239) (lf 16846143582) (lf 6376071239) (lf 6376071239)) (node (lf 3162439) (lf 999900283486847014) (lf 3162439) (lf 3162439))) (node (node (lf 819742003734659206) (lf 8412670155297269645356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091751) (lf 1035944470044786772) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510329888) (lf 6051225687487578062860) (lf 6510329888) (lf 6510329888)) (node (lf 98963563118603) (lf 7969876249829001691198) (lf 98963563118603) (lf 98963563118603))) (node (node (lf 4228112407) (lf 98963563561012) (lf 4228112407) (lf 4228112407)) (node (lf 4362584112) (lf 138001058463756) (lf 4362584112) (lf 4362584112)) (node (lf 62129856897103) (lf 891794094777696276) (lf 62129856897103) (lf 62129856897103)) (lf 16643915787)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043555118842196099096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046201075363972785569808) (lf 1116998272918487094) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13624729795) (lf 1130525562193559572) (lf 13624729795) (lf 13624729795)) (node (lf 679987) (lf 8781541973183208931348) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 8412724187497681911832) (lf 1155085) (lf 1155085)) (node (lf 12416491657) (lf 1026943867054456890) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 1130534359494672422) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195149) (lf 999892582073188384) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 1117018062383251484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672337) (lf 123152819290184) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709622493337) (lf 891787497707929608) (lf 123709622493337) (lf 123709622493337)) (node (lf 819738704393715736) (lf 104465013653546) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 972861642219094152) (lf 819754092120686644) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 136902151184567) (lf 8486529217773582450784) (lf 136902151184567) (lf 136902151184567)) (node (lf 6778798116) (lf 7969759128750899150860) (lf 6778798116) (lf 6778798116)) (node (lf 16644137018) (lf 122059347443786) (lf 16644137018) (lf 16644137018)))) (node (node (node (lf 7158066364012550996100) (lf 7084369463003828371480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 1117009268034928694) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 1130534358420930582) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224480056518695862450) (lf 90170020102166) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046286980775231620) (lf 7822194192156302082076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 94569476931722) (lf 105560633049152) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966972619) (lf 1130534360165761072) (lf 14966972619) (lf 14966972619)) (node (lf 3162395) (lf 13288128544) (lf 3162395) (lf 3162395))) (node (node (lf 99516339658901) (lf 819749697295401004) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 954875278705459276) (lf 3557187603) (lf 3557187603)) (node (lf 50033282596890) (lf 972878683709308936) (lf 50033282596890) (lf 50033282596890)) (node (lf 864776894657298443) (lf 8781623053369664536624) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 8043492070650799079562) (lf 1116998272784269364) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576050203) (lf 126451354255462) (lf 34638576050203) (lf 34638576050203)) (node (lf 16040911047) (lf 8191210129628363997196) (lf 16040911047) (lf 16040911047)) (lf 16644104264))) (node (node (node (lf 11074117765) (lf 136349642866712) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 100063075188790) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 138000118136864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445854497302812229816) (lf 7969885235038023893014) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1695879) (lf 864776894657544220) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 981890279399964736) (lf 130303739076749) (lf 130303739076749)) (node (lf 48384216547348) (lf 16845930564) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162411) (lf 7969849213937586257956) (lf 3162411) (lf 3162411))) (node (node (lf 30238247673875) (lf 954857684640268332) (lf 30238247673875) (lf 30238247673875)) (node (lf 99517816152213) (lf 981901274113589332) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025195727) (lf 5682263784414951669772) (lf 123710025195727) (lf 123710025195727)) (node (lf 1026915279751708683) (lf 1071965575314260038) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 10537353364) (lf 1117012566435643444) (lf 10537353364) (lf 10537353364)) (node (lf 4228341791) (lf 16442785800) (lf 4228341791) (lf 4228341791)) (node (lf 60480320782378) (lf 82473304375316) (lf 60480320782378) (lf 60480320782378)) (lf 125351439925259))) (node (node (node (lf 9739988966106397196292) (lf 7822338305145354944536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 16643588154) (lf 15503646887) (lf 15503646887)) (node (lf 58829979607107) (lf 1130514568150859812) (lf 58829979607107) (lf 58829979607107)) (node (lf 3162371) (lf 855785094605422618) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 8412670146501176623132) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 1035940071326974024) (lf 7449600047) (lf 7449600047)) (node (lf 6376022039) (lf 76974940848136) (lf 6376022039) (lf 6376022039)) (node (lf 3162443) (lf 108862791794726) (lf 3162443) (lf 3162443))) (node (node (lf 48929945346069) (lf 8265123224305089069100) (lf 48929945346069) (lf 48929945346069)) (node (lf 100617327796375) (lf 136353669840980) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101313240) (lf 7305604284502109274124) (lf 15101313240) (lf 15101313240)) (node (lf 864791193341919286) (lf 7969903271426765963326) (lf 864791193341919286) (lf 864791193341919286))) (node (node (lf 12819095707) (lf 100060390441014) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744817) (lf 16442818572) (lf 141300197744817) (lf 141300197744817)) (node (lf 61030076833871) (lf 90169885884436) (lf 61030076833871) (lf 61030076833871)) (lf 702645108646051864)))) (node (node (node (node (lf 1335429) (lf 1116987275788779544) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 100062672257078) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 1130493676490096662) (lf 15235375299) (lf 15235375299)) (node (lf 2007267) (lf 8191327227616722354196) (lf 2007267) (lf 2007267))) (node (node (lf 81000833945388945089052676) (lf 1117015863091527704) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515697) (lf 1035953265466703930) (lf 1515697) (lf 1515697)) (node (lf 112713499443340) (lf 1130512369530224682) (lf 112713499443340) (lf 112713499443340)) (node (lf 3162383) (lf 107764488110112) (lf 3162383) (lf 3162383))) (node (node (lf 46731190542357) (lf 85769424027676) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645491191824) (lf 125351842578504) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123159866671256) (lf 90169080578056) (lf 123159866671256) (lf 123159866671256)) (node (lf 918817895927611416) (lf 909828291610361904) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 972878684850651272) (lf 8043600170231632674868) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953526453) (lf 1035951066711900256) (lf 12953526453) (lf 12953526453)) (node (lf 15906676933) (lf 7969786150348663422988) (lf 15906676933) (lf 15906676933)) (lf 105560230330375))) (node (node (node (lf 2483101701) (lf 8264961083723387158552) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 981884781439172662) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284410613892) (lf 1130496975293464602) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007221) (lf 96767089967126) (lf 2007221) (lf 2007221))) (node (node (lf 647199) (lf 8043591149838238384156) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 918839884616663104) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 2007224) (lf 16040845519) (lf 16040845519)) (node (lf 3211553) (lf 14898937888) (lf 3211553) (lf 3211553))) (node (node (lf 117110136316053) (lf 94562832302124) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 1117015866581188684) (lf 12148170915) (lf 12148170915)) (node (lf 120410684874907) (lf 7305766411889671651336) (lf 120410684874907) (lf 120410684874907)) (node (lf 85769020735499) (lf 12752191550) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 1286173) (lf 98963160629300) (lf 1286173) (lf 1286173)) (node (lf 34088820228122) (lf 1130480481410842632) (lf 34088820228122) (lf 34088820228122)) (node (lf 131407143297191) (lf 8191246158425383026700) (lf 131407143297191) (lf 131407143297191)) (lf 136353133191244))) (node (node (node (lf 13221798021) (lf 8412580072309605793816) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 954868679756480570) (lf 125905692565637) (lf 125905692565637)) (node (lf 126457663250566) (lf 138001997414432) (lf 126457663250566) (lf 126457663250566)) (node (lf 2105581) (lf 130851950936086) (lf 2105581) (lf 2105581))) (node (node (lf 7600842271574581133446) (lf 7822284264148849655836) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062944631225090188) (lf 1008911876761583680) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 16845946950) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178801) (lf 7969885242734605287460) (lf 3178801) (lf 3178801))) (node (node (lf 3691175955) (lf 1035922479140896812) (lf 3691175955) (lf 3691175955)) (node (lf 9002839869819446395028) (lf 1008922871877861460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123160269373598) (lf 7305577262904345001996) (lf 123160269373598) (lf 123160269373598)) (node (lf 94565516541963) (lf 14497022040) (lf 94565516541963) (lf 94565516541963))) (node (node (lf 1302559) (lf 1008905280094470196) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 1130534357481406472) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906480301) (lf 6493947549655459119124) (lf 15906480301) (lf 15906480301)) (lf 136354743804004))) (node (node (node (lf 9731907717) (lf 8265096191712208519192) (lf 9731907717) (lf 9731907717)) (node (lf 12416508069) (lf 136353132675130) (lf 12416508069) (lf 12416508069)) (node (lf 120410416455883) (lf 1130534359360454692) (lf 120410416455883) (lf 120410416455883)) (node (lf 3227907) (lf 999900282681540634) (lf 3227907) (lf 3227907))) (node (node (lf 5570224147) (lf 8265123215508996046876) (lf 5570224147) (lf 5570224147)) (node (lf 16040468655) (lf 1008922871206674504) (lf 16040468655) (lf 16040468655)) (node (lf 48384015122454) (lf 81372987424776) (lf 48384015122454) (lf 48384015122454)) (node (lf 3244399) (lf 122056931524646) (lf 3244399) (lf 3244399))) (node (node (lf 18143619751945) (lf 1117012565898772524) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 1008926170815397978) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 738667307118886924) (lf 1859683) (lf 1859683)) (node (lf 105557411708939) (lf 8191327250706466537534) (lf 105557411708939) (lf 105557411708939))) (node (node (lf 14966841503) (lf 1026920777309962294) (lf 14966841503) (lf 14966841503)) (node (lf 140750441922736) (lf 1130488178797658132) (lf 140750441922736) (lf 140750441922736)) (node (lf 110620845065368920025317422) (lf 96766955749396) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 8043483061248158040088)))) (node (node (node (node (lf 1335431) (lf 7822230218754297856024) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 8043699250522946633782) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 138001058545686) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023635) (lf 84672461881366) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 1117018062114816024) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 126451354222650) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1130534359763107882) (lf 1695823) (lf 1695823)) (node (lf 3293455) (lf 118759604551712) (lf 3293455) (lf 3293455))) (node (node (lf 83418980732527781374738436) (lf 7822230229749414133804) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460909) (lf 136354877718600) (lf 12953460909) (lf 12953460909)) (node (lf 1117015867454554264) (lf 93467615510536) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1008889888475185176) (lf 1071957878195994672) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 85231410240267290920763402) (lf 864790088797077556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 136354475098208) (lf 16711622837) (lf 16711622837)) (node (lf 1892455) (lf 972878683977744396) (lf 1892455) (lf 1892455)) (lf 136352327852096))) (node (node (node (lf 4630618117) (lf 1116992773347000344) (lf 4630618117) (lf 4630618117)) (node (lf 11611185315) (lf 1117015865104793654) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 1130511268944838682) (lf 1630279) (lf 1630279)) (node (lf 136356019617974) (lf 909828289865531414) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1302673) (lf 1116991674103791644) (lf 1302673) (lf 1302673)) (node (lf 26391299309580) (lf 8486457142587358347328) (lf 26391299309580) (lf 26391299309580)) (node (lf 745555) (lf 138003608961118) (lf 745555) (lf 745555)) (node (lf 3195173) (lf 7969759141945038684196) (lf 3195173) (lf 3195173))) (node (node (lf 117110136283269) (lf 136350985044012) (lf 117110136283269) (lf 117110136283269)) (node (lf 819754100241744018) (lf 1117018065604477004) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1126020317460381850) (lf 108860778528776) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 810742494416699403) (lf 13154844740) (lf 810742494416699403) (lf 810742494416699403))) (node (node (lf 18143888187405) (lf 8043735278220454035508) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592315) (lf 137997836353544) (lf 4362592315) (lf 4362592315)) (node (lf 2040039) (lf 118756651761676) (lf 2040039) (lf 2040039)) (lf 1008926172627337306))) (node (node (node (lf 188423) (lf 918817891968155672) (lf 188423) (lf 188423)) (node (lf 30239724199971) (lf 1035933474257109050) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166964745) (lf 138003608223776) (lf 48933166964745) (lf 48933166964745)) (node (lf 901214) (lf 855768595756744730) (lf 901214) (lf 901214))) (node (node (lf 3288473613) (lf 8486367050803601473564) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1117018064799170624) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070630109380) (lf 1130525565817438282) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3309873) (lf 891813892429758502) (lf 3309873) (lf 3309873))) (node (node (lf 6715326495144419672198) (lf 8412634126500250615852) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307680279) (lf 1026937270387376212) (lf 34638307680279) (lf 34638307680279)) (node (lf 1843297) (lf 7010438364923710062604) (lf 1843297) (lf 1843297)) (node (lf 954862082686615563) (lf 1071975470918910040) (lf 954862082686615563) (lf 954862082686615563))) (node (node (lf 6375612447) (lf 1117018063993864244) (lf 6375612447) (lf 6375612447)) (node (lf 864796144030826654) (lf 1130493675819008012) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7584211051) (lf 7453178241490100633620) (lf 7584211051) (lf 7584211051)) (lf 7517061127))) (node (node (node (lf 106507) (lf 954846691403137048) (lf 106507) (lf 106507)) (node (lf 11879637129) (lf 116555749425210) (lf 11879637129) (lf 11879637129)) (node (lf 927853687049044106) (lf 1130507971215212582) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3318163) (lf 8191246166121964421146) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 1117012564825030684) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 136353669611592) (lf 12819226791) (lf 12819226791)) (node (lf 5973385241) (lf 828744803935240200) (lf 5973385241) (lf 5973385241)) (node (lf 3219847) (lf 891813892698193962) (lf 3219847) (lf 3219847))) (node (node (lf 84122774184073) (lf 1026915280557473836) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 1026940569324912730) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 9395503116) (lf 7181492323) (lf 7181492323)) (node (lf 119856096297018) (lf 7969885260326791331908) (lf 119856096297018) (lf 119856096297018))) (node (node (lf 35736342732817) (lf 136351656132662) (lf 35736342732817) (lf 35736342732817)) (node (lf 5033730115) (lf 1130496974890811412) (lf 5033730115) (lf 5033730115)) (node (lf 16040706222) (lf 999900282278887444) (lf 16040706222) (lf 16040706222)) (lf 702645111867277336))))))
set_option maxRecDepth 524288 in
private def p30164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c0f9909305c619448598baf170a2a7c04d90b1014a17c4839848101aa428285fc6510b8e2c6c54e8b831746066c2c98911084202945a050bba0ce186c31185b92176409a85ed05f17d7039462c4bdba16e419c851861b0c4616e40f99093204e4004171905117d642f40418be117b62f7484780e503b2406a5f5c4a917d642f615b90bb930642362ef908ca1731a5c37e868ca157022c17d82ad2156414285bc1f30ca6326c17d83dd07c20da41fc490b810e011405348b1916222ec11b890aa16b177c54e50b38ca22e1454f819b122542c603390af00f605fc0e750af808a011c0e95077894a12a4669419d8cf20674856467f8d8a1b34338867f0d061bb483b50ad8d3602e2855c08703e60bec15683e1058e0da414e5077a0ee01ca854c0b9089e1a6c37d86eaa14f0bec64950a183e6424c1ee83e107c60d7418c86d70ce21a5c36280b904ce4282852c6cd0dea1bb2851c06100c6320a850c19d1869427e10882b0a11f085c1315001a002423c5e2909981c23142847c29b1941422e1518a9ea0c7194c313861b06fa40461fc83d8a003409c84b906718f60bb480081d703e607bc61c808121154006847808720ce31ec81390a12146324480080cd01aa418c8089098a0c7085c84b82ed00c219448498c3920c6098c2cf85a5194a3eec84f8ca70172171c34c86750de24244656852508ea0fec2295063a12630e484b82ed00c21b2433c869b017207948488caca003419c63d9027211e428c6488217010e428484b82ed00c2194431386230c360f741f0838b06ba4004831837d04c2035c84986c9187219e434d80b903ca32b425984af0b72329465385a50b8e2a740ce8b82a147194c17d9054a14302040418c39192242767fb82fb213700a41585099a12e0bb4845cca105220a6c8455011810e4042847d027212e419c63d82ed00c241445f2901900fe32448479099213a426c05c83e1018e404662881d903b630e48088c1ca13f19448498c3903ca1574656509d842e01fc17680610ca21a6434d86750cf21b4436482630b4a32947dd8ca70b8e0a9c15c8c670522328284cd09917c9423e8338c7b20a24064648821717ca409c84b82ed00c20d7413086c90cf21a6c847909b80fe075c84d508f98f6414480c8c91042e0bb4030835d04c21b2433c869b17ca01fc84b908f213702e484cc0dd18a1425e32884a5095242566538fbb1949423e847909318720764628509381124042848c6510ab9423e60e81db18a142364c285ed1311422e6288c67178a41ac60e50899f763362843c6a902b142160798faea10701bc0018158862f0c5c05c50818b8e32d283fc09506261a3c36cc6ff0db141f683d80b89f5f3ebc05c4ae78df61aa2571cae70bda2b8a83dc6a920f31bec34d4faf8d3a3ebc0ac43178d3e0c5c36fc67f0dbd41de003844ea0eb02040418c36a0e7038c5e85071986e078460d506f98d20ad4649506d8dfa1a9a835c05f006e03840b8906980de402e05c900b0d05419e1428cb8a0cb0a1464946b38df21aca831c653017e3fea830c2270561417e16f80610172403c34d83e30cf20f64364835d04c1417680a83e306ba0f62815d02b0d89416e0f08158a0b31bf436250578ca641561f083dd07160fe2829c6ff0d61414632a904f85aa0b6404582fb2095413616c904b84420ac2824c4af0ab91b9e37e86e6a08f1bfc34c50458d6a082281bc0f3206d410e1ee80d707c6127c10380b920161ad2820c651207f02240d8503d8ca60f6481dc3e105ea0fe2800c6270c36019c034837d200140e6338868300dd40de34b86990ce219d435a86b10412150c0d0503583de3fda819c26120631aac37c86caa05f0564037902d8d4e40ae37e8682a0531bfc351502787761982812c28107f140660459018a04703542ae50218d5a085c130901f8cfe1b3280ec57b0b95406e36680b90cfe1a7a808c6512021406617d82aca02f02248085015842e0982809c55d19d9404608281b4a01f0c4c806c0b90dae402e37e8696a0130a341fc5007809a029a802c651094e128c801ccdb1f763382800c0cb019a0f827ffc0bf01820f827fec4dd028d3fee1fc83dc9ff309447dc4ff78ca23fd604481b487b712cc2ae43d987b603441ec4ff38606180c7f8c0d307b908ae114822b0c5d3fbe19183f88687044411983429fdb07f42b24feb8336070a7f1c6371fc53fa618383e69fcf12ec2674fe5889213ca7f1c33506a93f860fb83dd1fbf03542ad4fdd8c7618c4334838f0c9d3f6e111802e9fb304c40e74fd78bca11247c54fd582aa0d927e9c6690c620e943274fd18c5e3f3e014802b0b11027604e81d09f9b055427a4fcb8c46185c32d4fc985f20aaa1b1c3c306c53f1e27e8fc5897613327e1c015005610da7e0c08b04423efe17d82aa9f7b0d3c08081409f4b103c7d24fbb811a12b420784849f7318dc1cb83529f6f03f40a04fb58d8a3ece37e86d69f6301ac2284faf8df21aaa112c0c9019e00ba111c223044a18ba7d6c06b095a11427d5c4b701ad3ea607e81429f4f0bdc3004fa5811a12b423e4fa3979a14945ea45578cd6196a2a9c55701a6154a7d0c259048e00ba7cfc46b0a513e7617e82ac9f37175c32d41af821a06ba2f1c4c3098a00ba2f0c5e10bc602e27ccc30d0c113e5e19883bd07653e5611382f904e53e4e56c85011561) (ReplayFast.packedGroup 6 0x313c0ec81db186e424c60d5079854e02e482386d097bf41e45ef8be2a183194464c8fbb192d417e04582fb055a0ac4159821120bd42ee10b85a504d142ae37d86c8a14f306c5ff8bc3213b05b40ac507985760adc63250718d72418e37d8686a0bb018485d4ae180fa02040418c3518f207bc84e47c18b8e321237bc171040d1b6632884a5095219e66428fbb190519d607680f30ce917de32884f10aba32320cec5f720ce1b64642902720020674831867918f2020c3288fbb190612a460c82e30f8231322fbc19d20ce418c14885f68cf3023432882fb056200b424280d30ce30f741c583e08bef0a6c6399027033a30ac2fb85ed200241cc1098061204e0b8c1318bd10d8a19c4341803700de05c462e4675a06a30d22fbd0670c36400436c905d07b2189c0ce837d0cea409c83c85f71932321404582fb055a0ac41ee82b3042231640eb81f703de039466f8c430956020482f45f780be0f641ae902705c61944311861b011a3eec2dc90a701aa0bec2428c79192e00ac25485a5206a2b843ec826720e21b2433c869b0dee02e418885f6a14f19447dd808d21560f7283cc651184e306c04682fb05620f7401680d30909417636c819d20ce194482e9079184e306c04690c0a0f3417436c819d2002419c81386510c46186c83c808d1f7616e48538c7921830bec158802d20c612141c590bd81a60f82853c6270c3643041be90a7217943063288fbb21860e2c85e82fb192e16945248155114142f63288fbb011a0f84855c0d303ee121401682b1192e13c464e50799932321404582fb055a0ac415980290422418c62c9035071603940ed8c4307c202040fb905f0956337a82ed067033a19d483150518ca23eec66b467581061b640ce902720020b8c83386510cea321460c8c4d1f761f042548c828ceb400414d90730522020c36c819d204e0b8c3288675056a305c637905d1f76076c63684a921551b6680090bd2182409c82885c70db242f483c84a5010a400417190ab03b619d415a905c95c72b842f28ae2a0bb0a446254675842e018415386cf0da219c433a86d70d8e417418950c387460e441ec50ab80c20b8c05c86970d3619c433c86d70d92423c8559014a0a31b6485e9027094a021480082e320a2406462790c305362f0a861c1db20d60a446325051a17a1954828829105a54146828808705661b6485e9079204e1294042900105f60ac40148211206a42fc82f90c181ca038c14d8bbea17f076c0f08c308db342f483c9027094a02140ce90010db2306c04582fb055a0ac415980290422305481a80e51826076482f46d9810a0b8c2e3821705360a445dd8c1701c60ad45ed82a70bca1b4436c8314a17b419c0ce906297bf0ad45ef5079a0ce41e463e50bb806a01ba83cd067189a409c8339001033a3064252808505c61f060ed829b05222f048358c62833b419c3e0819c8fbf32142d28cd2833b06743ef500d8dfe1a3a7ffd00d06291f7e8338c88833b409c833819d20f23ffc800865121763eec3ef82b518de0a4465a50bba04e169466b50b786ba4052859c651186a310c2d28fbb188141e67ff81f32126067483390270ca2171c83c8c350b4a310454f8c470bca15245c45079877641e433150b199ae2a7c6735079833a409c7ff85c70ca214942f28b889fff07cc8499075033a409c80082e320ce194463c8c3700c2169464b8fbb153e41e464c8c9d094a079429280b90d2e1a6434d86710cea19e436b86f10d923ffc13090ab86ba0f641f185e506313ffe32885a5192e3eec64c84a5001a17b423a430f809e029a0cec1f32126409c80082e320ce19440ce8fbb153e0c3c3e08c79193a30dc64c84ab010a41e403081f3153e32740f28fff0172403c34d83e30cf20f64364835d04cd41e60728c4e9fff07cc54f8c9d0a4a0794042806121260acc7ff80b901b2038c06f8bc317c642c44854fff8566021403086990d3619d433c86b10de21b24133826306ba002c0068fff07c2068423880c7036e121c04980ad17c51f0604582fb055a42ac0f986550ca60a4c14d82d305f63fea187c1f3033a2a7c849902720020b8c833830f0fbe171c5ed8c350f8232325edc08300c2085c8478973854e1b1c37f86d08f83409c8339001033a07cc18787df0b8e129414f808305c6195432881e50a4a1f044b982d305220a4c5ed80b90d3619e463e86c9211d2f6e0718bc68fbf020c0f98a9f0ca23eec8498c43190a337c0f28217095642f2187c083153e19447dd909305c60ad43ef830d061e2f6c6218c8519be0794030908f0956406a5f5d0790d912f6e32885c719ce2f6c0308beb0f812f6e25285c719ce020c329865117b619e4364908f186a318c292829107f22b325edc69b017207940ef8c308fbf2a7c84982e317b612942e385f70dee19e436487df191a018484747df8ca21f7c5c4908f17d7149461a4bdb81062a7c3288fbb21260b8c6218c8519be018484784ab03ca1b2433c869b17d602e254fc4b3212106760f99093204e400483386230c3616e485b8a9f033a2f6a850c4210b2506761718651216a0c3c1518b830106428c6448cd7188a423c254819d0d912f6e8458bae953f07cc8498c450caa42dc14f90bb05a608cc1268bdb0106419c851861b0c4616e4813900105c642fc66e8a9f1912085c84786c70cea1b442ef82a6953f)) (q (ReplayFast.packedGroup 6 0x194408e82750ce23ee43509093052a328c610805f18aa076c0d880d101a607c46648fb3192a0ac4830802d044231fc2428c6b05be331404284a315453ece7d990d58bfe332a7d9c4ab21e506c68498295184231540ed805f19463ee432881b5036200a401580ff03aa3ecc64a90d521de332c879849f094a121466250f385ba020c07280b90d3232c437f86d1050a0a9c10b8c7ea1df30842ff90ed896e12d466490df89e2330a86acca3192a0b7406a90d5060231fc87a8bdaa1ab0c14861c28519613ece8498c2103b6194419982b1058e029406a82db05fa31ac2408ccb198a02142528aa3a0d625ce658892f85362f2214ad0930ca60a544b98fb90c4e186c32a838106f609b4830827707160b4c49e42959f72189c30d865507c624f4184838106f609b483082948d4319c461e892f15460c261f183090d411b3e3678fb306252a8e32982750ce230f4497897387ee4152497c92f01a209d461c8671187a0b8408e86270c360d741368c3506f201841c5897305fa312461881dd07ca03943cc900f0cba12a46238a9f1881252619583b8927b24f41df894892e7018461b9075042e25cc80a492f8ce209d408e8aa3125e30d2551cc3d1f72194c8308aa3218624f41df894907160fca861c65521852a8e61e86551546430e1698277187541561848a6095472a8c49e492f84ea19c4329825d07ee24ba7dcc6550116021c16a87549313312432e8c46925f30c43388c3500c209d461c8c3d05c204740ee83e501ca29843cc8313201e0f3436d849f0df61b2413385ff0be63122338c27520aa3fcc61c429584ee0b4a13ac11d0c4e186c14a90e104ea424c4cd81ef0ce20f741be831f04de262486f898284eb047414a827507b20a861f68c3a84eb047414a8275063e40644c48c37050230d417290df17b509d608e829521c2189c30d83dd03e609d414b837c84eb43841ee81f7188e07cc60981d7018a30c413a827f20c230cc5de9027186e41d425582e920d50a5614a86270c360a8461e892f063e0c2414b90ee925f0a8461e82950c4e186c1df83cd129224bc1c590ee95470f344974309879a0efc50642a1852e424c14a86270c360dec150831f061224ba150c6270c360dec14a82a1141a0c261e68cb085430a541df8cb0852b189c30d893d063e0c6c530829521da424c14b837b21fd0a561ee81ef05290476313861b023a0c2487082a12126266c0f7867106fa09bc55190df15390a8618482a1023a0a5661d8c3121c2430c14a90d521e6212a184c2a1023a0c2487646a1878627ea185c27506f10c26313861b21260a5c1bd89fb061243f453043098ca60fd2150c11d0c4e186c35090fb212644041848ca306160a84530430b8ca60fda184c65321f2440484986270c360c24150c3c3054227ea184c30b06120acc19990930f0e1e146108c951f720ad415b8c7f18d62fa410b828f21d20aa45e48c050da643ac0b686fb0d0e01ba880d0930c4e186c32983f306f6298487fc9fb21fb0f0c65850fb98720474350865315460c3487cc3f714c143de84790f58b3e17e2350c2b32032438482a8c371876430c86a86a1109630c4879cc1302e22ef2871c1f306f9415687081ef20aa19c465050018a8e198a7dcc27704fa31ac15a8ca2935733142528cca86670224199499ba1c218560f783e086670abc156802901a23fda08ec6270c3604741dd833307720cc41958c4521260efc30a899b04ee438c1c08a0c9337424c313861b0ca6400230ac6270c3618548718fb906f6266a30ac6150c4e26ac506838506a543be140837886670ccc87790f1852230ea877cc33056a30e4876c29718750cce1e683bb077e0cca872c28d07e50cce84986270c36194c199900186f60fd45064333a126194c1998a0d0d470a5c1fb43338c4e186c150c285070104761da83b706660cc419582a10d4604748008bbd18761a8614a828f18720ad4619411d856630f45e49093184243945f490e9180a31540b59093184231540ed90e9180a017c0ac86a70d561bf437c86a10d96047480a804118fe09e463550e585720adc635828b19451a8e8728c3d18aa424c61080e102e21a8a849c1ed21251a8e875805d056601bc34186850dfa1bfc36286a3202a31fc08e8be905720adc635827519450476044865121d2301408e81b7036206cc05f8015014d43a6044865121d143ae0448651006600d45f48c0521d303fc0e581b2a1cb017404190e1200243941ee81d703e607dc6098c47186203840b881590d561be434e80b921cf129c25190511885439661d90e387160e5c4cd5001a1c207bc82a900107b9438618182f5033940060f7909321a61854313861b20020c741f683e106aa0df413789e713c2437e2f29026a00307bc3299001060619c41fc505583de194c183819d0606415286ec331079a0ed286dc17102da2fe2868c6a30dfe1a12808c32b07693fee61b85c718853e8e7d18bbc9fe743441838653202243447f98307033a0c0c313861b0ca60df40f98ffaa1b316bc30150d785ba0b7c63c4ff3860e067432983f907b209bc7f94679894e128c33c50d583e60da41f050d381fe40d2803c0bf018a401a5fdcbfb02d6305a868d0cd060619c4867c0d30bfd432603381f321914336183819ca19731640ed8c26a1930da40af50c786560d1285fd0bf1826076460a50c583ae) (ReplayFast.packedGroup 6 0x1ab417686f518921b34132415783ae3ee40ab817101c2017488286a70dfa1a0c6328be5006601ba7dcc17101c20b7c8174c6580ba05c40eb91050d561be436586a70dfa1a0c07080d301a23194817806f05da001401b8fb904cb09942cf8602a00b06ec04a4fb9993e0b0c63b4c6582e2075c0708aa385ca40ba10fcc89016a07440abc05d02e2075c0ab91050d4e1bf434186ab0df21b2c0b880e103ae034c068805d205e01bc16f82e505da001401b904b04ca44642cf8603193d055e0b880e1016a075c068902f05be0b9461c9119186d02d60eb80d301a2031432886270c36424c0f781f1016a2a8c0ab821f0702444463f8c8d189a419484f8c7906660ac41598029005a06cc24281b7190a021463283e5226e31ec89a91190df22f84349809498cb05c48329111040e43bc35d910f0df22ff434990e9012a2f8210fcaa32216087c63a900518c931d6041808509e24302632d10b02ae2a8c0f781d700ba319464a8c4f01c205c47dc80b90d3631d437d8003210d3ee688580d301a20bbc2ff8c9e98eb2a8c8858c4f02e203843474c65954607bc84981d7018a0174328827718ea3ee40b88c5318aa09f45fc82e7006603fc05c81b30d2e06dc37e868d012a0adc6324c7584ee055c55181ef03ae017463a800321d60564173907ca1ab0174834503985ce0b746514c7583de075c06980d100ba09dc34780b905ce0ba486a468f80ba40e213ecbdd21d22fe213bc0e118b9087e8858157154607c40f781d700ba332462f8c9d01c2020c173821f01721a5c34d86fd0df61ad4354912d07ca32fc13e8cac843f07c406980d10ca21a3c66f8fbb19b212a42ff8cec82af2a8c05a81f103de075c06980c500ba194410f8c8d1992317c88580e102e2327465f808305ce09dc63a8037042a41ac03786830dfa19bc3478cdf090a0fec0ab800e8d1f034c06884a1094a336467685b78b6e180a1e0c5c719bd087e55180b503de075c06980d1018a0174328821f222231fc62681710cf2419484f8c7906660ac41598029005a06cc24281b7190a02141e086ff0d1e02545f0911918f60f94170900e87831a6435b80b90782081a84fc0b520ca19e45518c4d02e207bc63f911103ae017404182e720d14196019803517c243a45fe46798ca219e210fc21f200b12ac84f900499830bbc64f4c6584fa314262bc3e50631087e551821f18ae09ec3288c6f1f7613c46364c57954607bc10f8c652216315c8324c658ca233147dd90de98af020c55181d705ce41ac1428c52843f442c5518199023a07bc0eb8085043e171c64a8c4f05de324c13b906b18c9087e1ae8aa318ae087c2788cc10b6e31b413b8cb2998331dc13b8cc0843f034c06880cb04e6180c10f8c7698af02148858aa303de075c06980d12272180c042910b09e216dc6618c572266325a89ccccb18c2327c899c2e720d543ce22e844e9547424c0f88c2d03de308405a8c191546427e06980d1206316c43014c6b81a2031480a8261213e306a05acc6b00da40c405a80e120e6314205ac0b503e2424c0eb805d22660bac8178fb902e22fe462f90e917ba01fc84186cd0dea43ca841c0d1018a4054130909f189d40be02e86ad0dea1b34130800b000a40ba818c0b503e2075c06880c500ba44cc17590312272317c0b886ad0dea1b3480a8261213e3272356c05d0d161ab48415031a2660bac05a81d701a2017407080db17ba43a488c8bf9189e05b407790152062056289cd13305d602d40eb80d301a2017489c86f90d3a1b2c13082670012167c05c8603227712ac8025139a26602d489d913522712fae5f58266a273034c068865d227144ee35d86ab226602d484981ef0c4e186c12e838101a6034489b865d225a44e62ff8c60a26702d40f781f103ae031402e865121d6315466480e102e201bc34186870dfa1bec35386b902b203b42a39132a26f19441df89f2a26b1aec35581d7018a0174328817102b203b42a19133836606dc10451318df21b8a896c1d7018a0174328817102b2081c076912c816b02d4635d09303de30840688c6aa25f17fc6175039a0721a5a895d11917b12fa632884a3094e309c7dd8c24816b07bc06880c500ba19441b090eb18aa03840b8806f0d061a1437e86ff0d2e1a3c89580b505be0b946518c950666446415882b317d200a404a912d836e06ca895c1ef18aa03840f88cc903ae017432884f119863eec66280852253128c05c512799460d8460e512585ea1852891c30914c1411e00780b9208e19ca36ac6f50da9412e6338c910116412a890c0fd223d0b0e11082c2a23f019c0fa8160a23b088416a511b81fa432288cc087058a0ab288bc49f0db2323c88ac2f70bfd42e685c80b8a2271a6405c511181c23132887c0f101de30d48498c18a21b32441d78ca2a217022c17c4be7836e06ec1878be68587022c16182ae9f7305b47dc5109a0e2081a883d0630d2144160798158a20712fc2a1852aa20307bc87fc2f507b943f65bd846b167143ee04182a4a1f30efc1f350f38d3e02e425184a720a23162877c05d01c2076c103815915ce1ae2830cff701fe424c86d8bf51f7305dc60a430f810e03a4165830e85f3089c17c82b09f671bd433e4c6ba126034c0f885ff185a2a8e32e8c2e8d430fb41ec46718d3e02e214acc3d2126308213ad093187506c61958346823b))) (q (q (ReplayFast.packedGroup 6 0x102483ec0e90939332e8138ccaa0ef00cc04c504b81c231622d0c5a10c2140de32e8ce08da7418c369501b80ba401e87a8402a00b167c2fd45e1856e1782801c0711ff705a40b04cd1896217fa660c3030bfd31f604582fd056200b432884b1090931ae2cf840298cb0bf42ff4c2399da13c461746938d2632721e0cc2f199603cc1d781a4855319741e0421b8b8e149c10d82a8984330b42928c2697d328145f44c1f8ca2400a5f4cc9505d2332a5f3cc4f03722ffa5f0c11d1ff63122570c5c708e92a8e1d68610940b0b9c660435f86be184210ecfbb19bd086e10e821b0c211b860b890ee816b419c05a46a182e2441234ad07719b6128467045ef8d2e02e22f0c3e5075e24d2229d03905c2325205ac0d301a217fc05a4451842e100a0abc0d1018a084410b8450816b055c0f980b5080b101417682ef18fd101664782eb199502d6674827702ae07cc2f080b50ca210146468cc9188e114c64e83af0bde12942548675a112337a2f7c453193a085c05a8c470102075c06980c500ba194405c86990d361bfc37d86d10dd60aa42e38cdf1f76121466c83fb081216948798cd088a702d4623808103ae034c06880cb018a017432882b1005a08442428cdf094a100c2cf85a508a63362202c15703e6197466343b18b8e2a220abc5e102ae02d40eb80d1018a01746098c19185a020434a8be90762306c158802d0bce30bc17684050806038c06d912b1839101606980cb0b3e169422c8c248807406c13143b182ae034c068912f02ae306417285e1185a2fa405a8c130102075c02e86510bde309c29285c715120ec460a80e101721a6437f86f108ea100c20286108bdf02d4609808103ae034c062805d0ca23eec2428c2507f610242d28c2308ba113c37586fb0d3602e40708c148bc3055c0fa81f7184230542f08c1f07ca0a5c60e45e182ae07d460c8695016a304c04081f718420bac60a80e10c4e186c1c081d701a6034402e86510bc2098c2cf85ef0c06307461785a5184a3eec61384a501721a5c34c86fd0dfe1a3436886e118360ebc2e382a88bdf1a5405a8c13010230840eb8653060e0fdc82a85e7185e17bc33a469581a2031410882170562306a2f0c05d02ae07d40fb8c21016a304c60c8c1501c21a8404082eb0c4e186c1c081d701a6034432986cd0d8a1bd437e869f0dae1a5489383f7063241542f0912e8d2b07d40ab8c1501c202d46098081183207dc61082eb03ae017436686f50d3e02e436486fb0da61a5406980d10dc2306c10b83af055217c489746e1816a07d46098081182a038406880c5055a44641598aa317b11a8604082eb03ae034c06880c50ca231ac36686c90dea1bec34f86e101720f441d78c1b056200b42428c27094a44ba349c65d193d1a1e15982ac8ceb0bb402e80e301721a5c34d86fd0df61b5c364831904c617742cf8ae28bcf034c06885fe88a30ac4627415782ae317210fc3c3226d07e63288a05079a29620abc21f03f2055c22885e706ba1a8463e45e788a2087c0fc815703ee323433c867515c202d461a817101c2075c06980d100ba441487786ab03761be45f0869d223202e463c82e90bfe323a228c1f903ee087c0ab80d301a206743018c8d0b5e13c4641415783ee05c4070805d02ae114434986b90d761bec37c86870d921a7436e806f01a60344065805d0bce412c65682e5211e13c42cf84571949179e002800101c2075c06980d100ba0b7c18c80b904c6179c2ff8ce88d27075c0708171041a07dc2a38ce688a3055c0b880e1016a075c06880c504ca1a1c37d86b90db60834103845118720b7c18982b3056a0ab461b4451836e07dc0dc81bb0a8e32b45f98c0f05be0c4c159900682af055c1ae81f702e2038405a80d3019601743508c3b197e0204079869318d200dc10982650d061bf4337800f07f613c42288cb28d2702d461d808102e203840eb805d05862f9c649903705ca02e425184a720a232d2132c05d200907e666381d704ca07e40b880e105d640ba0fcc265029a02d40fc821f02e203840eb80d100ba30d463f80f3220a1a4c87786a917c206dc0dc86fb17fa1b84803907d18f20b9c353c3af07a109960a680b503f2087c0b880e101a201746328c3518fe0d7c3498be104ca06dc0dc8bfd200e41f435380b5186a31fc63c83af17fa31f4329865507ee0b4c1a88347133d41f6159805d22320b1c63d8c6305c200dc189806f0db3418c36d42658d262f8405a8c35043e05c407081d701a2031410382650d760f241d786f918f21b74156911905660c4c63d4693816a30d4040821f02e203840eb80d1018a06ec10382650d760ebc37c8c790d260ab4159803301291a9e04081d701a6034488c830f18f2318c17383af042a09940dc8bfd200e0acc15285ff0da2323c37f86d92225099607980810d4e067a10fc3e3043e0d741ec826518cb0d84663407580ba01d2353c6510d621bfc35b82090abe154a132c3e3043e0d741ec83c318fd087e0b880e1016a075c02e821f02ae30d404091050d4e1aac37e86f90d061a7413280b918ca318c802c03700dd319607080bf018a0174037803100662f8418780a718f60b1c86b4aa380664012132c679191a07dc63f83e5222e31ea0abc17101c202d40eb8fb902ae30e41328c3305862a8c61b426582e2038405a81d701a6034402e8213205e) (ReplayFast.packedGroup 6 0xf940fc46758ca219d25f4c39106f11f06001865119d212a42528cd71f7633723bdd097195d1a860018c9b0783127c63e90f5221d000e07c8003033a000c07c90568007331c00183c10b420ebc3288a890d4233a2001cc8100050f0686f808100ba430407c80032216114c05c86990dfe1b443588c81198e16840408651075e1dfc0d281a3001603c40db82a505660adc15a8c0d17e231cc81180530186029a001d0df2182020402e8be9080a02e434b86990d361bf437f86fb0d061b5c35886c919ca31b466385a1080a19441d78a8920a2000c3e08c8e8007437c04085a1075e069400180ed0ca21dec05a805d202a423c037835d212205a40af83c098db331c6728be919b6323c6368cd899b7339486f808100ba2fa420280b90d2e1bf436b90c10b42326c86b912d019a03542cf8cdb212319442f685e521222a2266dc45719b544b604580b90d2e1bf436b8beb08060d74108821f055e0acc18950d78116435c8604ce597d216846725119855e0acc7ff50d78562435c1564ce58c36188c21f85b90ca232246728ce8a1bf078c0ec8c5497d3437c07c90392182168432886270c36194c6448cc7042e078c1d78be9056a31cc148837907e6087c52c50dfa182322464d8cc705d6022c17e82b1055a078c86bc21105662fa2860c0f9195542563289094a1230efc18c4cd98cba32325f4c08100ba02e434d86fb0d921684807826106ba087a570ccaf0cba32b2350c5df151516de65684f118390ec620290df204d087686b82e518f503ee2bf85cc81f302d410e910b05e603e424f85b70bfe0ec466584a501f50ec689d85a1016a0ec454f8cd68b6f127c25080fb8b6e337207cc21d05e602d488c821d05e6442c04080b500ba03e41f0835d06e2409c64d82e901721a6c37d86a900ba31743508c2a81f303e410e82f32216168457085ff198e03ec66c4ae1a1222b845f48cc70cba0ec25f4cce915c312d466b40f9843a442c05a865101f2445489684f10aba430207cc0f9043a02d417983e106e2442c2d0808100ba2fa4813912d09e243042578c9b19ba0ba4570512d81f2087405a82f307c20dc46154ae181722b8489c869897d344f4378c4f1185503e607c8cc7225a087417980f90bfe03ea07cc21d2216020402e80f9227a2fa405c86990dfe1bc410e85a10102320467384af19162b8466e513d896e339a07cc21d2216168402e80f901f6331a07cc0810ca212c466e8cc701f2326a88cc1e32231336688585a1016a19442ae83b18ca2336464e8ced1f760ebc1d88cdea25b02d4328855d19cd2b862008ae0a183430464e4b758a8e2dd207cc3af05ce2a2405c85c90d321bfc35880f90349318e2ef9026843b087417a80b507ba0fb465c4beb97d602e2375c2e52029087666380b50ca21bac24f855d0ca2318c89d8ced0952129410e912c98c7127c88a46eb8dd6318c2d086510c46186c25984b71916424464485b919c91bae375911517cd33962d28b830bbe2e12375c6eb17cf339c07dc65d19d103e607d80f90c211bae06a81e30b42020405a805d096212d466e8ce71912335c20082eb01721a6434d86ff0df61ac4375900509e2113c615845f17ce339289cc6ff0de144de04582f101ad44d60468480a267017405c86970dfa1a0c0398005080544be646865d191d44b666c865d19b52f9e06786270c362f9c0b38161030e0de25f3c1e301aa0324040802901da03f415881a503420ebc5f3512b9996415e18180b520ad44660cc81d9217e31541b883e0a22f194484fc08d090916862d0909f21e7150433150df85c60bb463d49fb8b8e27ea848c4b319ad168613b85a0a0fb01a417980d6953b337467485c71539086e368821a953b10fc311861b153a3222667c08d0ca212bc242840907f600ac01082e7010202d402e8c89199e085c01c845d00e61a0c37e866f0d8a003c80a80f101e60d746068c2b02be060465c45a18ca2427c05a90490b4116de0468651090a102401084810caa0bcc83e80d68b43427c05a86510b42127c2ae4301860216da635c3e514c11f7e02e8c6a8b431684173808103c6017405c86990dfe1b4488c821b19b911463ef845084370ebc1738081043540c625b9023860240c27fec4b70bfd334e328855d191712dc67445a1a13e168432880b52091168684f80b521e6445c2d08c81a216326a631c0b52121168688c909f016a194464d8c630b420f6c66945a1a13e078c0408c6d0a4e1682636c0b50ca20f6c64145a185de017405c80b50ca2408c04580b50ca20ab415882b3042208841ed869b0df61b2434b86fd0d7a0bbc02e8c6d006e08ec131826106521682631c08b05de02040f1805d01721a6c37d86c90d2e1bf434180b5087e318c64287df04c6099c108800506ba0d84158806f184e033486f4c638102017405c80b50ca21004895902301161a6437f86730d2e1bf435e86830102017415682b10566005c01482110442318c01b800f00de08ec03980f102d20d0422f845d17fa322c7fe8c80a257022c02e80b50ca216942ae80d5056208442015119a13e43cc6745117953e1a52888c361205d443e66b84a119b9441617082eb18f543d617e90d8a1e7194405a90ef896e1572860cced21820ba4254808100ba085c2d28402a1bf05a40b24a9d8b72169454e50c1a0ce323284fc54919cd42262e28610a10f)) (q (ReplayFast.packedGroup 6 0x442c2db805d0d2e1bf434182c70b8e32045ff42c78d2e1bf4341805d1902304210fc4510b420aa400180b50ca210142fb9093043e079c25383db1849087e15485a108a210142fb8651011202d40da80ff01f2424c62285a1080a0aa422885f72126189c30d83810cf2087c2528ce8843f0ccc0428651011202d40da80ff01da03e4849805d01721a5c34d86fd0df61a0c3548cdb0d26087c8328c1918e62ff210fc08500ba02e434d86fb0d921a5c37e86d70d1a0acc001811d062a403c2ee821f0806099c235800504260d8404c8c17058e2f62349c05d183a300464b8c7a8cf3194404480b5036a03fc07690930d5640822fbc003016a31245f08c391886310461a8085094a17dc54f84a68bef038c0458003023a017405c86970d361bf437d86830d9217dc609836117d609842ee8211223117de07180030bee03f45fb905d02ee30c22fbc06b0116000c02e85f704ca01bc6198031007208840178407187d17de05a806b1ff511462d082a900060474228910b17c2424c07c848119b22f8421f869519ba281402e808501721a5c37e86b50006047484985b70ca2022405a81b501fe41040db8c9b0b8e436c63083e5040d16de6678c2e8903329c64885c7195d11460018451094e322c4c444518552168420286790ca2022405a81b501fe03b4014909301f21a842ae85a1080a0aa433c8089212603e432880b5036a00a407680ff0d4217dc2d082a9080a19e4849869301f210fc34a84510b6e0ccc15984808d27021461384f119bd120621f861b0c4616e402e8c23201e3ffc2d290b5077a2faa228c6790112424c07c8651016a06d401480ed01fe1a8421f869500ba1204349907b01061142350c0d50562339233cc43f0d2a000c6248c43186a19e40ee8c308cf3169404280031872038c02e8403042643c461945a18b42408c2d089890b4202d4328855d055216843508cc70112424c05a80f90ca206d407f8c0905fa441402e86ad18f2419460c8bfd191a020c0b6867920d11ab615485a10d42331c0449093016a03e432881b5003a03fc60482fd005644148038bf508b2303410b808300ba167c3ef908f09461b346168c0f0dea0d840b686ac9813441430185af190626245facc2517ea3022803cbff17ea306a663d105000602d43288c43186a15740018c4121ea30dc10b80851872038c2538c4721ce406a291c5230c211a862d090230b421a848498989055203e43288089016a06d407f91050bfe0bf42408c45990a30366138c0b17eb0d840b6902e9313000c05a86510aba129a240c4010942021488280b52126017405c86970d321a6c37e86ff0df61a0c33986c9090226242fbc5f7183126263288089016a06d407f80ed2126017410b800f006a2fd41b090148903194404480b5036a03fc8498bff1836120463c46a18b42000c62190230552000c61c80b50ca215740018c350bfe0bf461b82170942021417080e300ba129c80345a181aa032432880b505e606d40149093019e16842d886a088a740e42298c908d43189c30d8273050a0dea2d0c0d50192194405a82a905e606d401482b101fe03b48498003096e129c13b849f00ba4414350808301721a5c37e868304ee32246158c0d090305b482e42f380063112154ccc70b4202d4328865520a20aa488582f313562f840468481090a421c83e42a9a0a2000c05a8651055226240468fbb090a310401581b493130aa42d0840520a202d4328898913561574848502180ba30bc64f8c8f03ce0d848108cdaa1230bc400184a720f61aac33ac65d0ce91aae3288089016a06d407f80ed2126000c08e805d010a12942e38c7917fe306c0b6836102b21aac37c869d01720384627507b8006129c3288089016a06d407f80ed2126017464f8ced19b6020c89d86ab0df21a7483d80b89313000c05a8c4117c201ac04582f1055a0c8406b42a9a0a202d4328855d0b42414400180b50ca20aa4046848500563fdc4c442a98b424144001811d016a1bc44d582f10d260aa4611d093184541ee0708c60935719444d54be180062f8282bcc1b0dc2313a828d051191703540648003023a02d43288c8b095e311466e81b50b8e00a41588c9aa0a316845f34ce5893e000c08e805d0d42020c05c869b0df61aa466d85c7190a309c64b8c0a99b701746178c11192e323a350c49f01aa032402e806d0d4231e460d808506c202e483d90a699b3079c6178c27199f171c60d4c9786c24272378c0031311168617b8003016a19442d08c3d011241040da801d01fe1bc400190ed052926ae0449041036a007407f86f19356035a2d0c277222a000c25b84a7096a127c06485a105ce020c02e80b90d2e1bf434186f1000602d402e86511882424c0da8c2501fe3024640c03518e705b403749ab81d207523bdc6e70d05168688a82f7019212d42d080030de3311489e90930de1168600180b50ca231042d08c968d43000c05a8651188632642d0d09b0369129e0f381eb185a424c62340f981c64262001c27701f2129c0ce8003094e127c66044a7800603e42d086510ca61a84253877b13560ebc54485f107ee3184636c3e514b126ae00184a70ca226ac6658fbb0952335a3e0c55d1991129e3508003016a194466384a719ae3eec66e84a32161129e001849f204612842538cdd199e339a0fcc21f03f11a8635087c097e3) (ReplayFast.packedGroup 6 0x1bec364828f04c2084c63b421d80c2098a10dc08b0caa413415641a38ca60aa41fb8211060a086c0d182a500ca087404380e701ae12cc64d83af0629087615482110ca60fdc10d81d1043a068c328855d075e12cc18aca9d19ad08763288c9f189e2f8c1f281bb11b2233c10e88e0854b000c5eb8bc3177e171c1d78c6a83470aa4108865307ee0eac1b39105034644ba10dd1050ca2120463d8c91221a32bc3c28a8914c219741e1821b195a1bfc3638a9f21763292108c2a505fa022c15682b3055244140f18081042232146538c5900c20f9407283c1201d084615482a505fa433c32a808b05fa0ab4158822105b2084400f82b3220a078c040800307820c5425b80d701ce0f6c5e24315a20a078c0408cab07b6039c06b84b52146322404081e3220a0c5434d86fb0d92401413143db80062f045df907300c20f9480742a58bce0aa415283da80f7019403d43db99320ebc65386510ca60fdc62c83e521de0ec63288a590a92337a1d6c69d01710eae32a82d503a20eac1d783ad0762149462f85e117e50ec63288a5912720f9415b8bdc875b19446288be5195a06ec29288d0875719446488be3189e32740dd83e50a4a23621b3c0030ca22f0c5e28bbf1f460ebc63642a5854a31e41d782a918f6194432983f7189a0f9452c852521de3232179c52505360ba6313861b0ca60de41f981f8854b0aa413b91050ca20ba487781a381ce01840f1808119360ebc10b83150d321bfc35886d1054a0acc48582f3036e068c0cf80f318410c566558c5d19ce039489442f381ce019448581cf01fa05fc0b042e98ca60aa41fb86510caa12640e890ef0caa0b5432886530ae6326c1d78ce70a4a23445398a8314b224e4049820317b90b1e1d789fa85530a6413b42a1897e3e7a14ac00317ae19745ea427780062f4213ad0b90131087e46083c3119d08761d68527211103e61d58522816b0c7406b4003816a087c07c827505fe0f741f083e306ba0dc40018277217e087425789aa84ef09dc001c21f04ea02d417f83e106e2442c001902684ef087c0ce821f0606334213ac2f304ea087c13b819c800703e4001811d218a171c8654277843e02d4328830307ba0f841f1835d21de08763288089016a06d40769041036e424c07c821d0dc207a462f421d982a077c61640f984ee419c07c808d016a194413a821d036a00ac24280d5093e12c41d882a8843b03e413a821f000630d461c82df058e067207cc21f0006047405a865101f2442c17f83dd07c20f8c1ae8371043a412c14a8089208206d40db80ed20ae171c813421d843e03e405a82ff07c20dc4885821d0ca20a8404480b5036a03b482081b7043e0f841ae83dd07c6415c17490268543000c5f085ff182612dc25a8c4709e2310210ec21f01f202d417f83e106ce0f74329821d07f2194404480b5036a03b482081b7043e434c17f83e106e20d741ee83e3221601a402e89ab20c2415c061849f0106410c05c8bf9006a1a3a10ec21f01f202d417f83e106ce000c61d40f9843e189c30d821d052a424c07c9101224a0fb41be429581c2000c618421d843e02d432886270c360a5416d83dd07c20f8c1ae82a10112424c82081b506fa06dc01480ed07da0ac410e90568543087c05a82db07ba000c61a82df054230e214ac275043e067414a849f1982087a14ac21f052a4384154c651011202d40da80ed005241040db9093043e01741ee83e105620f8c1ae906120ae020c05c86970d361bf437d86b50d52081c0ac8c14852b09d410f83bb000630e46218c35052a129489542958006310c042821f016a017405c905f0d362f8461b86fb06061b2485b83e084eb087c00180b50c4e186c17a83dd07c20fb413a837c843f000c05a8651043e30f40449093036a00ac14a8cc51f7612142d08cc2852b000c10f8295187a194404480b5036a03fc602816d055203e4875811d010a0c5463f910b192a114c2e38ccb07b643540f4903119910f6e24f84a10602330a18ac003043e0a5418a81db18a90c56154821f1946000c14a8c3d0ca2022405a81b501fe30140b680f920ba1a0c37e869705be021402e80b9093e128c3e0421f8552000c05a8651043e0f6c034910b08a6114420286511f7602342338003016a0c5460f8c41036a00ac24284af0ce90c56328808d016a129c18a81b5005612142d0c4af185613c46734315800602d43288c13062a13c42ae8c46894f000c05a805d212630e483a8c4901c612a405c86970dfa1a0c18a91170056102461f803908ba400a228c4b120450f6e328821f000602d41ed8405a092129a1edc2a9220a194410f8fbb011a119c00180b507b642546208c8301c6424c0da80ff17e90f6e154821f220a0b1c328808d016a0f6c0da802b090a12bc5f343dba20a0b1c233800300ba312461c8c35216612a40718315222e102461f845d226619fc0048262862b12bc37842c78ca23eec00180b500ba12c463e9117005610247fb8c3f1872310461a8c370072117407180730d061bf436290f6843f000c08e85a1043e442c5f0909319b2168410f910b17c2194404480b5036a03fc15480f92126281402e82c7184e302c64c803502da020c34780b9093e44ec2ae8cde858f168410f910b17c2194404480b5036a03fc15480f92126281402e8085058e02e424f84a3094a404a163c003023a)))) (q (q (q (ReplayFast.packedGroup 6 0x19fa343c1db20d51a061708c56862b076c18a467d83b63ee233dc07f20ed19e61728bda80e70174039406f80ba01ba038c05d00e1067e040819e84c30184130409980fe0262153c083054d068604081a0834b02040d2444f80c6113a04ac07f012911ce042847284d30184134426780c2099a0acc05f02b111c60428470812f01fc04b4475810a11d22f0c6fb0bc119de37d86c08bdf1bf42f743af8dfa0eba33ac6fd0ddd19ce37a86c28cdf1be435d43d18dfe0f42327c6ff0d7d003e340800e8bef19f400745f18cf6003a2f0c677001d0f46339800e875f19bc00742f381c2017417942e7875e078c17383d08b93018437545c581e6017c82d45b781163f222d0c08b1f7d16760298fbc88fb023423e40af810e02ba055c08701550d5e31b835686b318dc1ac447f811a11fa241c08d090509ce03482728563022c15842ab81160aaa156c08b05590abe04582ae89c318d4270453b8ca214ea29ec6510a7914fe328853e8a73194429c415f80ce057a0b3c06702cd02a604380a8814f021c05340ad810e02b20b0c06702c1149e319859c89cb18d427244df8c6a137a271c63509c50d5631b835486b718dc1ad43538c6e0d4a291c6310c9d06be04481ae835b02240d641b3811206ca22ac06b08a9115e03584568303060488d44a7881e3eb2251c0691f2912160018bd68903000c5ea446f80062f4a236c003179911660018bca88a7000c5e2445180062f0a202c00317810f6e0018bbe8763000c5dd43ab80062ee21b3c003176d0d7e0018bbc862f000c5e443098d9e0a9a182c5d30cb50be60c082a485e7442403742a581fa058e0338162851f038c82e416580ce0592141c5d705a509f617080e507ca0c4a13ac06b08b1086e15d823a83f3030c2ad41b59dc20d8471f41a38dca1bca07cc6fd0d5d02e607c8cb501f232c40d182a901f20ba404281990c4e186c849837b023a194c1f981f908da02e4885827908a606d42298ca118a6079c02f80e507ca41bc80741b5810a424c60a8c1d05f20f9417940b9834603e415482e9052602e20abc07f01be0aec01e809481f3068c15480f900062f341418c85051e31bc1098cc5220a424c613805f06c2098436286fd0dae189c30d8381194e066408e865307ee316407283e513da0c4c15182b30666326207cc29b01f102e632983f721260a94313861b070203e40428199023a44140fc846d08de11ac17c81e7036a034405f821b18a23134625836102ae420c36686f50d3e19f405c80df04fa03bc184421b83ce441484982a5043643a418b80e507ca02e4807869705661bf4199890b0d6a06dc1af421b860a086c13a83e517be403a13acbe518ce324415c803d04e906d684982a5220a0be40448651036a03b407f8367189a312c5fc836104260104130800f1f661b321b3c651011206d407f9041036e079c8829093054a0c5c07283e50172403c34b82b30dfa0ccc35a835f840e05ac5fd82b517fd0c5e1528c7b1802319c893821320660c5217cd093182a307460b81dd01ca0f9480782b3056a0ccc60d40f9810a066408e90930112000c313861b0ca62f245e28bbb05c2017c0f383f720e62efc07c83e506660be41598381201e11b45f842f3a216018c3cb8c2505e616da07cc0852126000c5e2907317762efc02f81e707ca03e45dc80ef02d60c5c0f88bd5094602e434b869b0dfa1bec35a86a9041a05641ae854303f10c5e00190931776017c0428651208206dc10386bb0df21a7405c849f094615745ea40f980062f0c5e286510caa43a407f8bb705aa3fdc15b893d128a07c449a85c901f22f5218ac0ef02d60562184c041001d0c06015801508750ba60018bc6854b017c0308c188347000c0d182a5177a0a0c61d42a5854a430c0d142a58ca60c041fb81a322160a946538c5919320f941d78a61076240c41748ce0860b039406e8be4854b068c180865307ee0a1c8858003178a0d9c81882a48603068c13f827685e712d4180429581163e720d1c1a31876000c14d8bbc8347068c14a42c7800624ba14ac00312e5098e17e8602842312cc2dc41a384220aa488281e30102189c30d865307ee068c06280d104c632146538ce118b201841f280e5206e337c0fa8381184e41541b089ed075e17c42ef8c990d0e0c5a131c1a301a2031432982a907ee0844001826303ea0a5415682c7177e0a6c62942c78566189c30d838103f2149c88281e301020bcc1f280e520aa11b418485c5060a30641af82c68613323c182c061201d0bce313861b070231ec6579127058e0c241df85df13f90b1e0fc8527060a415214ac6270c360e0432983f7220a0a541798c4d189e318460a8361058d0bce0fc852703c602041f280e520aa11b42db805f01721a7437c86e3062a171c2e28c7906c20bca18ac1e3191e327c1b086a6852b1204886912284c70aa4108826315c1068e1548211220a078c0408651034632146538c5907ca039418a903719be157424f8294862b329c62c83e519c2194c1fb8c99075e2984174c5df14c5068e15481a31956098c1748c5c860b1714179caa313d90ba68828c8901ca0f940f180810ca2334c252855d052b018404580d5055a0acc80742638552084414a82e904c644ba174c2f318bd098e32983f704c61974673426381ca018488281e3010233b489d852501720ba45f8869b06ba) (ReplayFast.packedGroup 6 0x9343c18c590f111d2e03e8087011631823a2c74500f91d26043808b0baa095416b4745810e022c18f873984920b42396c24906b51c3633485110a4501f6386807d0e8a021c0458d9d1e060adc15c8f19051a3b12392c5ed1c8d1c3603e8c4d0eea32143358c5119221c9438685230e721d52386c72d011a008c00980890a1a144c0a187490e1a12ec08b81550f6e371c6e685410a4a14f43a547398192031c06286390ea2180c1f085ed079a3cf2392c07d18a2031c062808b0e4a1ce415183e1079a3bf2392c07d0192031404487250a42066c2ae85491ced1c9603e866b079a325c151808d01121f0c048853d0a7e1ee42a084b90c3e1edc29185130e49325e19883b2992b045c3824c918eea032406380c501161d643f483e10bfe31ec3f24c8f866232361e68c3a99130aec6c34c8599121504642808d011214f2645cd630912392a644c77500fa032406380c507c2156c1e68f3a990b15242a387be990710048234c81811a021c2e9849898ff140c2b247758eea19a403e80c7018a0f841fa4c7b879a2ffa63cc4250b1931de2ed866098e7378c6ec81bb1aa501f61d2807c98df04641a34c6d86521f1a635c329068d074e043808903a51f1e08a83468f7708dc86347299bc206ec6a84091811a02240484705897613fc267407d8f1e01f4382873d03361f1c3ba8331011a022429e853f0a8212e426087bb0f6e1ca41cc876918cf046c1a347b782aa13fc27a47058eea0cc40438089072e1da40e98111068d11a62bd82a308d6174203ec087011201f40e8873c879708cc8634091898214fa03ec07d012206dc04380230026022c04483a3072e1ca40a08769022a353c6e982b91ba902460db80870046004c045808907460a241cb872902821da408a8d4f1bae0adc6ea407d8eea0cc41da83c907960e8c3ac8087011631843948759036e1c141f1808d010e01f4011801301160224144824905aa05043b485d7022a1f943db8d4f1bbe375c0488469201d318618f82d098bf16a43174c5d833639ba3b7c3cd077e1dba629c33118a531662bd858e9897021c0448c479896311c6f281bd1af5312e6258e5e98af0a2c1fc4c558c6e196a629c19b076931460438c4f81120742626c023018a059a625cddb037e35b2623c1b9037635523bfc5450efd31168168158987f01440554c3d8bda198261dc2a3076530e6116822f0c5d30ce04182dd0ce10ebe0308213075d30c675281bb1cf130be109823a985b0e64615c13306b5309e0f781ac984b12d422b4c23805630342f181429843012403d4c1f8846164a60ec57b0b21068e02b86e4833f0c341f3400f8346003a079c1e101e6067a60cd1070129305e04582fb01ad3056071806e9827042c7fa4c1187a21a12607c215057243ea606c5850c7a18ba256c1ed020a059a13ac4ad04e9302e31d83890a453026049848c980b0b34600c0e901552ffe15185df1e292ff61e6866297f70bd41f04bf9896e3e9a5fbc4bb09f6133a5fac5790b1d2fce289857097e30c7c1fc4beb825e0d525f3c24906a52f9609b839906a92f86334865a829703fc0d64145829600540a24bdf8bbe1982296c081010a14b23edc4c109bd1f6604280830fb2173c3ed4bdd8cd22f6e1d3852284eb103c13a4bd988463f1a5ebc6510cb510f603f8083058308dc1604435886a006421e4bd58c56149a5e9c4c109c12f4626084e2876f0efc1db4bcd80fe020c15f4bcb814a07525e4c39906b52f1e21684e2978b09441ad4bc386520f0c1b24bc1885a149a2e7c5df0b9d2efe19383468a5b151429649ab810202144d54bbd85f60f725ddc41b0b192ee609d84e2976f160c2c0802e95c3130429c4aa3827a0d6254fc13109c10afe18682be953b046c0e34a8984a20d4a541c3a307f1298e319865a94c318d432d448b810a01fc2454a05810a020c4f649fb863e0fca0e2c08100fe080c0e249ed8af617424d5c4bd0a5d185617d8614801342b4004821c9313021425285ee8ef7027406b808703a107ae02880a883c7078c0f0877a83c7078c70e81e91cf5078e0f381e303d638823bdc1e503c63922039c44f0ef601ca4b9c045015125160f68105035924f62eb849a835f14cc0d7492f818603042ff490b821606b2467c3e503ba0bca460c1e706c2056234ec0e305ca085c34e47df835a40fc08685388f8307cc0b04797897e13ca3c2c5210ab91bfe2c4862e8dfb104c208862e836b06d479a42e7a2620b9a37dc2991a551be610982652056098237ac33506a51bce03381f301ad1bc62bc85908ddf036c019806e8dc707dc37146eb8286052c08083528d6f03f40b342098412025c80686b68dcb103421d46bb896e1aea1b9c37306da18ba371c3031f551b8625984568da741c410446d1880e1b3e2598fb08d9b0cac1d946c9818202fc1ee42cf859e196a362c02d08711b0e19883b48d8317bc82246bf8052096a35dc3030c011ac615980aa87af0d741eb469d856e00cc34e46af8446096a356c029020e0d5412d46ab8b3610ea354c3e307ad1a9e0ec81b9006a0bca350c59b0d3f101c21d469d854e1b4c037440d881a102c317469b8566029a34cc06f205a171234bc30307bd1a5619483448d1b0b7c06f803d05761a321bfc0fd02c10dde1bb862106fd1a4e133868fa14a113a184c2dd06111a3603f907e88070184201467f80c6)) (q (ReplayFast.packedGroup 6 0xf5a369c1710da601ba04cc2bb013103de22e800f01ee019c2788e4a8c970a5c79340f78e3e139c07b84dd19ed03de00780f709e2019c6e740f780d603dc70544598426098207bc06b00ca116438f84e709ba062c07b864b0a3533be1518f96980f17942d34a638bca1ed61e186608f3f14541d485168e3f003c033871f09e2390238fc06b1e911c5e22e8f4089cf003c03380650f3e1c5c38f84e70e2f01ac03280670e2e35023cfc06b00ce1e7c3da84e91c991ed60358f868f3f019c22f84f11ca51dce06680cb0cd60f7a38fc4f11a091c5e2748d008d0f085c2014535846e0d2a007cddf001e14d434385748d3300cc34c468780d61a1c3838f4900d60a5c794470788be376c7ab468780d21a1c22f8ef50df319ac06680cb00ce3ad4729867d06ba0d841ef8f708d0f01ac7a4871f0d0e0b7c3b980e300d61be41488ed68df305d437c81e722211be6333866b019a032c0358f6b07be0e44393468785be1dcc07186670cd60334065806b0e2e1a1c75881750df20d741b083df1ed51a1e16f87070d0d1dce03580671c991c5e16f80e30cce19ac05b87730e2e1e7a3b9c66b019a032c03587731d6205d488886f907af0f5c7b5477380d6019c713471785be038c33580cd019601ac03383e51ed60f7c1ae867d0df205f47274535801e01ac03285351a7d168e1c883de8a6b01946a3806500ce13ac68143ab80ca34b20a8c021002218d4319843a81ef137407b400f94c601940078d4881ef168c26e8cde801f377c2b58a6300ca09dc5e7865b0ee6298c03283ab1a5a33dc26e8d3d07fa019c6818d1103b601a468d80cd003e003c2eb82ab052e0a4468f8d231a2e020c10b80e50086111407b400f8ee6298c03283ab1a5a33dc26e8d3d09b219340c580671a0601a468d80cf017a00840088c070a4214d409e83510152345c67780430426003c23f8d44801f01fc1fe805b0942122438b847102a2003a29ac065003a00440a087b51a1e14d40e58d45091233ba687c0cf004211fc29f4cf78c9a062c28d4c07819e032c2ae477380ca298c03580671a020eac694818b1a1e193439380cd019605543b98c070f3e0a5c69083e507ba34da603c06500d60e2c6944a639bbe0eac6eb806b00ce298c22e8c070a1e14347268eaf02e21c9a603c45d083601ac033801d0022372c726818b028e050c7578351036e03840b881db19ee3b52531c0031bbe0eac6eb8021002237542b58c070316143c79f843b19be298a603cddf1bae0eac6ea856b000600840088c071be63cfa603c3ab1bbe375c6ea856b1bde301c6f28003003a00440a381430c6e0d440db865b19be03840338e4b1da6076c67b4def800600840088ead1d3a137421d8437031637ba6eacdd51d6d37ce26e843b086e37be2e985a29bab301c6ea4de58a1a1c9a182c633060937560708067003a00447c18f591caa13740c581db0d56050c76d81b719ef1b4c1324c078006019c0108011180e137421d84370c66174c32d856b1d6e05c472a4c0780ce392c0b88eac8e3f01ac0348eee87570eac0358e0a8d2f193439343ab99ee375c1d580671b9e37ec34b871f02e237a234bcdd507460a5c34b8df6875733dc22e8c0708be01941d580671c2637ec7048e110c9a15ac6f48cd70e4e143c6f24cf780ca33da6f2ccdf0cb5377e6eb87cd888e1f322d1c01d002231540a340f785be016c8898cc707a2168c07a80f70c21376e14b8f2c9baf14042b14dd5852237ba34bc0691be60b7c071821300ce373c0658de919ae076c33e826522220d743418e0520b21a5c10e85a51c29301e01080110c6a18cc21d8c069b9b00cc8344dcb9e92371e22e8f3e8d57008400886aa9afb047c26585149adf35bc73081bd1af935be0df81b91add361e29a8558893b175c052849c9af7084c6634d55846e164a039c1551c490016006800500e5354e1dd900089a312ec2684d4f80ce06326a1d0e506b533a6033806519d1054e1dd8662829f054c0a7904699bf00840088597087533662ea865a8e47046426a44479a9e0ea466f8d431a9e01ac034806700ca0a5c14885bf1aa6351c7298ef51f0e3b6475a8f2d02e2336416f87010e46111c3434d539aa6140c28287a49aa71c7c28087149a870e946a74d0780d6019c0328d4d1a0e13ac6a14d4f9a9e3d626a8c5e50cbd353e06780cb0ab534ae697817319fd337e06780cb0ab6337a674cce519d233d4033806519db05ac67f4ce980ce33940328d0c99cb33940b881771b9533966f1816d1c493386681816b19ed337e3268f5899bb05c47504cdb8786198a66cc7a50e2a08143c84cd782e205dc6e74cd3823e43440374ccf8baa09545eacbd506a5332625d8fe4998f0b7c201467f8cfe0872662c6290c5a08c265ac21319630bb410e4caf808a039c03d46038186030430145338a663fd20d2c525034932b620b862e84d30b941344cab8212059a4e0c43300a6149a477c1d103aa03fc7fa48b9917227043fd811911dd270608a811b10f122e641288b9022e2702653c19b0a55329627284c30871328e31d8ca18726148a64dc423192f15ec2c64c91870e3f8a3dbc7b70c16172a642c1d1039e01340554c618af216323e1c5df20391ee619c812b06b11ede2a285288f13175c05282d48f070144057477587e61d5618386068ea33d14699845d1e9d1d2e03e874b0466) (ReplayFast.packedGroup 6 0xc2204ac0e50129082606e82088e0b10846304099807a0262381c5df0f6d06960f281a48e0300dc61746a782ee1a9a340c0e50d010eb60f883ac8df30e9c38646d3872e2f1233dc0db0cf51a960408651010a310c7dd8c41010630dc8858c3518fa3124311861b0d491ac632881b3005640fc069909f03de02e2086c1f102191aa60978c90835f07c40d742c989220b2435486b101551ae689a847f0982102427146b1802e006415580d508fd00162d280048d57020404189488d53030406182ab005a11fa352c5a50b721f6221ec64b09160214041843d0ba61a5e3d885cf0f6510f621e87d10f9e19fe04280830b9d10f621e86970bae19fa34dc1190e091a5e50287528cff28143d8464b8916192a33bc50d0a45192e3ae85d30eca28143b146118c5a0df2134c1650d6e065a002c0050cfd085e10b82688bf7339469745f999ca33fc67281731a1916de5fa858f0af62d022d1c549054114ce2f285df163513a65b4842516850ebe01983ae821b043429944e781ce25ca238c4c10a7511960f8814a87af161c0174227844e16da1d7c0db183201ba1d6c4af1b0d0eae08290c8851f00d460a425f83e60f7a08fc5f901aa17ea07bc64f0d8d02f602880a6812f13fc2818b5a80b7012c03d402186521842004c5a51961000e0048003023e019c273845f1ca5003e333865a8013000c00480671c51002607b80670006097c08f800f00d20eac01a81770042121c0048e311ac60a5c04b8d0f1c6d0026010848702ee038403380cf019601a402d80091c62123c14b8e511c6e0214250840105be0a3c34186750bde11c40ef85210ab23952010c17701c200d403380bd00d2008400880091c6210e42c5859b052e38bc71b821304ca1a14806864f012a08f43588d628757019400180671a0502560df809481ef019c001806501ee340a0a8c6910cee08f207bc11f00060024033825f001e044406680690042004400f80351c6219347148cd701c21c9c287843b0d56162c717821304ca1a14327823d05660a5c71b82b5055638d2004c06709ce11747254003823e0544001845d00123ab2001c00f000605ac07b415182a20026004800e82a30eac20d84f908ca003c08f825f02a201940b68d10841300ec104400982d6000e00183ab0d2e097a001c11f000601946748d2304be003c1d683d705be03dc07281db02d203bc0658065003a00244608ae70d72081c0db81b9035a3422004c06501ee05a469c83a303b6016c3818009075e081a1d6c065000633a469183ad04bd10de87d86d518650eb607b83e500ca0eb469c43af80ca00740db81b9184e34221d6c3e3019a032c2d140098d6a11142f74003823e003c01a83ab04be05a4001815101c20eb4004806f08ba01a4776803501de033c06586830d0a19d481484f1086e3bdc2208445090e123c2aa8ef30a4211c2004c0e108ba00d402d8009052201bc325805b001200d407786830d0a40a421b8441091e0a5c7958ec1010a0eba004c1db01c20a3c16f868320c64164224844500110eb61d680cf019613c42ad8dc0875b1934070803501de06fc0378685205235f20a8c45d006a03bc034805b1d5a3a2c0a88d7f00fe036c1488e89042609942208c1082a305441488e8882a301a4745803500b6084c274848f052e3acc74880850802304414740038a1e157c22e816900060a5c01a80bd00d200840088e911e4e3b7407081db08761aac2c58ec104ca084c3698685036e06fc3278d950d3608f2001c1690a1e0a44071803500de1a0c82c8069075a054400143ad88ba3bb476982df0d49000e07780e3006a01bc341906d09e2000c0348cdf075a1aa477b43ad89e2000c46083ad0d5315ac32d46a58426112410e43ad8ae63adc7b9867d06ba1dca1d5c3ad023e0eac22f80691dea15d408f845f0df21c1a1d6c11f09e20eac007816d0222019c03284471a010eae1d584eb023d0eae08f844507560194007811100ce063c3808d1300d2347412f811f0d520d741b08d3b03b601a40328d1d019e032c02d82971a4a0b7c07283ad0cde13c4683855b019a032c2af86a48d531c040ed806501de016c3cf8faf01ca1aa2674c29704bd1e7e03480651a3a0b7c354c2971a490eae032800f02d6344a12fc00f022233a412f83aa8d4b1aa4106425f84be19ce0708e9c89d302f40108011087202ac21b858b05661a94339823c84bf003c01a825f00dd0c567b08f530b8e3c1a12fc065001e0444033818d0e021a0c8368685023e00d4034805b1d3a3904771831503b603bc220844507a2097c2f74437817a008400880a9086e06dc6e540958576025208fc11f00d63aba08fc06b00ce347c690811f03b6393208fccf7001e05dc070803500d601a40338f491dde393479480ef051e1a1436990290abe047c27484cb0f3e3e1a6e5c4cb023d35160ed82f29a4301ac14b8f489a3f003c065806b003a06dc0dc81ad1cf9345e0ed80e10da5343e883828e812f06fc06e80969a03063c3934209837e08223e6c62909c513a627485010f9903de0328d10801f03dc0078cf780ca01ac69f400f801e03dc27884e780ce019468143d780d2019468d40f780d601a407b8eef01ee139c007854100d6019c7a48e0b1c9a062c0f4864d052e3ca41eb851c8e3f0d8433e43d785be038c033806b1c9a03340658eaf0ae605c433e866b2222))) (q (q (ReplayFast.packedGroup 6 0x138a6c7c089005d322677c8c891d7934160468d049b03360477d8d9705723b0a6c0cd81056a0aec6c74d819b020adc75f492787860efc4935159877e0ed27f9c4531fe602e24cfc1ab133d455e17882aca2ab156c29e51539d8e367c15d8f1aa2a307b40b0514f84420aba715c1ed020a057a6f5c1ef1fe9374615189489a0b10240174cf99a0a37ac67c81711ba134168a68d0502ee38aa8a6c16b02da344a8a5c2fb056144be8978924a06b00b401486511fea40d40699149a22e02e23e0c37d0f820de28a3c5490a8e2de285ac0bf216945161bc81870701069e0d381cea2870efc1f4513f899206ac89f9141a09614fa89fc5390a7611fc0d58224a23706a429d467d9c8634bc78d8ee50cfa3a7a878d0f1223527be1df89eea27b101c895513b9e4a3b3c15a8f10a2670df4898c1090c5d44be4d182a313d144b6093802ea2570cdc19c802ea24710ac89151278676449a894c95b12fa141c4b65127867a00ba891c13d22293c767738d311e3a391433e8ea0a23729941e68a0e9693151c5a45119877e198a888c5532222156a88ac7b906b20cdc0175113827a0d6a888c1a9039d3f9625f85491fc9443e2f1802f02521382886c0a509314426097835aa20b3ce478d83e51d3d2d262a48b48a1f7151c2a48882a0bf13ec82f50f796b213f458750f594ae0f3450150f187860efc4ff41038c7643c2080c101020618ba878c33d06f143be1ca8378a1db03fc0e850eb877e1e924cfc4c90a7526464c883cd133d439620f85071f0121f6872887ca1d308cc20d8592a1cf18b426f50e589fe13f443450dfa1ca13fc86f487d90fa141457d50e59102141457f50df89fa21b286dc66b0ae92836506815510b5435e25681cea1a3199c65143df818202fc1ef50cf892a02aa865c49303a9432620384549f9b15247e650c582aa390a861d09b06a53f3625f8fcca14f109485345a78bba169a860c5410ad938167028b44a17f177c5b750bb8bb2003a85cc39b07e942de2248579180d42d6061855ca16716fc5a650b18b7e28d2853c42315e942962ee909887af16141eb50a39e4e00ba84ec42709c5420e11b834b068a0444306908309c5426e120824f005d426662c8607056a41c284bc24f06b110de16e84369f5706647d54af3884a108c579452b833212fc2a4852aa12b0f0c51850918142075283fc6f90c3e41fa847cd5307e942262a18c7ea10f09ec1be508582320d2a841c41b0b2141fe098907d8a22138283dc49103a141de11b9075868a18342c750718af61732837c11918d541ae2ec865aa0d3044466f5065839e0744830c04d028d417e280850310c1417627e84ff10c5416e811853ea0af12bc89a50558bbe1ed2828c65707f141367d58346a09712bc23f50498746065a822c20507d5410e08c886ca083107c7e350398852149a81bc087011a1262818c0030e2940be8179030a06701940ca4097a06213ec04b8880a0632d6c27e8b10a05f13ec2808afea05705841bb50298afe17742e65023895e156a810c5010a062072144c3f505120fda754c0ab03a915867b985611d51406e17882aaa02b102423f446b88d61c0a809c05f2109401e2a38dd6a00b177c32f500382620752710c46b1c413fee2ee86049c6318f47184fc98bbe3eb27dfc5df0c093ef62f286049f730ad43034fb38bbe39e27d6c5490cbd3d4e2888f529f5704440e74fa3861a181a7cfc23717e93e7620484829f2f179473c4529897e14a27cac04d014d3d4e09884e49e5708dc4b84f299c4e25da793c63d0b0e18ba77ec04d1def03a40534ef38396138a1a4c3491d821642777c41b09c53b7608a81c69db7130426f8bd308123b5e02a84389dab04446354ed389f237da760c41b0222138a75bc05700a6138a748c3c307cd3a262f6865e897b12f428384ce9cf3151c32f4e618afe17b42d34e5f87864002724c5470ac538fe31e837c9c6f28fc713897c9c6b04643f94e3184de2fa2378c2370de138be02780ae9c4f08dc34a4cad882a32b2710c57f0bda172a70ec0030ee1385608d870c9c27105c2c44e098466164a386c70d09a5381625d8425099937de2a385649be709341694d739ada35d432e8d729bdf229c2828b229bcb16e42e14ddf840607ec44745298a9214a26edc5490cc53756323865a9b9707f42b447638ec623726cac0d307bd361e10187fe977310bc5dc4d7d87160dda691c63517ad348600187ae8f23000c3c84d1f80061eaa68ec02900560ac406a909e98fb03440698c7c9a1f0bec684c1ef07b9341e08881b09a0300ac00c814699ff17b45bd43b3877e0eca67bc111099d003e318800e99d3106c64b4bfd8a922ff266fc4f9099d32c608d81b0992312c417e8c7d856200b484f4c498af20082621cb6b0bca2d9258ec5df0bda2c721d3c3a707e92e662ef85ed17312d9e2ef85ed16cd310608d81190fe130de02b843a986b080c2b24c338a8a198a134c269032930be0f781d0803f007c06682b097c318c45f04c2787761b322d3c4490b4d30661df8a9a982b0efc8004c119f6216e25e2c533164125ce08d8c6a8f9f046c267443188621ede12b85268f6718341a347b19236046c5b747a58bca19823cfc0030f491dce22488588ecb431c552476383fa215a3aec11b09a91d4e1df90108e4f133c386c60f068d1c1e0fa81668d5b03f435643098106) (ReplayFast.packedGroup 6 0x322604782b7191100ce019803d007e3452908c6fd1f61483e00b80290285483609c812707ad482e02a86e4917722ec90581170236209a905c87b022a270a904ca67040a2952641c0851905481e1519028a3a30e7409b84e10c5a130c26291d0a1470e7c5f34c0d866a30348515205809a02a2901c3891fc5480637e8454a3ff16fc28e511b8aa2446a8fec02d055d33fe1ce910896fb33fc5be51fba2560d628fcc42f09c547de8c0805323050d5e19a838702660d5a8fac5d705b10c2e19a918107060c2c1f951f3805600640a048bda3e6045c08c88bca3e723cc08a89c4a3e3151c5b945fb8a8e2dda2fcc5f90bf547be15184491dfd1a1e33583f485cb0b9434348af9a4a22ba1a1c60d0aee10b45e0834309c5438687083dca3db175429351eb8836119c49e50d7a1ae06328f4c1f70ab5479e01785e32139479632b8494a21b175c88651e3a28e197a420c48f1f3920b641683c3079a21028f0c1ef0399477e17b8324a3bb0144682502d891e30fa0acc159205a09928edc5af184908a6114836f04e5113e25485a5089d01c6070817d00e1476600c807aa3af30e415851318822138a7dac1f302cd389608391309b93077417085ee98bf002c1304531895e14c2343c0830d0d099e7da8266856b0ad433c45ad8b5a317a686c131029531ce7c0845d1a8d296e1a98fe300a6050a504c3311875281e0068c7293f3306456f4935926a28241e68a5c926b0f0c1df89f689ef13dc1e183bf13f1249e4938929079a24d2457ce9f1a1a05d471248ab940e0f3452d417b82ea05ec0be8dc88def038437b4805958a238c08d89ae8fd71fac40288af023222aa402c115022e247a3f5c80d0fd6046c40244e989d22e9a478c0ef1f5d1a7e028869e91771ff44788119117520b6416882ea3ab108460449f5877e0f0c4fa51d38ab2455406b49ef878627ba8e8d09b06ad473e289855299db005c016843a893704f40e940918ba610b424d401b8122006c04380270046004c012814319da051a8aac0c9018a023404491549cb70a8c8384de1810e022c32b82d69ba73a540b88e3a9aef05b46fc47298e52374a6b7cd771cb606f46f04c838942320a6abcd6f1aad473626e843aa39709d424c433f805a00ac19f5137849244223e6c42d0f9a2f0200fc2d705b2007c89b51c98056131c8d2c53f234a14e28e3c13117951ede2ea84330f6d471616b91c381d202a2122c583048a2f02197c24905a5044e1978113068d47062a78572a20f077c17946138c66185c30986310b860a042dc467ba20e19ea36cc5df213d0d160718ca886331b6418c4219842608641a251bf85320fe2666c461199946f610991bb85be08728dcc27305392426484811b16b51a7e31986350d3d46de47a8119117d456e451811913c90e0631e8380a13f0f343304e39874a27ea298c4150a62427a6f3c6351bbb0de41be81f322660582232c53f08ca14e2362c0170d8935e607182649ad701340574cc1885a137a196c32d068d282e28784e4808b01148ad457d80aa137a20ec5df0b9908f625b8cc0801b282c71c8d6a800f0aec00680070d8e40343278099047a15f420e858c94bf0e1437a4a0b837e35aa307c2eb04cd13de52f83cd14150016254800485fb0bf4158436586ca183c27b4d579aae379c0dd8ddc9ad735e40dc8d6a9c7306f472e4d2b8fae1d6411b876882a300f415d815101311b7633786dc9a4b34ac0be81711c8533f667e817d02e238e267eccfd02e634928dac029028146ce013843885bb0adc16e8312a363166c8c751af8cd60fda8d6c6b106bd46ae20084a1089d46a644f8c97114d469e0d6919f802a467a8d2c1f10359468e0fa8164a343020c0408d68a33f00ac21c4903805a00ac19f840c91bf240c3fe820511bd46763338574a2a315847b84105820a45427dbc0471f6d466e0238146a33305940b180bf002a01ea825c4092095465e1d1831f07e6465632b82d2a32732bc14e5191826e0d6a8c7c05704b54636895802f02460d528c5c11709a9462609e8fe2981b18dc6065173a2e62f7a8c3c29f0d99236e8c388da8eeb17943ba87a4a2e70eec8b95187920e24242df89030bca1d548c3477587761dd28c3c9090b7e0e94334890307e60eec3d28906a30b0e341f8518387063f8a8c0c3830de945fe02b8d04a22304c488845f187fe010c2f841a181e207640d0517d9dca0d8479c517b86620d92881c19920211a6606d8698a067019c8194cdd9c8a3374698468f8952084c347479f8336440a223c79f1a42151c2235179874606528bbc62b0c3a0df28bac6350c5e13641ac5173860e0fca1d3c669074d025601d8094927b029449e51718cd615ca218c5d708612f062e98bc08133037c04c4bf38cce2fca8b7c63b0cce0e548b44c23805a308a0a7c05f029d3ebe02f8fae8d1f169434780089fb701247ed516d808e01ea8b5c3070c1145a62898522a2cf0ce41aa51658a1e13823e3c32b0f8d458e08b84cea2c33c6c7638d9f0d1a3b928afc3bf0cc1126e043808d093545760ad837ca2b7039c05551238c5618741bd5053a0a61a1277dc55d0ae120b61df882c9df307dc1ee4ec38866448a75fc4c1098a3fd2617cc2f1779363e02a814699eb0cf47fa4ced83aa07440938d8e981b0cd460642bd85460af2672cce51a1a33b467a4ebd856a0f9a6cbc42b0986)) (q (ReplayFast.packedGroup 6 0x13926f2c06900060ea43d74d4f814a47d2604c1111fcd2f968be8e428f5704f43d3c4e30c5a0d52034c0691a411e460338065031a339481840698f221eac033806900060ddc1dd80650b8216fc3d387a917ea08cc7f4829c979315e4211858c8f5738743c880030f5a1ed42ef87aa926718e4291474b874618d45f28bc91bca18b4313862106721d2c84d8fdb1a9d1d2e1d1872d17ca18b484e8f851ace14443a58b3f1302243c7778c088e972f94316909d07461cb47c28d670a223f8c3a58933144a23348ea8a1a8e971d2c6b3851117922f94316909d0a1e08cc87490a113d22cda874cd670a22143c3a589e916213e3e1d18fee9bcb04dc1cc8fe30e89359e09b8be5127718b427048d384f637923bcc0d507c11d2e5f2862d026e138c1cc81370e5a04dc5e4805707323f8c3a58be50672359c7c788d3005e000c3bc48d3826e106c5f2862d213a10ac53a8f851276302446947798ef200ba7c7c13721d22f227c2c13707323f8c0e781d5095a48526b3c33717c91ca66b387289adf152447b4d679ade06fc0dc8d669393151c2a489c8894b12ac2528f8e9efb36d47c284891ef935c603f80851ae1404e0409012a45f3a846d081bb1ced48b606283dca457178c271522987fa42a603184a92151489e328862f09931324263802e9917322c72852258bbe3de2829d027017127864548aa713c22baa6abcba109f62dba36fc4491aad1a2e34586df04f906860d09053243535de6bb8d26a447089c80c8378967307bc4854b2b95de2cac2118b389faf20547eb8812a44322f4400811b1051487e02382930dd548761498d2c8197242c08580cb05ba44aa90dc03501c205dc0374b2f9622140c4364965965e25926c5c08300fe362a90cc3851fc5485e31684c3098a426c551511783e212bc7fb802b222d47b612691ec80f301e414e51cda42216e28e4ccc10c522f028dbc393118d46ce00991b299e3066c86e4c4b82e633c2461cc4b0e791b760118140829300ac00c81488d43015c350421f9186087a11fc23f049600ba106c0e506261b7410648c3877e0f344614803900646dc08b8115138d200e4408803023620aa4c7c3c3077e263a2b4c41f0a0e13542b481bf091931be1958c6ea287242c7e881ac93c307ec8a1475d88461d72482c28122160b42449c9e115ae24140fd8892a343225442e8203100144fe0dc9142a26f080c8a146198c421864313862d23ad041e0838fb48217042c0d944f3897e15242794fb796e210845994135824a04d401742dd88f2472206fc0df05b91bde0ed86f68c3b00a489f46178c2e18725edc66917b531961ce913682ff05fc7db44b1896231920d0c1b90341405e03f91a083db07b480b4cc3998619447dd80b89847009c6114fdb80ca3f6a899c33d2265304631c8c10a29b143c86d513f802a44fa356c0150d5905be0b7914c9e4f0cec7935131880e44c2580c547160145ee0a0814500aa1f6a62fc02b02c50dd6015816306de0dd437e4ae7a3ca15d2460cae72156317c460467180be079c338508985323c6a83cc0510812123c21c4c1783de305a834c3ef0cb51a4e17686928c23187c3084c73a0d231cc22f845b1a7941a67c38f7d08c234fa30ec61d0c56188c9004d87827604a41eb4bbb8cd22eea4f0c9e103fa081447049e19b0e216a48ec91d077127561de8c7e936f27844ea8547136d417e11082fc9ba7193474e49e9879a40024dbc9b713c2375c4ea49e7871e1a1a4f0c9e90b7e374c2a089e71aa2278282ec50d09c13fae0b0916f02cd32ae65586b709c12a7e2878a9e9be70e2c3434dd38ae6199c4f44d7d84de35f26e6c3bf1bb5337e8b583f897b718e45ed4cd98c663362650c4bb22c531fe0aa917a95ef175c53049578baa0c7c6f942b79e12368c15b8f1e87a30f445d985ed17690f462ef85e517610aee6e98d2684773a8c72381711a65055e03f805d01b63732003c21300c20aec01e807f0d8e001c806864f07a2055c089823a8d2712a42d28692870f0e1c8c681331fc5254e2c382b0928319ac62a4877a0be417457b850510ed24de26e8d14923b020c83c472780aa47322b2c33f0df901ce2b2892b00e63b5448e456580e615944a08fdd071e19a4393850d211e254a393c91d0222253c7ee84f90e4d15960398565126e253c48e869b101524de2b2880b0c7624dc4a986670a1a328249bc2050a8e31fa2b2c95922de254c2df8f9712ad0bfe14e82ff04e501ce03981110aca253c27f84bb126d0e261c486f4926f133c4a748ad873e390a2b2c9590aca2504039894f10160e8449b88ad077e40044a9866722de148c495863914c6255a456c4bb20d11596039894f097604443348cdf177501ce09e8137115a202c2b2865700e625045dd84f90a1a372c4a94073826e04f4456880b03f60e7c52f892b054a01ca5ddc39b12a30d4c31085228acb04dc405813d115a159431284c112a2003c4a981fd211115962e08955026e202c09e88ad022224dc2df89570af215944a9850d1776137a2b2c1fd18c23fac20d89510fb6070c27c81990aca15042385215808a063289ec4fb165d313e20d8c60965f14044a74af395e62bf42108b2e8d771aec4978c4e8d7734842df86ba989f313c3714d4582e2351246bc1150232235a85cc669217101ae035913ca42706b40d981f10a71345602a8d010875) (q (ReplayFast.packedGroup 6 0x2b4e370857291bb291452085a714851d8e46e8ddf0ec62b4a86cc4550822137a761c62d22e5091e761849b048d083e24d820e9c7319a471c461d805618726b8c0811ae1041e1b68106a13b130c84e4c8380c6320a606c6371819372625a90d894b70cd452d4c89860e3222480c0e51b91001617680048be302142f848dd91ba1fec10289008e2f1c5c697474b872e49bc3a55285851a1e42941c0550dd5459e152916702c54a0618f83970e5a092430c832f0dd53b0e24d8ec2a4ff0a5c6a7505188422cb230cc04d008e241414e432f863e443c1cb813f0c32442c828832ea4fb0b64927d20b05ad48b63d18d4f24170c6c158461997ce092414e8caf00f61ce4060861888ff493423f80d30296493a07bc0f7043921be211842110dd469e06991a6a22b445484e801c94e3108c2108a70a12f028402c46e58c6e482c84b86e484b309645164369818e48b20f9c26f06f20df40f98368998b3314017527b849e01541ad52798c5a42748b95277a4723e141ad5173866e48e48fc8fdaa1af0c3487c4c018bbe45cc30342cb873a3f6c16544c5872e18b42628a7f898601a22fec3a321ad0b2e818802900d109665b5896b191e29fa123c13d0bfa138c12c8246809f013c1658c00a4eb058c15284c509c1349e0ca8d271f6945e61ce893b04d207cc8bc4c2d849e30b2928c31f244d349e0cb80fd0329215e41c83c310ad05d671d81751a4d37e62a39250834339bc79a8d271e763a546fc8525034147c653d8a2916be259c6778abc9ddf15248f84d97967207bc0a58354803b295c12782410039295e1a9835b02723f6a00ec01d1fb60d524a1c94314ae323c5604247848e178a107c13d1b2e083c27084c51ddd49ce9268bd2a16b42d42b94cff84a233fa938c42b066e48e2937c251232129760f8855a928f251c56d8c8f14b949b62f383e0a4d706646e84b3d883e2cf254ccc8f153149a60c583f4a4cf10ac7f4526581860c92931c4191f41013e027805303a9090e2628242a4c3132429c525f8186029a92ec25114bd3a161c587af863e1e42129c5d50aad090e1298243005d160e2ea87ae8b0316042c192389b8712dc2b945518aa215ca34cc8af21f6370c6a68e590d323a1292dc38d07aa05741bb525991be07ec1018890886710cc5db52579a5e37f40bb8e9ea4ab3f3c08050fda1fa2e8a929c0150155226e44d88851c4221c2928c54916e1493e23884af2499469e5e891a708e149362608464a4970da41be41f9817e07e2924c6350ca213043175247808e138a922c1151add254e17d8952984700646114369866a0da40b080fd06a948e609f9238a487490c27084df084e04d2921c4c30bc604d421784e4a483156c0f8853ea47f39040b88d2ca47b04b40c6457d8afa138291dc2a31e0948ae095922aa47304ac0174ca7897e152465343578c7a09bc1c8915d0c6e0d5c60652378a92054c1bc515d867a4572854c401215148d62a79170a46704141c0523181fa0df20adc15b005d0d5e1278356a4573e148c0522787461e421e5c3cb1a9d485e1e68c32a42b468c7214b018a922c02906c49b2229477609e849b23b915c68798570a3f702940e851e786620f347ea51dda22a13828eac31f235d443e1cb872c94ab2c9450d8a6f079a2f7c5914a01839e07b40c849ef93de29545004d17806e345a52ac9ef079a295261ccc39055d379e287910e8e9704dc3a545b1a3f200ba190c31b0642035a2d4c5b10b52379a716c051180935766ae8e2d057238ca244cd9d1ea2122479f4439920610e28e9cfa106f94746075807aa39b04140e7518d8526435a8bfc33f242145f6314862d239944b665781d4a25707bc0e74e359d2638d205ac3230169000e001922aa24f000c91344c98006132288ac003242d08fe001823e826b000c09a4d878006361a60bc003182d0e1e0018386a21f000c8e850e9800647ea1ebc00307ad430e001920c981b000c60650a780064772850c00322fd426e00191e6976f000c5db50338006474a05ac003016940c6001918c9a0b000c6824fe98006443a7edc00322553b0e0018ec29f57000c88a4fa18006449a7c2c0032135308e0018c228ef7000c3bd46e380061b8a777c0031f41035e00180d6805f000c01745e38006178a749c11b022e207242fc42510bd395e0ac8f809c4b442428b4e23854617326f2c7df0a7934862eb8be096333eac80849c18c6e3e6a3d1c5d7014a0b5a1dac3bb07691c5621989c109c5111e074832482b32bfc8538b1880d3000c8614067884e137a032c0e302b1007600181392259004671281608007000c0348d2100220e6c033835b088e2eec28684f902223f9c3d140119a4201a41d28011088e348400e80652061004600184471a42143400e80110e29019e0348d21074a019a68fc3bb21e5169e2bf85a680cf01a46908669201101960328067115d342e60281d495470a348c0468f87fa1a3a49dc3990d0d1ebe12a82d88f5b24ec1aa47918cd60fe2067c0cf06b117f609e85fc841f04f449d8aa2841724ec1ac40b1841e02c4105414788ba3aba00ec513206500460b4801d0022051c3c847a9827a138a3b8cd0b1c4605d474945fd9546033e31684e2819b17545304069800601a43d485bf0f5d01a62cf8de500d2000c06780cd00ce348481883930f5a1dc40aa8d1f0bfa177472b4e1d827a) (ReplayFast.packedGroup 6 0x169e5878a1913d229b2185c39b0e96143465e8a0c85db2b5c85c874b065e16fc1cd8de72032365c3a591670ef22d5c238845706160bb444a884d242e222a2c3c62b08310c6631585850b0e0c3e91c835485db0c2c0aa8e331c7a1124176430b93fa292c8f7893085db422c4c2411785da1c5c335811709f2437c6058bbb0736459c29186210c720d5408f8053028600ac22a829306162c7472384eb1e9d0c2e18583191a650c2e27e8b66822f169c1878397022e1c5c2d3851b0cd61a742de879b066a18f418583d504de492a3cdd1671c8620e43cd8155145d20e641c88808f37055464d8a468e4b23847a041178b4e146c1cb8b6f1152246c08b8dfd241e4a044c68aa7055e48ea2d3c5bf0b4e1c941cd879b22ce047c2998e470a660e6c2e08aad108a0554495909914252116433880b214a21922d3c5a70e4920e64228c9b1071211664d86d9108d169e2df811f0b820e6c3cd91670b4e239c2e084bb108a326c8b188c8908b05542ef8e468b4f0e6c2df879b22ce211448381550b4d239e64d9038919729ec15189668b4f169c5154845908a0e6c2df8aad10f6481c40647258e4a21ac4738c9515f91c963cd893b0736459c5358b05119605542df811f0e4a244a582c79b12763254535c5c11936227249dc87f0736459c51681550b7e241e08f8b671c8d1c5e1cb89070e2e21dc28b8c6307e2177c7af85e705ee33447fe8f5d1bca451a38bc8770a2e19a429189510c4218e41aa811f0e2e14cc7af4907920e22a448d8c9516dd241e43b85170cd2148c4a886210c720d5408f8717163a3d7a187c8e915fe328443642ed85da24ec1dd8907061e2f7c592430f9276318c49d83990f22241c48d8b6f061e12ec27e8cf6921b08f42b7490787321e44335916f0a262544145917885db0e64176851511e740bc7ab42ed873219a44798bdb023e0bb45cc8f5f180243da18cc46108be3d148648f4e85db0e6433488f317762f74310835517b6047c17683190a663d7c09983991f1e092414680a7227a0fdc7e082b6863314047ab42ed873219a45dd8bdd0c420d5462b813317b60bb457e8b1d09f63d7a176c39902d214047c78249051a09ec0538f5f1a5e3c6c7728d9f05da038c18c86ee91e719a41cc88f320124602479c669073229ac47985bb1802243447348f394d619a41cc88f31802241a479c11f14d613e41cc8b0d11e6177c2a38f6091e7151c47945fb8a9217ea57dca6d1432485c5824a6b8cd20e6457d83990cd22fc46168f8f014e365c5354b5781aa42f2586c66907321de457dd2691a851de60fb877923d123ce4738913199223ca535ca6b1ba524364868c9b11e529ae73981bb1b39285e1d089b6922f0d4c1aa80531f511a761e88dde87430e842cc874b0d3a245c59184fd16d9245e27c874b073219a47ee8bbb18ae45e443ec87d15f613ec586487d89fa14045ab469d87323d5c34e891916da0e6428a879112763024187c35b1b2e0c3c503469d8d3a14446b3469d90fa1a72470cd2f08ba3d2a34ec39917ba18841aa8133177619a40b48f8f21460a3413d82930482029c78d83f71dca34bc6cf869d0b423c1243ec51310fa2c3457d8fe70222480c53589e9142d21f62e083990cd216fc1fc83070c122ebc5d48bc916d516661d085991bde13e41cd86690a4621f4452c61b141916661d088a5072e1662393c0550e4e00ac0a145998fca238465e8917181a25042cc9281098a176427084df084e48ac5ce45998b32165c862d0e706a5303648c88a719422db25cec8a714a2459c86249179232229c5cf81fd1d3d23863f2851b122e23848c0918323ee0a4c26c812b05d230344a085990b85245e52888a723ce2a92470cb9f1232372c45348a595ae245c4708b9d1b9622926f3c63b066a4604334839b06160f5413d924a99bf1b8420c4ad7873619a466f4ac1a5060d6a556c31f221e092430c86ea94b7108c266860b0b192386334839b11c22eec65e85230c4218e41aa811f1ebe283438b8bc4941b0e6c33485230c420d5430f8bbb1fba137c0958c550b361d14197824124ee109c2ec471780a6050c01584551e961704149843b0e2d2386286879b073622b633483f907ea2fec42dc1f70ae51e6e1cd918123060cd431d8a5b01fa421a1d0cae907422ab442d879b0a022b5a3cdc79b09fa379c560485b8a0a216a1d0d0e90cce22b41d085130a4618e45718dde915b238487485c110b62ab456d88ad1582108c8c548ad8cce14346058a0d24ea22b2874ce4915ad32960988ca4a07322742d38898952f29a47308a96999f13048a084090a7d280e0d5802e918b305454b47498ea644fc0d84431940623144f88a270336456212ac4310e920954667835302664a223e6c41b0919095e2c6860b09a509163e6842d048a095c001443184aa175c1ac84310c5640e2218c2550e920d64874862b08614a2e0619204a51310a47ed4ca583aa027c5e58a9f0a1e329255acabd1556410455a52879d860d528a0c4c1228211c2620c7cb11af071439d48539882235c429526f82c63392910c13b02522eda906c49d1a0a44328c9cba914c62e8a8b9cb6b14c62d92749cb65165a1c1457d4e35a4aa050a45ed221117a21fa6efc11f1ebd22d67498e3511691ea690687a8848f09441234bc185a60b642519192834f058c0d381648b032f0404885810f99)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a8c14e8b0504e6035422b88c8960b0ec44644aa3809e137446491ff08ae03549324a99892e09d44644a7b8c6e23cc65780eb0182239a53ac9ef05762c1252bc29318e51ab63568162947b197411d482fa20a2f94417432f8056058c41c851d115e0cba192c0d1017e0c923f8c82d07b206cc4038c470fe23e644004a21a4b2216244fcd3b08ba3db2439c325237111a6453888d109e227c4398469102d26162a38b9e92ff0b748aa802e8b6f31642c985b717ea10945b2497998b210aa0f4c1e91ced24ae0aa892a92cf17e441f495f8aa62f6a4aec11f051a06724a0d05b0a7520465aa8c3316992026174862e900f201c4048811242e203a479cc2100f6011c1ad48e7a3ae0b42452cb1b0f4a2c8244bcb1d056e01ca440ca7514422cec647895e90ff35dc71d45838b0625fa3bcca3d151e2e4463d89788b07160c522474b967a2d823a2c42108462572369cb5f083e2cea2ccc42108462ca22c1ca99175110ae4878b81153633c452343e194f629421d8c5b505390e6e5e28a508733390479b83611dc50e5e3048a1886bf2c3477a4191a35e114c4b390cc827307640ed835f21260ec208bc89d084621fa083cf6500d334e422e8f6a809f013c0348299073101a61cb804f00d2041c86d87910516444c884851a820f10ac0838397009e01a48c1835b06aa0a2c19c83f103aa3ed40c88cae820f0e5c0278069025e04e403d80c1017e0c8c1f8829323020f82027c069022e160c0278669020e0e6c2cc8517250a0e6c343879118a219a48c08a5706a618b4313862b001e44940e88493092216fc66f85728b33126c45287aa809f01a42c1839b0b321b4c3c8835b009e0752369c583073616643c88aa300d204e42c1859907364a141cd86870f220d4c313800f180a44940e8459980d2160c3348107022e145c334839b027a0d543138c550f5649ec68583988b07045c0348397085619ac3c88687020e146c09e9189224a073a215c5150e96147208bc11716ae2eea107c49b027a225a08bc11700d20e5c107842b0b3610a46408a568857083c034842b072e170c2c191670e8a1de42158a55115e229c44f8c9b1101083e034842b21b620e408b84c5041e166c7e1918102c606dc1f18ed91a8e394c01b8d451d6915460b188ae898b477421a42318c6e049c09c834d2422261406a82ad046110ae0979048822f045c1cb80691c3a19ac479411780d2387408390df072e3d5a083c12f020d01a61cb806880fb32d410e82df1e5d01a608b874b00fa239c05d83230da613141cc851d09c204ac215802d066e01a2215c1170e9601f447380bf064602ec1f8807701820c3c1f081170e9601f4473832307f202ec26286d30732147426f842b09c2194c31b83351846170a1f7c593113d0cbe2a990fb1f210bb634e8f5680fb045c19782ed07de46041a9835b00fa189c19b813f12820c3c2a8842724e217622a8c3ef165e0a7418e859919a20bb419783ef230201f408b835b027e0d4c19b830f0da62cbc14e831d0b321544253866b0c5a137c286862b0c4216e42e1858120ae15ca2a8c66b0aa211ec06b4599965e0fbc14e831d022e0d4c197835b027e18b48c0807d066e0c3c157862b0e960f8c20c8dc90f3616622d3c4970b4d2f1648c8aa519e22e2a597c2ed0cd64092495cc8b11d629dc4b08b350546066c70c479f9c9624ac681458384de160a1f7d28505d90e862a4888c85db045c1768353066e0d6c09f832f230201f418782af0c4e1d2c8b383a109ba10249388427177649342ec80af107231543cf8d8107de0a045f288af107d1e7e4bb893f12fa1e7c45943a185da0e8486281168b4f122451242ed8b4e0bb45ea4845908a21a22d3c1170e960e84499883904f6160c8b385a710da2c446928df68b4f045c3a583a11266169c41cc839165d0cbe08b874b065d0e8608b874b0a3a0bb608b83e305da0e8258ecb1d17890c3e7ed830e926719a449945a787c6169c1d04bdba28e3d725eac2510b852c1643588670bca2c125d7c8c900e62c046d08b9d9d920ae47834b57851a0e62586cd1b08c23bb2582c843213e20c21ccc39b1225015602a843a820f0e6408383f495f72d5c22b4ad7a39e2c04556cf3b1c8a0d847734a1796da107c5a240a98baa02a208bc3e30682045c50b4a7b92322a946298b8a94d700ac00c814294971bac1ad4a2f8ba610a45ea411787c6045a506c63d17d1160e19a863d06f20f5419a863d249502a61ad81330c6e09542c182d3015203048eb49fd8b66261637e82252421259e181926c92772bec587410786aa041c0c64845908a21aa495c45d1c990bfe17f83f2922719a41fc45a7822e0bb41cb85a6920f176477b849691cf308403d813f06b51b4e3358fee8b4f169c33591bf0da523860aa8d5c8da73d5c2d3866b05d231543a5832f0c6e238446484a711ce125c2ec86d31ff216f426c8621184a30e43cd48e78cd6021c26284e3027e3fbc05348e189ba165c7f185d900fa2292464cf491b8e34b2452c4dd112f109c94345a78e96169c41cc5010a0a225a3cdcf5b1ea2171c7814779898a137c270842702561c5e76180688d3b34b422f8f488b4f0e5c3a5851d1ead0c2e109800723750bb63a5839b0cd20bb427c88a50a450bb618582ed061616fc08f874b1bce169c299839b22ce391c85c877916ae3d8422b84f11e9d) (ReplayFast.packedGroup 6 0xd9c7b346eb87c20d4c31385c10c6e191c83543bd877a27ba2c6c5bf07c1133e267858d15e61e944088c79165519067028b6c86332a6c5238bab06620c6230cc97f05ba008c818455997ea30745d843e1809e15641288a550216093c120823307b2006c87882af0c8218641aa812312fe25e41f04619a1e20c9c19c86190379190621a8f651e1e285c2d388cb0c7f107c2118b3e8b4f10842118b308ab315641a98337064e006c1ad81330246042c02783d921e218fc15785a712fe16f451783e107a2047c8188f150eb20a8c3c7463f809e43c41ec8a55055e06f42d3861992fe0f8464d842a8b4f02bc7668f711b563c3c15c91288b03323c5d545598216145218cca9b187626020dec31912d9042e02783d9003604dc8c88355048218b419c907d21e2230c93b909d0ab238bc08591470aa639ec7038daf037a376c47f4559a13a469423d86b882eb05d479c4551914e213c4548bff102d1366331858f0af23bba267c60b0af2133c408415f812e3ce20a1c0d1017e21ca03bc5471735006e00d88f300ee13640af801b11e6050c2b780c300ee02fc05d829306b60d4c3168b1b1fb6019c2a8855c8287006c4798077028613661498a4a85af2c7479e421f85260d4a0a1c01b11e6013c0af83df0a1a43c479b40cb907a1e9441d401b82be013c1ec80cb0026008c06280c905ae006c0a1821f0a1a199c77d421f8196013c1ec82d700363134044821f115e20b4389870918ba1c7210fc0cb004e03240098023009e0f6416b81431f6213744648a548197032c0af821f06aa188426c86670a45087e065821f009e0f642ac85c10b7a047c87883d121be3de22acc21f14d6013c065815f00aa136433385bf08aa15c441689ef0a0a1c9226cc04f043e032c1ec8469a1be1fc2197cf6f1e22171c7bc431996da30ec54040cb843e032c39682490dd60064560804f0a3616fc152845511921362065c04f09f2087c1ec815f0c6e15641ad835504660944127862706720c6433381630b7e339441684d908d20cbc065841b001e164c2498c470ff50cbe333832e88d338bc23485d917ad11a60858469188e296c3fa4559843e0c642e08727063216fc15285c1009e0f642ac89ef057621122acc15f0632199c2df832e89b30f6453a44698ff6211c6538884877b24d427b85790b1a1c142118a71143a0ef455943efa1e20f4479e43198a36087e0af821f04920c641f784138cce25421f7c21f06321cb45f3862d09be49d44578b1b083646a218cc21f02be013c286872d054a0f6487882bb061f229c7df88a8843f0c3c3d6815f061e04ac1f784df027e0c642098551009e49d445780af043e42ec2344413a4e22a221f7c62d14fd0c662138716861f057c027850d061e0d6c1aa87a70466094419c841b02c60f64878887f07dd0c3e0af84dd09b204fc095850d009e0c3c12885810b7a2edc29383530cae3f6c1d8924d081e0c621d8c57320ae337a197cad311910c3e0af84dd09b204ac2868a55061e0d3c7c2804f07b218dc464840f082602e431785b30c7d0c3e0af850d14aa137426c813f02560d4c7ed85c3061e493420788c8861f0d4c31386370c4230e40d9839b054a232420783b11dfa241c24c85a7125611a20afc04f02be02ec1b488f305ae006c62680c9018a156418782bb19ba1dbc3bf8780861f1c3c3908713242e1c7216bcc4d010e0224672882d188e1c220afc04f02be2f9c124872d0c420cdc16b86eb009a0c3c3ff85230c32195c927430f8a2e0b5e0af8be70c4e0924316862114f60cdc396813f24720c3c58d80670aa20cbc2df85230cae2f0418d91c305620b5a2a8cedb24990c3e0af872d17ce0cdc91c8627049218b43108a7b009e0f6419c84dd02c620c4464840f249a154c18790fb105a3dca187c72d09ba14745f3804f0672058c41888c90c4e092418785bf0c8e115c4e0928a861f2324207924d0aa633742fd890522d60a720afc30f0fda1fbc1ad83550526093c19c862d009e0f64146827b0aa2057c43b882e82bf38ac383815f0a7602fc05386408fdf487c3f747ff812e0f643f8d0f11e711fbe02783d9054a22bc41687ef0b7e047c43b8eab1ef2224c2ef91a08fdf205c427883f1412229a3f6c30f0a2d19061ec882d100e311c3ff87ef191e1fb21b3c2b90e890c664648b1f1562286c59185ed0f69087e1ec8317235a0f6c1b381bb043d0c3e551829315460904127830f0056013c18c8641213a2f4c057926f0fe119060158241049e178c02783d918be22bc4168b0486332a8c120824f061e00ac2f1804f161a0c6484e8ce5015e1fc45e88d0523490c660278aa304a209041278b0d106218dc26e83190c362c842e186410cb617644648a9924be115a590c6390a390c6626e8aa3069e013c1288241049e2c34418830f0bc608cc1ec863706322c8418b86fd11912c8649a880997ea13da18cc63706322022586cc5f061d2a8e02783d90c6e0d6c1a987b9027e18b43138621066e30e45518b0d164223cc65780eb1e6e27bc49385051b012c8615288ae963718b493884de961b20b41ec8b0589be3414926855316092a8e1a98aa311e632bc31386370c5a188461c80bf1216013c07583d9125e07e479b821f124e48bc32e82b6960b43ec7b94aa386b6013c1528aa310630f644f782bb10a220c472f886295470d6c1a984dd066e)) (q (ReplayFast.packedGroup 6 0x9542de84350aaa09ec889406982be15842df801b08121eac20a804f07b201a45f3824918ca189c3108a7b10ee145c63989ef163a3de2034c15f0ac216fc2e0801b08121eac233802d009e0f6415785690b0201a4083829306b644242a282a5026501a61ec8b1d00d202a480e8f69084a2bc22c0c01b0f56013c49389ef18e60a6414980450a8a36022b4c5610b82176401685bf003610243d5804f07b218dc3238bd7226a0ef428c80d50186041c439823306330c6405445618812105c00d815f009e43c41ec825507a23dd22aac2550b7213143108beb0a39151688488768a33006c1498e2484ab1eac2de8a5504aa234c2dc9109050e147c63942558c420d4c28a825482bf006c0af84d998a200720afc15f09b212d42df845689b3006c0af84070f561044256804f07b243c426c81bc895b0234207801c84d32a6c52385811301057e256815e843f2d24332415f809e0f6410f80b904d219b462a85e721e2057c249801b043e314400e81d10056102c26c8ff482bf006c0af8beb025e18b431581d3083200720afc01b0f5614640af421f84d2006c046801d08f200ac08f85e70a8a16fc02783d921e219b410f8c548a8b3fd483d421f8c4e087c18b44d98a7214fc25b8a5c89a31344091426984d212b62df811e84ab131412a44138b260ae2134c01b08264424149812f19fe09a421a8fd9095a0632218cbe502ea032a209c01b0a3a477404b804f07c30f641d7d0f11ee109a652a82931191095652b8a548267013c6398caf05320a1c149910517ca360449440af9a96117c7c540a996262c5c5098a63155501a657c8afd1552298c508401f886a395a00dc01b015e007c26c824904aa17541f08be7066e1884313862d241602a200fc01b015e09248c88be7066e013c1ec84d90266104c00f8619075e047c21882cb05ae013c5f382cb023e0cdc12483d91ee201a414c82830562034406a855510fa15845cc8f3c80d30b2c1ec887d0aa609a4069845700d23dcc64b8df8897b108c1cb4431815e2f9c099801f0c4e191c4e043af8b7e04ca1cbc93518c213da00fc01b015e09240998be7066e1cb426c839712a2195c1f082b10182034406a9205003d0e5e027801b015e09248c8872d17ce04cc20985bf059610d419c83370c5a0f640c484310312060c08882b3094e115c06a80c304e6481414e830709f20b2c21a83d902d2469490983af097a2b5c1cb44bd8596047c1ec84bd1ee90ebe69a8da518620eba25ec4bd0da6177c3a544bd8596133a218c11f020e1662209c513082510ae3238c54859724d409189ef179213da099c01b015e09248c88be70c4e04cc4e084d91bc20b2c16e804f085643c4396811107b22954218839b1e7a163485f4431a1e231da1f0d1c505a506f628a902f0aa6451c7bb4133803602bc1249191009e0f64878843514aa3d94085c5a70c7e2d8a057c01b009e136409980af0b82094451790f106a60b2c19387e50f1e30ec3ac40af803602bc085804f037a0964289841304660f848f8843116262c545348955240e2c5a218c935023e0f6446e894723262a5c67784fd211a3de21f0c809063331642c9858f114a108c2bc8b6484b3013c12c41bd8b7e013c00d80af21e20c6408590f114aa06f41198c5917b22db20dec35b06a60444193858d037904ce02781330b8243c412bc5bd07a21982099c01b015e04cc12b804f126a198c2a08bf285732a6c5d68adf21d62e9a12bc04f026624d418c4133803602bc085804f0266095c12c8413046616da12cc3d121e2198212bc01b015e042c02785bf21e229542d38e0906b60d4c088832704ae06f2099c01b015e042c27c851314aa169c64b86408217143c0854123a1ea0efc1e189f0821704dc3d640af809e0f842e085bf04b224d4218810b07c2170412c8583009e24d400d84d9015e04cc2df811f07b2048c120914f0c321de48f885071ef2158c2a28b7c82470f6431b835b06a60444091862d0c4e188419b897f18721de430291f1097a2df212cc3e10036136402780af0b7e047c1ec825913de2c7415c82330ad10ae6665863706b60d4c0398ed1024618b4310833712fe30e449d8fb91e29096600d84d90216013c1f080af0b7e09641198241057109661ad83530222048c193833712fe09642c6c42304ad13661278c2a88632c4c61e8b1482670f842e084310b06013c00d80af0b7e047c27c83d902660904127914f0c321de46fc85628863006c1f0804f015e16fc09982330482093c15cc61905710d9e5808b1d1ef50ae65fa84f709b104ce1f0804f0036042c05785bf09f20d6c1a98111024604cc193833712fe3f9c12cc2590862250c82a9172815f0f842e0810b009e0f6421a80af0466453c15c85bf023e0ef41b385830ef247c444090e50b310d9e1b3856998b222921b3c58f17ea15ec4888b971d2615a45a042b987c213e4057914f04661704085804f07b20d9c2c6811f0572160c3bc8ab50f4a231215cc11f06ce0f6415c8599963a3dd21b3c9ef126a0ae62c7857b0b26296c82840af87c217040858435009e0f6400d863706b60d4c099862d0c4e0c9c31080af18721bac2df811f077a1c141b385830ef23b347b88dab1e1e0ae489e436786ce16644b28e9304b230ec7fd8a7c8e0b047c58e80731da23c5415c8db08b330d9c28385991ec90d9e7678dad1e22) (ReplayFast.packedGroup 6 0xc5c06784d7004e176c2d685e7125e0cdc48582fd00fa07ac6678739188e0e6c46a890f1cb622ca03ed09d00fa3b0a013c0cf015e135c8cf91b3004e4694909815721e20f6427c83590c4218ac2dc806b00a2311c47f8fcd119902be84e807d085e3eaa04ece031a6a05dc752409780360e7c1ce851b0079022e01e801b0522013c1cf839d069a146c26e83d914aa43c418b81070b5616cc8ba403d80360a44027839f073a00f41058096807b006c148829702660e741cf804f069a025c1ec8a55011643c401e802d0d8a02747d884b30add00f602783d900360e7c1ce813305220a141a68297012e022c87883170f72295409f859f0c6e0d044fe809d09b616b401e408b94aa0f6409f87b90c6e43c403e83d7062e022c26d85ad0c5e16cc0578f7081171f6c04e8fbb15cd01f60458283018d00f6057803d1dea3b64796878303d6084c03e82b307be1b1c8558f710c9e1b6c380827d1a2500f6057803c82af229c45483a1200902be05785050287229c2ef88a8812f437c1f0401f812e147c21a801f02163e02099c01b073e013c1ce83d921e2147441c8f70807b3b647968ef5042601f4363864f1b7e00f410d412f95c243ea091c86110be219204ec123013a227a091cf631a6a117c7b340c7818e032409940cb8a36437c7b8409d88c2116c69b406995360a8c4c040279f3a412c8d386b8803b28f466e401b8036136400e8069003618dc0ba85c10cce02742638bd70196009c39683550bb211e48658554819712b43708538804f013c0ba85c10222006c097813d004e0f6479b409d82ea01a400d809d025e144c500409d80d205d42e0802b009e0f6400e801b02c60274396835b06aa0754119862d0c4e32bc82e800f04f6176416584910926155422b86e101a63fd443f80cb1cde06d45568525110a2fd4443409d809e0f64034801b02ea199c091801d0b820274088813d004e0c5c31b81430dc21bf4321856c8287006c0348175013a013c1ec8667003a1704088813d004e15c42e0866702460c5c09e86430dca047c08382d6813b01a400d81750cce048c09e802b02c61704016801d023e013c1ec8627069e003c10781bd23fa050c7fa809d10e6035416d84570aba078c16582bb043e10242498f751ee6129469c81571b4e13c46af421f8aaa041c2488704841f01a40ba8667003618ac316813d0b82007421a83b082eb007408f804f07b20fba091d0b511e5009e091893513de108c12a401d803600741aa813d17ce0d4c2de8beb0d5a013c1ec85bf052609ec86f851b17ca0f648788175107d007600d85bd0b7e29541078027003a004c05d80c9093623cc7d8851b087631ca099c5ff0265083e097918d2211009e2df8339009e0f6400d8163004e101c2da85af0f56437c28d8be507b243c4528922514a5009e19c81630032009c2df85bd0c56188402783d90036083c396835b052609ec469892f1d52445486f851b17ca259a107c01b0b7e013c09e83d90a3611a20afc0d51b2901a600d806909b104ce04583d90fca1d643c787e921e22ffa054cc8f149901a6034801b005a06f4054804f026610a410f815f00d2006c09980a9041e106c134804f07b23cf458e82c50b26296c11985448267006c034802d02be06f4054804f048e1704099821f8b0618142ef8adb2326290a099c269009e0f6479881330822006c256815f01521eac134804f07b21b8429c821f08460d9a10fc21f058b2d9c6214133809e0f6400d87ab04d202a401581330aaa0d4c5f5829304f6058c28b8877086104ce00d80a900d209a401681bd23fa11e40af804f07b2006c2a983670f56041c149835b22120a9428b8877026509a6054804f21e21704134841b072d09a6027801b21e227bc2e0893501521eac25e8122837b092491640a980d216f400d804f02be0f642df8a5521e202a42568407127a1eac817851523fa09a41978f6708462db2054c04f003601a42df90f107b202a4107902f0a2a3dc2054c5bf0b0a0064013802d0f5602a420c84c9037902a62df8479037901a600d815f00d2101c3d58319009e0f64208802d048e170405483bd058a12b463282490e5a17043d5851712a2195c93e81cb0a7e10547ba8f7116fa0d7c1d7850b113510565848b1515da2c5c2358b02875f43f45d18ba50e062e3a1afcb5d0bca2d82162c04f003601a420884070f56057c2568319048e17040548c650e5a04441de83d9017209245f3862114f60acc01683af12a2195c5e0927d05020b140e5853f05ae101c1ec8f7506be10542118c9b1e16318433c44159d2617b440843af877a13e43708539099d02a600d8069080e1eac18c802d055e10ac02783d90036057c12385c10f560ef41d782330b6e131405443af87b21eac1a98327082a0ebc262c5830ef23dc428391f0875f0ebc7b2442b8036057c03484ad080e1eac18c804f048e17042ec83d9017210aa1d7c42314e210843a28c3b16590c6602783d90b7e40bc28a83ae84ab048c41684ff09a101a602783d900d202e40af801b0c6e095412385c1063210d4262813d0c8e1cb483543198036057c12a82470b8201a402787ab0aaa0d4c28c8233052631cc4f783188aab18b42c345198036057c12a82470f56170402783d9077a105428c8106882b0f642cc4247809e0f6487885c307a2091c67f851f012e3de212ac5bf0b0a))) (q (q (ReplayFast.packedGroup 6 0xd9e5eb83670bb10e6e1bf81d484b747cc8984025810e004c01280891a56096c394439786fe47321bdc8b3022a205a0cdc19b202102861bd80a0870f3f7428684f90b7e006c7f383870a6a25ac4a790b712d10e2682189ba870f26dc4e289c3214a247a1b4c0111f9e05820aec36902b90e168f9909c86e732b424141eb8a063fb2081c10320550286335863b0b7e18c43c886871fde0d6c18f8281016a23bc0f580a122e212bc25982a90aae07a4249837322ee498c1be43738c623fac7e7837286f719ac3c8835b0cd6470405a43698c5245dc0828940865f0f541dd826f0c7a19ac05a85730a8212cc2dc862b0cca177c91b8b8a844b42748fc8224847b19ac3c886871fde0d6c18f831d04f223bc05a832f22e208f425985c30cd618f413785b90c523f2c6c3849309c50d9e260835b177203dc4a0842714050d7e2868fdc86b70f541fa432f8cd61e443438fef063a0f5413c81ea83d318ec31886290c5a37720f1c10503c60cba07bcbd109822ee4094802f08f203dc29f81e9092d0d5e4318f9710d50d4e36486f30c2204f21a8c0671fd210bc09d84e484e30cf407e8270869f00542be862d0f810d362838fc48673180c8ef43358a223f72197c4c1128109c61378e3e80a7014c12d41f3917a1e9445d415b8c7a3e848a2837b04e2056a051c0a30005027e04f81f2862709c43e0426784ce0c4a09ac6510c6a130416e8f27026a16c218ccc59136d0c5e014833b04d61f02090c1d503a204846f542fda0760fd20f4c4931de507960989003039e124c75f84e283c307840f48e1a83c307840f28e4485d7038c69642e199a2443216dc12d21210b5e58c81b085971b148cf90a6830306041d581ce8573146c86d427d852e1a1a13cc4c100d507ae64281eb1fe909ce02986bf0281082e287820a84d321c443c841f10c9048e437812284630d8411840678986019a12cc6b12285095631e85a884a3006c357424f87c64962124c65710b5091e0f09012848309ec482423185d62302035cc51246a01aa111c61503a1087e6829260843703547f8420d8c524884271420ba4e62f4c3ed840908fd0576260815d249107ce09d81d483d7494c47741e383ea11c20dec7b724cd05d618f819c81d703ac16c415d921625020a3c67b0ddd04de17083e5041904ce4f7844909ed04ae10980070011049e3358bd6820f3bbc2f285fa819f140c6e5409d881a088c37f402789fa3f9a00dc0cf0036013c31b809d004e0cd431e826f1c7e28340ae836921c20f741ab80d5060645f204ec0cf0036009c19a863d03e5006e0a3839f0036009c19a863b0d5248641c481270265006e01381750256027408381470c760cd41cf85c10036013c31b86f506fa0de4120818306d225741c386e5181632b48f2409d804e05d4095809d028d04ae0a3863b066a0e7c09581370f8209ec1c4409d8c760e7c083809c82eb051c901802682b31fec36f8898828f009c92e85c281ef132423c853f0396126205dc27902ea01ea04bc0bb00f5006e07b8097019e013c00d833524ba1aa490c8a5f0222049c11981e30c7604ca083c27b14bd03de04b80cf2312009a04bc0cf0036051c31d85c1012e194419a863703d606f40838241049e38d48b79155099203dc8934147828e033c00d815924ba013c08382330435056609b820a828f051c86f851b02b210d4085820b022229ac22a8f7f09aa083e5b4844915fd051e04b804f019e006c105812b020e09ec260814701a2052c8158d1f0a750566067925d0035027600d8335122e0df204bc09d019e006c04b85c10c760cd40ac916f020e08cc13d85b706f237e40a94159843e0e2204ec0cf0036025c31d820b066a04ac09b87c104f6041a04bc10704a208cc118809d012e10845a18e611689025e04b820e8217042c0ac42318ab202720f1c1e30571087e31d8335122e421a10dc41309d22fd415c420f9f5a2c1a105c0cf03d73f8c00d41e383c61644305857909a62da2034c0691755078e5fa84e8837b11fc656924c836b335c67041758d920de20abc5530d31051e09e902b06ee07d44a28470827f18a409e9123128a447c29d413d9a123be429d407980f2035a099c27b0f81041e52f802681ef384c23240cf870a009a065c9f51155031e84a8ac6815f3b6c939409d97562cfc5d38e211701025e59185ed163d022e68881471d59009e013801b073e096203ec29f2051009e2de802680d7446c06b402780360e7c01385c2807b0354139402780360a6c01e807d004e092404583590c42006c027839f21e218ac0e9828503aa027c0358c770b71022e03e8249007a009c00d813d24fe10d203ec03d004e006c1ce839f009e0a5c148828500fa074c1ac86210c56022c93c81d500a230fc035892f0b71022e1ec90f1019501f631b834d027a015420584091fe616b428d90df07b247f4878832f2276262a01ec027009e006c01e824905661ea42cf839f06820a5c1428d4f07b22954878810b1a6a3b2c7748f210e02084c16f80f6807b009c099803d009e1ea400d839d073e0a4431b83590c5a189c3108c3921e229541ec81d3020e16bc2a8807d212e3f6c207851b15cd01f68788a5507b2042c04e403d804e006c027839f050a0d441ec8a55018e43c418b90c3020e16cc118402780360e741cf804f0c6e0a5c1488285007a022c1ec809721e2) (ReplayFast.packedGroup 6 0x3a8c11d8f450072233a00ec26b021209bc2e18003050e0a0413d80a300ca04a409d802f0c7618c42a980a701c6047c0f088c90dfa0dd41b5801d0575038e31d8631126e10341b788ae80cb473403240a384f60a04143826f0b8618ec318826d014605148f984551dae23240a580af01c647cc76b81450fb6078c26088c9022218ec318813f027a18bc15d83271ba648241df83471349038e2608160814703dc0ab81e300c9000e13785c30c7618c4135828104f6353c001814523ea01342f181610281000e140827b1a9e0a1c159826f0006145c43b8e9f1bfa495c7638d2f1e3622ec45e804101c601bc34587a4800709ec143826b02b2028c001415984de0a0413d8d4f070a170c31d863104d610bc2f18161005d055e2a98dfb1eb2272487d85472489052e1ab886680e701cc07bc51710ee3d5a050d1cd1c8602840ed8e9e80cb37ec1ae8e9d19ca34b478c8ec51c8203bc0ed806480e70a1c13580730982178c07b813b014e473467240f7898218d413785c30c7618b4900827b050e09b4135810902960aac07b414b84d6178c2608635085e09bc2e1863b0c5a480414380af91920782053c55321f63d62039c26f0b8609ec140828704da09ac1558073014e1764057814b02ae05643ed415787be078c08f8ccf126e072c4578156829705645e940af84de18d42e1863b014e058408f826d04d60aac143855303c202bc088813b005e068446482750dfa2efc0a541a1a19224dc17640af8c6a170c2ec8dd509c1029e136826b055609bc2e1863b04f60a041438635021217640b080a7015e05663238d22814f18ec2a980f7036609d422b84550dfa0dd406991f31e323a741b580a707ca06820abc3e11e3232246ce40f78aa603dc8f98d6b1dae2eba07bc55301ee23245808f5881ef106c8cf87830366281c74e876318c2237a039c26d04d60aac13785c30c7609ec143863502b22ee41a8864702c200bc84d842701ee0444213811f0c7618d42a981e1042218bc193807314c212440ab4073884e154c08f849704ea01ca108c6171191058619e8fd082b309b413582ab04de170c31d827b05020a1c31a838508aa162408f862f1f4210bc8fc804d1192225a0abc347029726dc4e4831482130044084838b0b7a08f2084c5c10716147402cc8391ead000e02c800281bf001c22c40318aa600c47ae40d79dce3b247b08f4d0d1e3d0a053d03f086102867218d2f06ba17e46fe828f01de3112018d0fb139204645a4401180620a641c58791002100c6050838b01ae18f4008866b04de0f5405380b5006245dc2b980dd896e0842018c38b002202841ea8031014e05841bf810901ba138448690df1ebe495c0a140dd81420f540b080d7071600443358109016a04148e0837f06da00c428d863504aa138c83481cf233e124c503838b065e246a06bc0310b85029e1c58790814337cc008c03107160f8c28e8839002206dc05083d50b86167c31e826f062e029c657839b1c7e0cf40ea919b027601ec191829322c1029e1c58e9f01ae3b9469780a701c20c7c80d80b51e0a127c17240d783b6076472181051ce9029e1ae83970cf9004601888390a3a0e2c1f1835d002232bc6cf80a707a63a7c06e85c30b3e18f413783171dca035c159831f1e360b7c13340d787160f8c1ae82ab1e0a085c85586db01be4222053c8390a3a028605085c2802300c441c851d0b860e2c65d835d0c7a09bc18b80a107aa029c78285a112a60c7c008867c814f02841ea838b04de3b94697835d0b9241643418e9f243637f4138837f029605048bd804d02ad02861c5826f1dca18f418b859f07c60d7479c8d7d07e2183c082831f20361b2c73a82e71e0900c61c5866917e218ec31885bf075e0f541c583172296047c01880a1074205141f180a7195e0a64149828703d2096406b8df51be237646f68d591bc606ec34640d78fd607cc15b40a7871600c4050863b0c6216fc1d783d506d20eec1d081451fba13e418b842b03d20964672884502b2089422b8455018600640538a0701ae1fea0acc145231e10d4864829d20d2124c0ac8a07073e1fd2112c38b0b7e047c1d08fdd09f21d4416281f31fcd035e1c583a10b7e035a0f9c8bd0bca22ea0aecfbd1175035e0f9838680630e2c31d85bf0cd23f743188517075e0f4c1ea842b03d200c45308fef01ae0da45f8815c83c3154c08f8b1d16023d820aec38b0c760df419e85bf023e3f7428b86691fde10cc0db83170c620f8c1b385d90aa6304c11281e1126e057487d8eef0bf6179411d415d9a623d0c7508cdd076100c61c5866917e20e2c215863b075e0f5431885bf06d20df419e83271fba145c0ae903f0aa60f8c20a8323053210c40888f95028200c42328347139111960f08d311d4248bc66e82f2886701ec02d92468863154c67290fb1a623a8473b86a71bfd10ae14084158716244a039c4e3119201cc58e8b01173a368a1d7c38b075d0b565de90ff05a9104e4fc8dda882318a43db85e28813151c74443ef826210b450543e19fae202a1efc6e104ea1154208853887af09d48648494874318ec1d0423d8d0e17041de40a1a1b608f4050851a877b0f44813423d86be08f21d8c03905e5090e03391c904863302106c43304190ebe33483f482b3056443243ab9232046c5b643a18cce19da1cfca5b0fe50e7664b91eb0b95)) (q (ReplayFast.packedGroup 6 0xae015919f17a211f20b0c8b510c2239408a89b0814f029c5104159877e2f7a059c5d50c4a186c31186270ca216f4126811f0166056405c884105520b620acc6270c3605d40ce90e107b2419c14b90e2827304e41ed40b7a3f602241268d4f016e06a48868477064102de05b91fb179603fc7fa8c7d2219055e63e8ff6825b19742b3407780ee2a82079cd07179502de12687a280ef02dc03b8ae5077e0b5c07940f9a1f20c1c1e540f3922a01dc3a48ae481530f44302407781520f4403b40a9877a47544c38bb1154202a40968987154203cc07c86a913ca0cac1a38111039e06646e88bb0825b2a8407980f90d522794195831f209a46140cc83b481f302dc07c81b1154104861c58bf081f304448c187dd01f22e1c328810881f303cc29581ce81e72a845d880f9130e0a8c1e880f30716047c78440f9922a0ef400d89e515420cac0798347218e04541199197114503ce5d980f913ca0a7c07940f98706460411082c322960fc2079cbb10bbe2a8448a832b18ce2da407988a3229a01de03b865e81e724545d885df022a036e3d985cc816f006c4f240b38c66149c32a862e8163166c21a407589ba363a035c35d02d20554326806d00d60a6c17c8d411d6205dc706406d88aa00ac0b18e5280d71934727401789ae10ea002c017236900061d18e9d05320c8c00080b100ea0e8c191800505da0ba4464831f0c2601ac61f900300d901ae00283a3063a0c8c7ad86130002232420d82ed0d3a0ba40fb9069092607940ea81d102420444086806b0a2a16fc26a82c480db10d42e085970aae1452000c3a302d206dc1f1806d093e12dc0ab805d01c202cc0ee820705e61ad400085ef05de3d6a059c3a31e6d01b618e832307460fd4343903303ea065488886690a29001600283a300da0a64694807598a201d2036c06d000a0e8c18e8ffd01660a6469985a505023462059d1ab0dda407c6968f5b04fe0a2c7718cb51d8902c637180870d7501d60ac83a3063e0c8c25980b503ee07c40fa83f5247a195c0e886d1219d01b6002815907461bea002c159074605a40db8323063a0f8c03680f3016619cc03a86890cde036c10381dd03b202c47388f3501121bcc37184b31eaa3d1c00280f906e23b82058c16907460564079867300ea1a2433783e3036e036c058855f040e02dc0ee86830cea416437380b3063e0c7409684012356167c2a98bf90a4211d4156879a825b157c03683a301f20d742ad84b31e660dc480c8edf0b923bfa07cc6b70bf9036e1d18e9c816703cc036815907460c7c191818d025a03e405980e101b63acc6bf8087015602d424384b3096e3abc75c840102c21ba489c84730b8e455c7464161889e0a0474540f987463a740b480750d1219bc0db83e30dee0e8c72040f380da05641d18169036e0c7c19183e303ae07dc0f881f507ea48f432b81d101561254368867300ea1a2433782071d2a0f8c03a86890cde081c71483e300ea1a2433782070d0603e483690631d323a6c72e80d70b8a0f2407941598746023425780b503ee07d434383a72222056403685150329056614c8157874634b20a5c5210aa501e605a8078827f144c86d413d8cce45a2081c103164904ee0ff8436820704ec0819001161d040e333813b0ae229b40818a19066204ec2898fd510d504ee2e08b17027628641e18aaf009e26e409e8e2712b104f609d8a19078604f209dc13b14d904f61dd8e39155d04ee0818b0f182a2abc334838f211d040e08180f715f9040e00d89b922de1a6c43540f787260e8204bc013012d038e55883bf14dd037e2d284a9198d035e0318085094242b2057c2df08b1019603281d4814f05a446f824f03fa2b52051c66b060902868bf8fb080e733e40bd807302de05e467d407382f6312c67940598dc215ba029cde91a2205b4714404b88ae115406191d88063096c22a401d85be037a001c04b000616fc02c40038096000c084801d0b86012c00181090c7607a418b8031028a014c6578065a1da466a029c0650c760c5c01888771e9634547a083fd1dca0d7439286931bbd00c631d834f09be00c409487c100e6014c657843303a202fc609407383c6087c7f0837680a706840f04031a3e605047d09230803b00c441c895f003a0f7c7a540318c7607a4291865709c221dc6fe8031195e0a6414981d522a60b643f5403189c221dc6fe803100a6473405083771e360bd409e405390ee37f40f98dde809714742df80030a3a0424029804b225a011c039404b80a6147431d80030212012c0bf804723e6474a025c51d0a2e07a4271804b00e701ec05f86c90205014e08480030a3a019431d83170a2e0d7403980a3126e014c09d8129005e1f042aa80af03c611ec1bb811f06a647a4464831b163a3c747a784f11c8d028e31d831703d218c427191cd06ee45dc1be912b2266073c7f090ff19ea2b84850829c80e70424001851d03d2019431d851700e6055c49b91f300a6028c11f859d2461028e2a9829d014e232458080d719ba3e9c069837e80a718ec18b8053053a0c9487f810280e718ec0f1837706fa2ce47f0853a80cb115c06a80d307ba040a00ecbd31bfa083c1c4844922b5000e03980f7021209b413785c300060a1c140827b014601940db863b0c6209ac09d85e3003a078c1ef813d11ce072c08f8ccf11922c746998f1f1e7a) (ReplayFast.packedGroup 6 0x1f1425f852e84b728143f141b584b606d400d852d0ec21aac3be425b836a1ef425f8081010a14ba0dac1b50401091e35582548447006c21e42018fc607d633f87e6836b006c21e865117c1004e00986dc81eb03d412a41a1834201ea073c07b01ce0752029c1b500a507ae88e82d88093012417440eb995e03ac03d41bb86f6249208bc3a5022d068e2cd81a282b7088c168411783d6045a036c16902aa01b208bc01b03ea06ec0ad811712663f744ce821f02aa040c036c4490a0a01b472782a51c1907d600d81bb0b8227744db815b0206326c2048255229a27120ddc1bb03d6056c2e090db172610245d441bb83d6045c7ee81bb037214d449841eb83d6056c2f2875483d7056c2f290270cd20fca011c023233d06ee08b8c6a807b115422b802d0079056e2e086691266056c86d81bb1fba045c0f581f5200e31ac50a41f5971e25ec58589fb0776376c5b98bd90fb605fa0f5c1eb0a6a2e3a0f5c53503e906ee0dc841b21b6056c49985c1037607ac0facba50a8e40145d141eb9aaa325c4c141bb971e35544bd41b98cd22fc20add0db003619a48478254822f19a4291862102220d5408b893302b626d408b86690a4618840888355126607ac0ad89c309fa170452d89da82b706e40ad41938a023d720adc1eb022e056c49990db032622444f48848832704640bf89e914f9045e33481170222148c30f90db09c205fc7cb840916d5045e86d81bb032604640dc84cb04b6170444a81170699064e0ad86690a46188408883551fba095427d85470326087c0aa92151eb9064e2a384fb0976056c08884f5029a064c3318361050e3b920ddc6690a461884088835503763e5c12a41bb823206e42e0825b17b23e5c447415b83ea07ac7ee90db02b628b47cb817e82b7436c0dc81f503763f7408c815b106d07d60f581bb12663f745158119037220ea0f5c6690a46187c0e3c11109c106ee33485230222187c2708fdd0cd2148c310811106aa26547ee86690a4618841aa899317b217044cc41b98cd23f741d391bf1a4d056e08c8fdd1f2e20f46a983a68287273c3e3888c826b006c4f5410d953e04c40e7810d0add03d60d8824c81db006c12a40718ac613e40ea84e5011e1f3202fc05704a1005608c870c8017151c2af8015200a39e42f285e90bd6158c33189e90ace140c28083cf0402122c02f81b700e2024c0dd8e83128a39543388faf0daa002c07a82a7077101c6243848d1b8201c42738d4880bf121c0db81f900be156c25784b301da06ec246841b00e248a47be84e71a7d03b60768135128a3a048548e7c826b39448548e4c81db13ac7d78e7d01da06b202fc48703e207d409a8e1f00be23c47d781c7001603d4049891c826b06dc0dc81bb048e373c9028d62802b3ecc0a18135002a329c1038b4e828700547d98ca7171504d67d98015058618e42a381350df207ac6538888826b30546538acc802b0b0c15b81b70a8e157c16e91550cc6197c4f483bb077e177c06782c70b7e130431a8651028629445748135071a3c9c00a815b24850b1e2a3865f0bbe0b1c1038b6c858f16fc161cc1505863e5c03b85470cbe27a42ef8a49019e2b8c19a88a08587151c32f820705890aee80881b903610ade15b85bf0a8e375c57a42b7a00e3e5c57742ab8036270a011c0290046490c180428f8c760e4c2e080030ca6148a145c84b1f7e213213fc3930036000a0bac27f0bae0a2c147817517c10a3e2df825b07b20e4c155428b84fe0a2c71c85d704b616fc1eb828f05570e8485b884910f60cac63380f30ff90a3e416825b1e661dcc3d2883b0fb20912145c27f0cce18c471c83931f3620b4163427f84b620542df90b7102509c61f390c7060e08cc8c382d284b721a4436825b0cd20e94600810284b7214408185df0cc20efc421424587863a441f4831104b5055e3288156802f102c00b409181220912121c091048502ee0f78c128093012405d426b93c2246a133c5df1cf22c4212dc3290f6a336c34a83630956077c6bd425593b217044d9825513a6274485b89d684b32f640bf42558b7e2762129ca5b02fd093e6fd864d1c21093654a85c1152a16fc5478a67152642dc548423f8d3605fa11ec3bf15d505268f9850f0291089640b8925023225b2110c4670b95087e10f88232042392210fc82b0442143410f88250b7e209c112861f189e137a112c82b0442143433385bf1946206441388291fa6298c40d421f844220ac10f8828844320ac40e8221104a2f6440f4221903e207427e88290b76209c2f28449044a0f7c110864d023e3e32112cfe51041088640e83df104e112441485e5023e3d3a10fc6670a1a085c2dd8826842f43046a8416182c2112445d4211903e1a54419420f803626ea0d9c183036506562ef8194834f0a940d3420789f63922032ccaf00c907a6319825282830eec6f9404d809a03fc0e5814082ff2d6c0f4817f157507a61f1820703d22d52103c5bf16b505fe5ac866902fe0e943ba41fd8afe17b471141e996b22aec8758a7883cb41d418c407180ba1184070900b00e1078e34089010dad0786920855280e300e403841d98b7e1b820b2c01b021205920d9c0fd00e9068607381d0833b060c1bf41958af60e720bfc5bf16a905ee15680d5229105d62df8e39023e05d20b7c63b21dd05b60b682f705c105b66a7905f0f11)))) (q (q (q (ReplayFast.packedGroup 6 0xb5655385df1549099e2f6826685a32e8c2ef8ba484cf17945d4410380360422010c57900422f0c2778cda81c7038c08185bf0a661812107ccaf22da0752071c0e3041d003e531800e81c70b44474826714de038c16b42d194de099c3a48ab084cf2c8c08182d104cd01f62de807d12ad0b4602789bb14de19ac5918a55028204844ad41418656050461d42c980022a0a163c5471add0b0e2838b52825b04b4302425b8f6a336c25583c306520f9c1f4869506c603940ef825a85830e548ae42bf958a0ade15b85bf157d0ade56282b7155242dc56142b78b822af2157c26f1c6248ca122cb4f0bbe2d42059c0b303d10126313804918d1003e007824483c7003c0f140df801e037a153c00f0d810a5600790d484c7003c823425b801e35ea0a7c00f029d091e00785ee845b003c8564227801e17da111c00f0bc10806007840283eb003c7ff41ed801e403a0c6cce5031a0c3a0e5c42f0bc5071667e87708383144408b41b59e56272a0d4c64d119105be2e0888482af141c52d41278a1a045a060c5bf139501f603e80768177103c20b85b88127006c00840859a0e0752041c1b1154d020648d85df123101fe4de88bf01262492016c49303a2075407f8074801f049c170800f010600b400d873e805b020c007802d00fe07143a6407f8106003c3ab8083005a003c040807f01761c2c0fd80848177020c007820122de1d042df8a630fb1021608a81c081070214100807f01062f3416081b4810b006c5e68766805b049c016872f001e1cac5e6873a801f080401682b7001e02ec04280c10cfe088c3e440c189160714398408581761f84060820102ae00b415b8085010627b466c87d082af199c3e540c1805a235a05dc12705c1003e09380850106003c3cc85cf0f39003e100802d056e175c00780bb0cfe1cdc0e287c881773104016c02d0fc607d4016c12702ae03041c980bb018200b4040808500fe366c73881cb240606a205dc0c1005a02ec1c98081010a020c7388f011a1e0efc79a40bb818218ec01680bb010a020c126816f07760e4c78082271d360de41f2822d20363c5a0b7c081010a07b4738839502de398a0f6c085010607b468783931e0107b60428f35072a3a9c0b7c2050515030601680bb010a01fc04183d9018205bc3a1876b07863c346d4878b061a3c8c178844682df0b64060c08102dd00b604080c1005a05be3bb90dd0ed900b6016854101820b6466d876a818300b42a080bb003606a40b780c083531ddc355875a82df0b4405d81a9044e00b41d6808105b21e2c18683e7208a0eec388839502de39b4116901a835300b41d68081010607b40d487770102020c1ec876d079a39a20f6c02d075a0204041822f03da0f643b583c31cd108be2a09118805b0b44041802d04c63a3c1178777040a1c4412383d90ed60f0c7894247872a3c1a117c263010600b488c822f07263c1a117c08307b21db41e68f1281831d1c88c8742805b00b405d863100fe0ccc11382951a1e0ab416180d1035614dc61c863b0c72059c13a87d901820b1c173865d1b0616946d340c181760ab4157822f0182453c04280830592072c81682a70a4e096c4f682ee805b02ec12382950176091c1138081055a0abc06a802d045e30443ec827504c63a1c73285a51cfd098e2a382d0848f02040418e6a83db020c04081a98726399a05dc2bf05ba02ec6b8807f010a020c6c681a91b521b2460b41a9810a02ec03f82dd035236f4172824683530b7403f8085017635c415f81a903da35841728dbb09e236cc2d7807f010a020c1318d8c857f06a416e80bb05ca01fc04280d51ae207b46b08dbb1a1236a415f84b509e236ca15fc08500fe0afa05dc2e503520b7417680bb02da020c03f901703da356c6c88fa509e2362a05dc2dd202e01fc0418be3035218c416a910107b202ec3c4863b06e50b5603f82dd0106364c17282d485db06a464882ed177a0b0c17282dd010201fc6b942ed835231f2173cdb909e23592172c1a90aa50b566c8865d1b110afe6de82478cba36ea0d4c01b057e0b742eb82e703520b54042807f02da0bbc1238da905da36f2123c2bf05de091c16e82e7075a0b92177c08101061e1c4a489b685cb05b42eb80b705ce06a416a808500fe020c1728db10bbe27b43e842e582da01fc17285df0a8e3712173c08100fe020c6b88d69096230bc6ba8d6d0cba0b9c176c5df05cb0b943ce42e78f0e44643cc42e5877e1e2a170c08101061ddc4a4801b0eb50b463c9808101060b4216ec0a5057d0b660408083076d0b461db824c857f122c04280830d2d091e123824c82af0afc0ab8222858f36146e285a51b6d0b0e63e8d1d1fe9055e042807f0106194435282c317c6055c5f642c38d4a40d432880a50586452c15880b901aa44d2161c6a5212602140418c1b193231d488b8c9c857f199c042808304461a941998c99222e15ca111c01b04450a9e8a782af066e0d6212dc07f01061d3c3ca82bf0fa106d62e087d0824f06d409381170a261434027825b00ca021404182230ca21a94228846d02af34740ab425b836a049c027825b056e0a9c3258be0854f045c02785130cd60a9a15bc6b10d490a9e318843d17ae1a6c4d5871a84b706d409381170a261434027808100fe1d7c38c8edd0e65088e21e800e824f096c3ea8633044606d40408085024e) (ReplayFast.packedGroup 6 0x3902060c06b001e41fc33480c10b8216fc1d28fef01ee348407580c715162e245c281fd12e9031e08f804f0006031c0838d51146a25c45c18a8706523232083c00f000601ac83f81a716ea3bbc2ee8bf51c8e08dc0e440f7801e18945dc8553023e01ec2408107090903ae0758b70818f000c063899681d7000c54289e9146503060018a1f14e627a4599400380d6006c2df85c100062dec4e58a87018206d486340c1818201ac1c781b8800701ac060838f0b8219a400d800316fe27345f88f9f12e9000e2f280c100d617042df838f0036038c00784491f2e03dc075835f20fe31843df80031f6e19541eb8cb281ef0304071806b1f2e179407587a504b20eec4f340eb80d603042e08b71204e279a060c06b01c601240848acb01820adc2e08bc915910306024806b07262b3c0848acb07423e5c56340498036012403580c1009227343d28049077e2682063c921136e323c4d0409f8bbe26da024c049004205ea024c06b0092027c8b780c7072a05ec071806b16ee154c2fd85011eba14440ab8b50818f012404f817b018e182418680e31f7a03ac7e390b300d503ae007841b0842108c593849d12c5031e035839522de003c2888f530aa6106c2df80e318c22dcc7778192813f012451c806b2162027c7cb8a30813f01ac5f985bf0a8228e46a88a34809305ec83b81f50092081476982448093096c0fa83e3018e03dc12d800f04ca31440fa806b009208cc11f839304fe1954174809f01d50126035863b04b60f8c0078c5101ee0e4c024827e848b096c1a0800f18a201ac1478252818f28c4063824484cb096c4b78c151271096e03585bf04a605ec12d80e300d6199c6518b890a1a326c5a8425b81c601ac3338ca30a1a3ef45c18c9b1699094e12983c304b5094e129825b94723efc51b425383ea09161948fd483eb22247df888a839324b40aa880e82f703dc0078a8502df0efc16b41098b7e01aa07bc5c100d7038c0848b8101ee01aa096c42101c5042609e8b8c81ef2e3400780f7170202dc08484290ba610b420d8b8b0bbe25dc54682a3025a16f408f902702f6327a096c0e3030e177c096855722be2b42084cb8b0bbe003c07b8b81016e25dc08485771c462a32084ca8d01ee2e042e98108827b16f405441098a4e08cc084412d96a62de416184cd0ac613b423140f7801e03dc18241098036431c4e740f7832a2e2a02cc41f01c5003e00780f711fe04243a48a8c801f03dc02c812d22de003c51c85bf146a43ac4f9400f825a01640848329001e23f46338b5118d6044482e83a90c3e04f2007c0f7001e042600d8059025a273c8b781f481ef04240e48ad080b30164187816f00b2222c00d810900b2087c42a80f7001e20d207bc059025a0c3c07b805910ea1fdc00d821f1c2a01b621180e280b30164071406b966a108464b8b8a80b3016403582f1003601644e7406b91fe0166129806d0a0a04b42df805911f611247a5806b236d01b60968253048a16fc86881150b8201b46368a35216e28e2036ca3300da2dea0e4c5bf02122b2c7de8ace82a305440e44253825a094c286825b03f623b42e08bd911f1096e08485c10b7e2b3c56490b71595094e122812d0a1a0bcc0b4801b028a19346f14245803604b445b82450a1a0bb2122c24521a204b2122c01b03eb265c08489a7139a16fc53189ca828703940fa40218042096a096c245025a2a2c0848acf226e23f2096c109025a091452c800b11b104b61228109025a234447f814307b2231c1df82c70aa6275479d83a90fed050e122812d058e154c0a18f58825b080c09683e8848b006c12a8109049a2b1c3a488f682870e4c47f41098286006c0848245021209940e080e3022e13e4129828b05b223dc658824c85170704173817e84a7296c1298b490ac5099613282ef0212045c27c838f0b820a2c2a983150e6a0b1c17b4315803604546e580f485ef32fc13f428b9116220c145800b0fed0bbe084801b048b22dc4d0825500162732084c11704ca14348b782ef04ca045c27c850d22de038c2e082f70b7e047c00d8145071e0bcc6018e0102122df4122875d0e690bde00d821f110a21d43ae87f685e7045408c88ec82870bdc1799251151a23fc00d814285ef23fc5468b7900162e32179cb8d12ee006c4e782f317022e2c2de8077240e2a32179c237218e2a32132c01b04ca273c51d82f717023ca41328a3b05e623fc00d89cf1716177c8f1925118d6045418743058036273c83b897685ef09942de80771f7a0bce1328b8c85e31f1c5464265822e0994289850d05de0bc44768a2718da21d2178c2650976045c27c85130a1a0bbc34d87cf0fed0bbe00d88b7043e0bb664a89be85cf07045a585bb16a23e5c5a6426584ca0b9680380e284cb09940e0801b04aa23dc518897302fd099613282d98a8e045c27c856284cb006c12a88f7146231b44414187996e0a6c0718bcf05ce0b9416c86330c620d1464382ed199a338c2e1859f196e0a440c38c71185246f482c868304ca05c462d42ed85da335422f8ce305de0a4465b42ef8c6618c42e1859f05ca321c16c834505ce18d463891bd20b21a0c13281690a350bb63198635086a0b9464382e70cb2101c34f8c3723962fbc638859f06150b9e16c8ca885cb0a1465b41878c6218d40c3851a85c342fc5b642dd88ba038a16cc297196d)) (q (ReplayFast.packedGroup 6 0x3d6a032cbf922e101260918268808b170409383a50036011400780650f221a1c17481b500d21762022c12700360514006811709f2093a006c045001a19ac02483a50b7e04fc00d83f503e6409a024c01b001a0114401922700920eec0a08660808b19ac2b98111039e066433581f100e60114351868680e719ac164800f18a20e2c3c880b5095e040c30d811d20a6420411f4045822219ac16481cf133605ec0c3830f1c56003c0ea81bb008a01cc006851a837704440bd81870cd60b24187801b001e003411280a3000203ec11b8119218e2a020c3c66b0592006c00781d5074a045c7f78069195e02ac61f8186835f009c0ad82bd05a90036335857302224534093830f05da0bc400d82f30a8200340d7822b03d2045447541af861e01fc08a80810cbd01fe03f8d9c801b044409382ed05e20bcc8a6866b0aea0034271841b00362f1c11580011aaa2fc40dd400d835e135c0068531092e122447542f3a29a04441768127195e06341768caf05d2021c08191a285e3049c0ea914d195e073c082818c85db19ac176857285df177c5a342ed87460bb41c591a285db0a6c08883a3024e014c18741e9824e009c2d18253018607a42718ce9000105ae720816b1d390b9e7ac85251ce5071e06181c685c3066413342d781861382169c54704f230d2168c0c31d8103ee04f80fa859f030c04d42c7924a27ac04f8fa281c7118c07142c38886038a160c44101c50ae622280e2856f117c07142a788c2038a151c50b01c50a2e22d80e28513112407142798a02038a13bc5211fe9000e29e800284cf14fc001426588ee000a12dc54f00050966263800284a71944001407d8b8201f2128c3ef194909260078c8480ab102c02a42458c760b02091c58b024508ae4f5809f0c09083e7df802684170efc4d141d985ca095207dd12f004e03ec013912f0b7a076207dc09f01f601da0dec1bd09bd058e8b2830e800b00a4002816303190766838800083570cac19489fe818f031c12a41a9992e009a0c8d1e107ed04c60d58002810b03cc5324027803626dc01380851231009e0138ae90e922a92047c5bd000102160138ae9154a0efc0c84071a0ee0002013caa5004e000c0388ca7123101c607181a9001e401c5cf4027804e01c400d822b136d01c65528071009e06a407989b680e3009c5b68aa5168a006c4db8085011e016424640278352009c0078b9f130a07645a2856300e2140c09841d98352003c4c28b9f238e20e42b14027976a2a9448c820f123206a4552865103b2082c02780268353006c4db898b0352000411b876484570eac0d88aa4841f002c5cf4027804e26da0f6c50501c506a609e8bb4826304c4187419185ae2a920c0ca510bbe294a0a0c01b013e0c7c0ad8141000208dc1708c1f01c5056e4c685df131505062de83d0813f027c4f541399b8617fa090c99f0005043613382d08187130400140b397a2000a04dc5390005022e238800280d7143c0864069822e038c32a8127027e01ac03281a8809b0134329829b17e101360268655063e0b4c885865305660f8c229840500c20b7c09c83f720e643341e081ec809b0a4c13b400f816601a418f91af0776003c06a80c304f2376c001400f8f5e19ac090831f235e003c04d808a801f038c3d783a50cd60484000800f063e46bc1dd9251061e0504210820f030206440bd9171049215740268052828329dc63f8a24809b003c30e801b24a2436c03a87af074a19ac090830f00d20c7c8d78181009a022e148815a809b13040718bd1009a14fc253879f011605c469e40698f5e49441d282b8800308ac0a0800100060f8c20940278f8e0c3a008c02701c5000654d8001121e006c3a489de8003004454d800115be0efc331854d0a96000456f83bf0abe006c4ef81b70fa60fa41f3866101ca0b8c1538169202215044cf801b033211c4832401180022b7c5ca8c192001000600d824504a601a45d5801104a2291c1c68a9b13be0cac5ca898118760eec1f8800122ae151c7834251848a094454d425387c60502122c245045708ac5ca4011953619443eb8011148e09464ef832b130232345d541418282291c5d58bad0db22a6a122cbab175a318c8ea414195be3a140a0423f8c4e488c649414195be006c4c089df1756050454d422b975a3ecc5d541d98bae05ea02ac4db00a906a6333857303b206a2102cc7301c5061e07180190d9e06a20bac513043e143445c8175117904de0ee8136803b31ac00e405f830e017a0fec18724a907d60c384388347061c0d1409d830e02720e4c1870ac902860c380a08383061c90041b9830e475a0dac18720d1069e0c38f9a8203061c0804193830e3c9a0bdc1870aad055e0c3822a8213061c1674107830e196a075c1870c5d031e808824c8183061c75b825080d7061c016855680930e8c343400f830e19ac2eb8bcb1f3602948fd903521a60a2493e400380d617040018049159e000c0248ac900d6003c2df8aca801f42dc0714003801e000c060816901d6069c0838a3102aa031c035410781d6154c0358547074a3d62060c0eb00d603040fa81c1074e354c0bf40c18182410407140c1818203ae0358003074a22b2060c0c100d6003c00180eb0b820e9433485bf009e045c28b83a715062bec14c85fd01ee061c02a82a9120503de46480e281d7190c08b40c7874a) (ReplayFast.packedGroup 6 0x3e4c7244025804a004c000800b01262ae2005c0cf001605bc04f4025804a033c0058069013e004c00785d7014a094407c830f0f42479c14481ed141e198c03b83bb00520d4407584bf09ea053402b81cb0939015e007800b087e01a42eb80a504a200a431e8bb901ea00bc120805681eb002c0078129067a0abc08740eb84a6030c0d38bb90ad604849064025801e15040678013013e00042a482cf08ce009457587c3004d00961df8024819f000406780dd812629da067c00b000201a405dcaa7032a009a02bc4c3084e161420c816d017500a631e802906760c4c14b81ea8057198c2a085490115009633185410a92440c045401f8656004c0078347194e044406184e1015213e47248ad88017007c000800b003608ac05a8749154e00844ff802500020564089800f07760f141e3805704de037418781fb022a033c1a3834b065a03d40e183270472320c0cc83810a52022c061825b223e4484015826681bb09bc2cf83911dc6086415c8200816b03ac48d400b8026003c4718aeb14ca329c00580c315b2027c054c00f06560d1c088811502c5027600d9077135d015e0318077089a112c02b408f801e02746ed808e813b004c007819f1bb6030c84180b4811f030c06e408d8026006c10589ae803f007c034c001041e263483b8134803f018c034808d11aa0ae400d801f0455023603485d7001e000400d822b011a066c0138c9705a206c2046c01304e2238a03ec2bb07d101a6034800f0026006c11583bf11c608f40058ad90362329c08881150186058a034c013003608ac031800114ca23541e282b905820f1c5538057a0ea08d411c81590226098a00fc2b31bb6003c0098a65000243cc167802708ce31644f6866307ce0fa411a854d0275004e00781230026015c00f806917fa28fa034c54900f9015e00f854900fa093200fc069003e023c009808d00ae024e09681a8811b094c0078af7003608ac00981ab001e030c013857b069208cc18f9195053e41c42e882d508ce0b844a44069813a004c172801b000238dc12a4013802601a401385d7003e16f40008c97025a010a034c01f0b7a01a203ec2790ac5004e1c5801f0c7a003c0498253018601f4167801303c212dc01381b90f3501f6007801f00fa0e2c049809d0c7a0234054826f24b6457407d9023011503ee0618d0d035a138c16590028153024c129810281270e2c049409d8b7a007a049c54902963d6203ec01f0b7a40dc1c5807d0126147441c8cbc80fb01a4013801b063e08ac00081e504660a0c14f918520e20eec36682d480d3000403482e512f901a600d907703b1015e59b8a2513d229da021c2e5166d007e1e8802700ee007c2bf800f0a92150411082ce803f0f4432f401381a23f7a007c0430036003c4e3801f03b2003e00780570026093407d8bf71501015e021800d00260044540401f801a0042009c32b00260d1c0078043001a2422009c00f040e015c00588f4801f015c09e8013003e010c007824d063e01a418783a31aa60fc2034c0010026007c540806914ee1094021800f049a142439140698026007c5408043063e353c1198069210a0c3a034c31f0bae02941d1904f07e1007e00980f30026015c021800f00d2000418f82b307c6007c04e810b086a18241d18235192e3ab40728309184e0fc2034c04300ae01f40134013802616f405480568027027400080430682015c0348005244e0c1c009860680d3000411b896d040e25f202bcb6f00ae081c5d040578036010c553806913d5010e02b804316de04d43d88010813b41d40004043813a010c00d8057100a0042021c057013a027c01380eb0bbe046c1a58661077e0f143c68c671c2a044c19680db0c1a010c2e583ff0be2089c35986d5181e2a740d2865e82b30c440ff83ea81d7009c0ac88d4813b2a0400d82bf00ae23d43a489c680bf05640134057841e04d45758b6f154e08f402f8b4718de06c4187816500ad017e553832b01e60ecc8638ebd1319015602a824c80b3484c133405796de355c02c8fc480ab080c46a40178b7e166c1ca82e90c76005c314862b0139005e00b859b04f6091419d90a10c760e54174862d02f6017a00bc59b00ae0e54174863b01d6015400b819682f7175c24c415782ae0a7206ec01b01b905960068aeb0222073c0cc8aa7047a1b0c52987530d5227aa0adc7bb00010506553826b047a45946ed80c28273246c5758749154d048e8a68004823b432403b828907a2047c7a78e0f0722137418781ed1f1903ee46a811b1501037684189ea816b006c4d740ad8186022c13384df04b64052051c15b0cc1027e00d822a80ff10440de407385ce3d42002c00522e101a600681b080cb45b4174402585aa1982002cd1f235e006c022831f0646001414b9171004a0194056807e80cb006c3b4832304921a1c0f883bb016a376c12d4025808a0c7c032800d036216f40008535127d0016002866b004a0e2c1ad4025808a0c7c006801b00d1004e04f815b046e06ba002c27d000a31445fd82a902050016335827d07da0c74191831f003601141878025207a028c009813902ca0a64002823b031a406c0ad81811f2a09cc47040138112021c39e8013140d0096032863d04de0c7c022801b0cd616f401280b50ae6040c31180dc804b1cf4009802480d303ec0d5834680cb011403283d1052e))) (q (q (ReplayFast.packedGroup 6 0x67403980d3011634047d8401f8002006c012816b1bf6011c00f8169004e14348cd814501fe0682013c00102d200940b58dfb008e474478c8caf1b3a45b406c8e41003e145c26e8f3f007e16fc143829300963b8c7628f4904260c2c16f800707fa11340a78260804b0004013801b02d200946fd8105195e073445e85bf02b9009e0008169003e32e428680972332170413f402586fe02fc8b6401f8002006c74e81691eae05cc0bc8e411bf60dfc152919d018a0a3a00cc6d1003d004686490d8801b0e4c000400380020e9400182d90001000e016802502fe00440068003005200941f1817f0236236a002c06d18c1000e000866907f20a34000866907f20c7c000866907f20a6400085c1000219a402682c902d2000c1fc8005036e00941f184351a5a00646cc8e971e8600cc88340199a5a3d640278e9c800b000407480ab187e0064013400380020014000866905920fd402281ef03a2010c000866904a6041c24880028087000408b866907ea0114895818903de07442df80d308ae0b24029848f0a92010a029c0010cd20fd402281ef059201ca022c0010cd2011417e404f83be0ec2022c0010cd20b241fa83f905ea011415682db0c760d6c1468281053245741748be1009e014c13b81d1092201ca029c0c904ca026c12c8cc4809f000433483f905020a341ad83f505ea1dec0448078809b00140004045800219a402681a6805b00b40004005804a001408b402d827e0112014c001003600a410f813f03b100a60008025022e05a4002c0050a2d009600083a5000200b40148127004a013c3c180bd091e02fc0fc87df00e60b3a027c001004a19a40268be1059a0fe2012c0010cd22fc400085c10002045c0128643009e00b42df90c909ba135c014812709f2014c65c8f4901823b1414488b080a7014c08a8dfa80a7372c12a40258002045c2888029005a16fc86484dd024e13e40298055051200942b1889080ab382c6da81bf1d5d014e3fe88011f2e1fe2018c5c1000100b60008117005a0a643268912805b00042df81170c9a00a40278511006203da013c5bf004d00a60008669022e19342888fef005232bc219829900f645b40c88ebf215d00a60008053022e00a432685bf0c8600b402780f703921152029c001022e1934016851118a2040a021cd491f060b747c4402d800200a408b85110cd218942718fef00c900a600081170a2219a40148be10c9a3fbc02d82e8805300042df81170c86193432a84dd03a6135c02785110cd23fbc081805b008600a40ea802d1c59010e00081170a22195426e81d30206165c32184d7009e19a4060824b15ee07d2014c0010cd2055c17f402788aa03da012c5471121004e2df8000801f3e247c882b71a91002e000850d233a000600d800b0456004c000858b001e009c0128487016e024409c81110bbe0d2c06d81b10c0e085453288d517be0f940a84025804e08ac0148013001e014c55c8a650b46030c01280a911c5009600780010052004c02980271572168c06182530016010c5328055033204c486e820d004a283c03f84df038e064c08e4055801e00a4000800b0baa094c056808b0ad62982029c053154e0b54302405380020efc12b404380261e843c7805f0fd100a6009866d001600042ea802904a6041a014c0130cda002c00085d50a92052c6738106804b003c0618a9f061e00040058253019a17542b5812101160834082871523da137407380528017006c009800b004a2ae4575894d0002003c21689af0102030c0598343004e044420e85df1f720d2a012c0270016004c4a68aeb001e26bc80285a30a82022c9358a648017009400582c6804b01a449f400b80161d4c0078199045e022a005c00b0a923eb401382a105dd002e00085bd001e000403b8289048613e427940018016009400080930085007e25382ce8017006c014801f0002016402a83bf0016023c03e88b280b30b1c00f400b8052007c01280550016258486b8b4680170004096800f00d60c3c005805880ab0094000893f14ee04b46aa4029804a002c000800f045600a4652830f00aa019c53b4055845605bc00f4029803e02d400f802500021d2406e401f8026299400d89af0052007c47140298026003c02a8029194a0c3c00080251572002c033c12d00b307b40714029802600a202ac001002602744a64025804a015402c8067077e2352033c05900aa019c1df82d30499016603380590a92002c0098f930f2d0156012805900ce01c41f48dcd00a90166012800f0186019c0008027192e106c05984df0a3a062c092818900b2129c07b4067813e019c012808301033f240134067801e006c1158067004a000406182cf004e119c80e82d501520202033c54102a6006c03340718026238c6538a6480cf01c4012822b0106021403386cf0566157c00586091d5e3dac7c381ed026d020e009800f028204440414085810a01c4007856b15ed019e0078067213a006c0a44085804a003c0058253014602146618067213a02341a081488147004c10d81f70f09021605c84af229101c600d822b00e22494009894d004a22cc3a4893e804b009404f405781de334a012c08500ae00941df815b0145021602b893f004a01a655382d51f45015e07980bb000100960098a65000200943dd894c804b004c042400b80260094005802995b2) (ReplayFast.packedGroup 6 0x1e0068009000d00660068009009200740178eeb009a3b3c109804b1e4a0b7c0278d3b00260acc38086bd20b20874022811f1ef1003e17282550072008c00e8013042e0092005c89d004200a2003c0450cc1000e006801d0056002c2af8003005e001c0a59150800f00bc00c804f0085000e015800f05ae0064003804f0005003e027800b04f2150c2af814b1d7600f470b8ceb006e006c6a681770076063c65580d3001d00f60058279000e013c72c8d4d02e2014a015c00b0abe137c061814b04f2150c7c8400b8056002c01f40038022004c0258049007600f400181ed038a01447588e4f0e3e3bc2029c011007500ae00580ed005e0d04879801d0056002c0cc9151018d011600680450bda17945274051851207b46a040458036014402285e500450146022801b0022087c1e1815503da0a241b240458be617942fa8057008a0f0c028806100a62f0a022c0551892007425c804500aa1794036805b0546016202dc4d502320166008802880af389c02ac5e500aa00c4016405387d2014c1f3405586521794018801107863f5444e405383b6050a028c32906c5001e17c8006809f0a6c00340018002001a01bc037000d01361488006803b0074003404b852e001a024c285000d003e050800e80230044003400d801a001a023c57918c2106c603843f0409011601a8ed509c1003e2a4800e808734e47b582b71ee1000e00181328083000c42b403f8006032a01ec00309ed00ee001882c8003192400040398cce000201bc645000100d600182be8067000c55b402f80060f62016c00315b900a6001885c804b000c4d44023800626b200fc00310b100763268000802f000c4a5401187520002004c003131e2642003c0011972006c00e80070a2200240118011003e03dc32385c1016233b48c78109002d007e14980088023002490e8001004a3c6401a80111dc60b7c004801d000e144400f85bf0d42115c3708f3f093e3d6401c829503be3a72011c0090526000401280230012007400385111972006c32185bf0b82115c07b81a3067e30da012c28d0011008e001849f1e32008c0af8f36804700d40088ee305be0184003801d003e00b4123822d0d0608c47208185030634b46fd921b1d39004613d80098002007400385110b7e170400491db2192008c7ad40098002004400485bf1d8a34b401b8213004a3a72004c2990011008e0118f3e80130004003801d030a39040c48dfb01de3b140208e9d03b600247a880110426018478c82df01ca16fc6418f49184a1b8422a8f5b094a0fec13140259a5a3d2400f80e100de1a0c82c80288013007400384a71e923b14008821304ba004c0048f19053a06147208e9d03b6039406f802480130004001801d000e129c7a48511003e170414c8d2d01ee41e421a8d9d090e051c37782b30d060ce482c80091eb50046771828700023b1400e80070a22007c696805d0c860a042df85c11e320bac6bc86830d0a19d480680111e9203dc180843519da121c04c8d9d010e014483c802f1ea20fec25084730066047c251879a806709b4158811f0f35004665c8c25094e00f40e08f5b1ea209b4114836b05c6262472081e71e6d001e00085bf0002001c008803300763d6c8648f3f0b82008a01dc4b50c0100ce06a84568047043403682c4800f00047ab8f49056e0a2c6968f3f05323c6400385c1050e0a4c83c8ee31d8a3d440198023015e00ec79b830305f63d6c781879b0b4a0ad2011c0011e923d5c15b8d2d003a170414382931d8a0a2c79f90791ea200cc0688ee30426008c14c8f1906ba3a740b380e51dc639041cc81db0606037c7ad4033807e0d747ab82b71a5a0a6478c8ee31d3a00cc2758e408067000c07284a104260b7c031825f1e6e00cc0f180090c0900fe0018f57056e34b414c8f191dc60b7c05790ab00763cdc74e80e501ae075c1ee403b85be00cc01ac0e51d3900ce85580d7005b077474e40079eae0adc69682991b3a3c641498ec5050e3b8c109800700530024012c11f1eb5007600e8f57002600947a482b7051634b479f8caf00b60a646ce82870526180c78c8ee31d8a04ac7ad4025802600940258d2c804b004c00e8f57054e432479f401d80020094014802d0cce15cc01981b70abe3a7400e8dfb003e006c2e0830119da10d488f8487179639048d881db1d8a082468b8d9d195e34b2019c0010052004c333802d0ae61b8400e912d01ed00b6009802d1e7e009400e8dfb003605848648f48805b00a4012801d1bf6007c00d8003000222f410f88530b8216fc02481f31f4605d2014c517004b00040018013004a3d242868e9d005206dc14480a6805300a46968e9d01c200746fd80350996007c0168e7301e2334a016c01f1d3a007426580291a5a03846fd8035020a015c72040298002004c0128f4900c6143400e8dfb1972025c6578293053236742e082871d8a3c6474e803b04fe3b8c04a919904260c2c3488e41058603bc1114027834e0122012c001094e143400f86e1025e3d6200ec001003632e40128f3f0c86007400f85c10b7e1b8413a8f59004e143409740278092125c0fe9060803b044400d801f043e32e401280f7195e0a4c14c8d9d050e3b1478c801d1dc5009603a89370002190c2ca8100803f3a7400d801f1a5a05a40be8177247e3d5c6fd81b301fa03dc88f84a7020a)) (q (ReplayFast.packedGroup 3 0x2c007802d1c4e069c00b400b8006001c00580050062006434d8b608033000c0028579001e00d463c8032801f01143da400b8016001600c800f00090066001800f003a013c004846f000200c40068011000e084443c823718c2009c406400f803a013c0238007008a00c4007800d21d61ed44fb400f80061a6c01a400980120a8c005800905460016018800d0022001402087a4801700c40068011000e002c41e4009800600342cf8035001228b416287b48013000c01a804f003a00c4006804714c628a2003c013000e000c00482ab00220a8c10f4009803a003c0068013009600240178f250032001c491830d13c5) (q (ReplayFast.packedGroup 2 0x440038001001622648378a4080170044003800100da002c00a883a8017001401080068007000c515400980062d72002c003006a0004003801300221a6c00f4001800600c40068007003a0004027800908de00140058a45145a15e40368c790de2288c0d389308017001400e804f001211bc0008031000e) (ReplayFast.packedGroup 0 0x3600c4009800b000200240028007001a0084001400b801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30164 : (runProg 6 (evenMask 217) (s30164,get4 s30164 0) p30164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h43 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u155 := (R Z3572 u205 205)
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
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s30164 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4748 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z773,(R Z5431 u100 100),Z773,Z773⟩,⟨(R u1 Z1672 1),Z6128,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7136 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4866 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5549 u60 60) u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1921 u117 117),Z6420,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3327,(R (R Z7383 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z421 65),Z5036,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z5680 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2247 43),Z6757,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3895,(R Z7646 u28 28),Z3895,Z3895⟩⟩,⟨⟨Z575,(R Z5301 u60 60),Z575,Z575⟩,⟨Z1393,(R Z5826 u60 60),Z1393,Z1393⟩,⟨(R u121 Z2541 121),Z6955,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4396 u93 93),(R (R Z7808 u40 40) u104 104),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4791,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z5458,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z6200,Z1724,Z1724⟩,⟨(R u121 Z2957 121),Z7185,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z291,(R Z4894 u117 117),Z291,Z291⟩,⟨Z1025,(R (R Z5579 u60 60) u93 93),Z1025,Z1025⟩,⟨(R u7 Z1990 7),(R Z6496 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3412,(R (R Z7450 u28 28) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z467,Z5200,Z467,Z467⟩,⟨(R u84 Z1220 84),(R (R (R Z5702 u100 100) u117 117) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2295,Z6832,Z2295,Z2295⟩,⟨Z4024,Z7697,Z4024,Z4024⟩⟩,⟨⟨Z621,(R Z5332 u93 93),Z621,Z621⟩,⟨Z1436,(R (R Z5850 u60 60) u120 120),Z1436,Z1436⟩,⟨Z2626,(R Z6998 u28 28),Z2626,Z2626⟩,(R Z4464 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4813 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),Z5494,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u43 Z1767 43),Z6268,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z3103,(R (R (R Z7252 u28 28) u40 40) u104 104),Z3103,Z3103⟩⟩,⟨⟨(R u71 Z321 71),(R Z4952 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5613 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2115 121),(R Z6568 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3491,(R (R Z7517 u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z487,(R Z5235 u100 100),Z487,Z487⟩,⟨Z1288,(R Z5743 u117 117),Z1288,Z1288⟩,⟨Z2401,Z6865,Z2401,Z2401⟩,⟨Z4195,(R Z7744 u28 28),Z4195,Z4195⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5376,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1558,Z5980,Z1558,Z1558⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z7028 u40 40) u104 104),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4839 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z5517 u93 93) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1833,(R Z6348 u80 80),Z1833,Z1833⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z7300 u80 80),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4987 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z5643 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2185 u110 110),Z6672,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3609,(R Z7591 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z541 u107 107),(R Z5266 u60 60),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1358,(R Z5776 u120 120),Z1358,Z1358⟩,⟨Z2461,Z6911,Z2461,Z2461⟩,⟨Z4283,(R Z7767 u28 28),Z4283,Z4283⟩⟩,⟨⟨(R u7 Z716 7),(R Z5408 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6052,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2828,(R Z7068 u80 80),Z2828,Z2828⟩,(R (R Z4711 u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4770 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z780,Z5437,Z780,Z780⟩,⟨(R u65 Z1692 65),Z6144,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R Z7147 u40 40) u104 104),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4879 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5562 u93 93) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1931,(R (R Z6432 u40 40) u104 104),Z1931,Z1931⟩,⟨Z3355,(R (R (R Z7406 u40 40) u80 80) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z428 65),(R Z5040 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1184,(R Z5687 u100 100),Z1184,Z1184⟩,⟨Z2255,(R (R Z6774 u40 40) u104 104),Z2255,Z2255⟩,⟨Z3976,(R Z7651 u28 28),Z3976,Z3976⟩⟩,⟨⟨Z587,(R (R Z5307 u117 117) u120 120),Z587,Z587⟩,⟨Z1424,(R (R Z5832 u117 117) u120 120),Z1424,Z1424⟩,⟨(R Z2556 u117 117),Z6973,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R (R Z4408 u93 93) u117 117),(R (R Z7824 u40 40) u104 104),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4796 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z5467,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R (R Z6214 u40 40) u104 104),Z1744,Z1744⟩,⟨(R u121 Z2961 121),(R (R (R Z7197 u40 40) u80 80) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z295,(R (R Z4901 u60 60) u120 120),Z295,Z295⟩,⟨Z1049,(R Z5588 u100 100),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R (R Z6514 u40 40) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3425,(R (R (R Z7456 u40 40) u80 80) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z473,Z5209,Z473,Z473⟩,⟨(R u57 Z1239 57),Z5710,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6841 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨(R Z4044 u60 60),(R (R Z7713 u40 40) u104 104),(R Z4044 u60 60),(R Z4044 u60 60)⟩⟩,⟨⟨Z629,Z5347,Z629,Z629⟩,⟨(R u84 Z1440 84),(R (R Z5857 u117 117) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u116 Z2640 116),Z7003,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4821 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),(R Z5499 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u43 Z1773 43),Z6292,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u116 Z3115 116),Z7262,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4960,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1112,Z5626,Z1112,Z1112⟩,⟨(R u121 Z2128 121),Z6592,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3501,(R Z7528 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z491,(R Z5243 u117 117),Z491,Z491⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5761,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u63 (R u43 Z2413 43) 63),(R (R Z6875 u40 40) u104 104),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z4216,(R (R (R Z7749 u28 28) u40 40) u104 104),Z4216,Z4216⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5390,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1564,Z5996,Z1564,Z1564⟩,⟨Z2738,(R Z7038 u80 80),Z2738,Z2738⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4845 u100 100) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R (R Z5526 u93 93) u100 100),Z943,Z943⟩,⟨Z1874,(R Z6364 u28 28),Z1874,Z1874⟩,⟨(R u126 Z3303 126),Z7334,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5000 u60 60) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R (R Z5648 u60 60) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2196 43),(R (R Z6688 u40 40) u104 104),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3644,Z7597,Z3644,Z3644⟩⟩,⟨⟨Z546,Z5272,Z546,Z546⟩,⟨Z1373,(R Z5781 u60 60),Z1373,Z1373⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6920,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R Z4308 u60 60),Z7775,(R Z4308 u60 60),(R Z4308 u60 60)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5413 u60 60) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6068,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u63 Z2833 63),(R (R (R Z7077 u40 40) u80 80) u104 104),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4724 u60 60) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4777,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R Z5444 u100 100),Z811,Z811⟩,⟨(R u65 Z1700 65),Z6168,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R Z7163 u40 40) u104 104),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z262,Z4884,Z262,Z262⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5567 u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1960,Z6452,Z1960,Z1960⟩,⟨Z3375,(R (R (R Z7439 u40 40) u80 80) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z440,(R Z5047 u117 117),Z440,Z440⟩,⟨Z1202,(R (R Z5691 u60 60) u100 100),Z1202,Z1202⟩,⟨Z2284,(R (R (R Z6788 u40 40) u80 80) u104 104),Z2284,Z2284⟩,⟨(R Z3995 u93 93),Z7656,(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩,⟨⟨(R Z595 u80 80),Z5314,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u84 Z1428 84),(R Z5839 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6979,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4422 u100 100),(R (R Z7843 u40 40) u104 104),(R Z4422 u100 100),(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨Z35,(R Z4801 u100 100),Z35,Z35⟩,⟨Z859,Z5481,Z859,Z859⟩,⟨Z1757,(R Z6236 u80 80),Z1757,Z1757⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7222 u40 40) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4932,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5596 u60 60) u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),(R Z6536 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3443,(R Z7470 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z479,(R Z5219 u120 120),Z479,Z479⟩,⟨(R u57 Z1248 57),(R Z5715 u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2332,(R Z6845 u28 28),Z2332,Z2332⟩,⟨Z4079,(R Z7733 u28 28),Z4079,Z4079⟩⟩,⟨⟨(R Z649 u93 93),(R Z5353 u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1464,(R (R Z5864 u60 60) u117 117),Z1464,Z1464⟩,⟨(R u116 Z2646 116),Z7008,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4826 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),(R (R Z5504 u60 60) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6308 u80 80),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7278 u40 40) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4971 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1123 u94 94),(R Z5630 u60 60),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6620,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3519,Z7538,Z3519,Z3519⟩⟩,⟨⟨(R u43 Z497 43),(R Z5250 u100 100),(R u43 Z497 43),(R u43 Z497 43)⟩,⟨Z1328,(R Z5765 u120 120),Z1328,Z1328⟩,⟨Z2431,Z6887,Z2431,Z2431⟩,⟨Z4236,(R (R (R Z7754 u28 28) u40 40) u104 104),Z4236,Z4236⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5397,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1574,(R (R Z6012 u40 40) u104 104),Z1574,Z1574⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7049,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4683 u120 120)⟩⟩,⟨⟨⟨Z163,Z4853,Z163,Z163⟩,⟨Z958,(R Z5532 u93 93),Z958,Z958⟩,⟨Z1893,(R (R Z6382 u40 40) u104 104),Z1893,Z1893⟩,⟨Z3318,(R Z7356 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),Z5016,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R (R Z5659 u100 100) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2207 43),Z6731,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3663,Z7614,Z3663,Z3663⟩⟩,⟨⟨Z551,Z5287,Z551,Z551⟩,⟨Z1384,Z5817,Z1384,Z1384⟩,⟨(R (R Z2503 u80 80) u110 110),Z6926,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨(R Z4322 u100 100),(R (R Z7787 u40 40) u104 104),(R Z4322 u100 100),(R Z4322 u100 100)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5421 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z6084 u40 40) u104 104),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u63 Z2839 63),(R Z7097 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R (R Z5451 u100 100) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,Z6184,Z1706,Z1706⟩,⟨(R u121 Z2953 121),Z7176,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z270,Z4889,Z270,Z270⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5574 u93 93) u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6472,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3384,(R (R Z7446 u28 28) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z456,(R (R Z5052 u60 60) u117 117),Z456,Z456⟩,⟨(R Z1207 u20 20),(R (R Z5696 u60 60) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2291 u107 107),(R Z6808 u28 28),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z4011,(R (R (R Z7692 u28 28) u40 40) u104 104),Z4011,Z4011⟩⟩,⟨⟨Z599,Z5321,Z599,Z599⟩,⟨Z1432,(R Z5844 u120 120),Z1432,Z1432⟩,⟨(R u116 Z2599 116),(R Z6993 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4807,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z884,(R Z5485 u120 120),Z884,Z884⟩,⟨(R Z1761 u100 100),Z6252,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z3046 121),Z7244,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4946,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R Z5606 u60 60),Z1082,Z1082⟩,⟨Z2083,(R (R (R Z6552 u28 28) u40 40) u104 104),Z2083,Z2083⟩,⟨Z3471,(R (R (R Z7482 u40 40) u80 80) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z483,(R Z5227 u93 93),Z483,Z483⟩,⟨(R u121 Z1271 121),Z5738,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2342 u110 110),(R (R Z6851 u40 40) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z4108 u117 117),(R Z7737 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z653,(R (R Z5360 u100 100) u120 120),Z653,Z653⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5960,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2665,Z7021,Z2665,Z2665⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨Z87,Z4833,Z87,Z87⟩,⟨Z910,(R Z5513 u93 93),Z910,Z910⟩,⟨(R Z1817 u107 107),(R Z6328 u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z3204 126),Z7287,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z334,Z4983,Z334,Z334⟩,⟨(R Z1128 u94 94),(R Z5636 u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2166,Z6644,Z2166,Z2166⟩,⟨Z3546,(R (R Z7557 u40 40) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z514,(R (R Z5255 u100 100) u120 120),Z514,Z514⟩,⟨(R Z1339 u94 94),(R Z5771 u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2451 u127 127),(R (R Z6896 u40 40) u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R Z4248 u60 60),(R (R (R Z7760 u28 28) u40 40) u104 104),(R Z4248 u60 60),(R Z4248 u60 60)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5401 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6036,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7058 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4862,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z999 84),(R Z5544 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1902,Z6404,Z1902,Z1902⟩,⟨Z3322,Z7362,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z404 1),Z5030,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1167 71),(R Z5667 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z6744,Z2242,Z2242⟩,⟨Z3823,(R Z7633 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z559,Z5292,Z559,Z559⟩,⟨Z1389,(R Z5821 u60 60),Z1389,Z1389⟩,⟨(R u57 Z2509 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z4374 u93 93) u100 100),Z7793,(R (R Z4374 u93 93) u100 100),(R (R Z4374 u93 93) u100 100)⟩⟩,⟨⟨(R Z754 u80 80),(R Z5426 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6112 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7128 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4744⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4749 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z774,Z5433,Z774,Z774⟩,⟨(R u1 Z1677 1),(R Z6132 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7137,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4876,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5559 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1922 u117 117),Z6424,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3351,(R (R Z7389 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),Z5037,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R Z5681 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2249 43),(R (R Z6759 u40 40) u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3923,(R (R (R Z7647 u28 28) u40 40) u104 104),Z3923,Z3923⟩⟩,⟨⟨Z576,(R Z5303 u117 117),Z576,Z576⟩,⟨Z1421,(R Z5828 u117 117),Z1421,Z1421⟩,⟨(R u121 Z2542 121),Z6962,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4400 u93 93),(R (R Z7809 u40 40) u104 104),(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4792,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z5461 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z6204,Z1726,Z1726⟩,⟨(R u121 Z2958 121),(R Z7191 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z292,(R Z4896 u60 60),Z292,Z292⟩,⟨Z1032,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6500,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3413,(R (R Z7452 u28 28) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z469,Z5203,Z469,Z469⟩,⟨(R u84 Z1225 84),(R (R (R Z5703 u60 60) u100 100) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2306,(R (R Z6834 u40 40) u104 104),Z2306,Z2306⟩,⟨Z4030,Z7699,Z4030,Z4030⟩⟩,⟨⟨Z623,(R (R Z5338 u60 60) u93 93),Z623,Z623⟩,⟨(R u84 Z1437 84),(R Z5853 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2629,(R Z7000 u28 28),Z2629,Z2629⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4814 u93 93) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),(R Z5495 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1768,Z6272,Z1768,Z1768⟩,⟨(R u116 Z3105 116),(R Z7253 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4953,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,(R Z5614 u120 120),Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z6576,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3495,Z7518,Z3495,Z3495⟩⟩,⟨⟨Z488,Z5237,Z488,Z488⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R Z5745 u60 60),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u43 Z2402 43),Z6866,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨(R Z4199 u93 93),(R Z7745 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5377,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1560 63),Z5984,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z7031,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4842 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5518 u93 93) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),Z6352,(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z7301 u80 80),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4989 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5644 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u110 110),(R (R Z6674 u40 40) u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3610,(R (R (R Z7592 u28 28) u40 40) u104 104),Z3610,Z3610⟩⟩,⟨⟨(R Z543 u107 107),Z5269,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z5777 u60 60),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z6912 u40 40) u104 104),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4291,Z7769,Z4291,Z4291⟩⟩,⟨⟨(R u7 Z719 7),(R Z5409 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,Z6056,Z1606,Z1606⟩,⟨Z2829,(R (R Z7072 u28 28) u80 80),Z2829,Z2829⟩,(R (R Z4715 u60 60) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4772 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z781,Z5438,Z781,Z781⟩,⟨(R u65 Z1694 65),Z6148,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2945 57),(R (R Z7153 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4880 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5563 u93 93) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6436,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3357,(R (R (R Z7418 u40 40) u80 80) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),Z5042,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1196,(R Z5688 u100 100),Z1196,Z1196⟩,⟨Z2257,(R Z6782 u80 80),Z2257,Z2257⟩,⟨Z3983,Z7652,Z3983,Z3983⟩⟩,⟨⟨Z588,(R (R Z5308 u60 60) u117 117),Z588,Z588⟩,⟨(R u84 Z1425 84),(R (R Z5833 u60 60) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2560,Z6975,Z2560,Z2560⟩,⟨(R (R Z4411 u93 93) u120 120),(R (R Z7826 u40 40) u104 104),(R (R Z4411 u93 93) u120 120),(R (R Z4411 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4797 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z5468,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,(R (R Z6216 u40 40) u104 104),Z1746,Z1746⟩,⟨(R u121 Z2962 121),(R Z7198 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,Z4921,Z296,Z296⟩,⟨(R Z1072 u117 117),(R Z5592 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z6516 u40 40) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3427,(R Z7457 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z476,(R Z5210 u100 100),Z476,Z476⟩,⟨(R u57 Z1242 57),Z5712,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6842 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z4055,(R (R Z7718 u40 40) u104 104),Z4055,Z4055⟩⟩,⟨⟨Z632,(R Z5348 u117 117),Z632,Z632⟩,⟨Z1458,(R (R Z5858 u60 60) u117 117),Z1458,Z1458⟩,⟨(R u116 Z2642 116),(R (R Z7004 u40 40) u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4822 u93 93) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),(R Z5500 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u43 Z1779 43),(R Z6296 u80 80),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z3116,(R (R Z7267 u40 40) u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z327 71),(R Z4963 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,Z5627,Z1114,Z1114⟩,⟨Z2136,Z6600,Z2136,Z2136⟩,⟨Z3503,Z7531,Z3503,Z3503⟩⟩,⟨⟨Z492,(R Z5244 u120 120),Z492,Z492⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5762,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 (R u43 Z2418 43) 63),(R (R Z6877 u40 40) u104 104),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z4224,(R Z7750 u28 28),Z4224,Z4224⟩⟩,⟨⟨Z683,Z5392,Z683,Z683⟩,⟨Z1565,Z6004,Z1565,Z1565⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7043 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4846 u100 100) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1879,Z6368,Z1879,Z1879⟩,⟨(R u126 Z3306 126),(R (R Z7338 u40 40) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5010 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R (R Z5650 u60 60) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2198 43),Z6692,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3645,Z7601,Z3645,Z3645⟩⟩,⟨⟨Z547,(R Z5274 u120 120),Z547,Z547⟩,⟨Z1378,(R (R Z5783 u117 117) u120 120),Z1378,Z1378⟩,⟨Z2486,(R Z6922 u28 28),Z2486,Z2486⟩,⟨(R Z4315 u93 93),(R (R Z7777 u40 40) u104 104),(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5415 u60 60) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6076,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u63 Z2834 63),(R Z7078 u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4779,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z5448 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z6172,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2949 121),(R (R Z7164 u40 40) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z267,(R Z4885 u117 117),Z267,Z267⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5569 u93 93) u120 120),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1969,(R Z6456 u28 28),Z1969,Z1969⟩,⟨Z3376,(R Z7440 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z446,(R Z5048 u120 120),Z446,Z446⟩,⟨(R Z1203 u20 20),(R Z5693 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2287,(R Z6789 u80 80),Z2287,Z2287⟩,⟨(R Z3996 u93 93),Z7657,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨Z596,(R Z5315 u100 100),Z596,Z596⟩,⟨(R u84 Z1429 84),(R Z5840 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6981,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4443⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4803,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z5482,Z864,Z864⟩,⟨Z1758,Z6240,Z1758,Z1758⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7228 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4935 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,Z5598,Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z6544 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3446,(R (R (R Z7474 u40 40) u80 80) u104 104),Z3446,Z3446⟩⟩,⟨⟨Z480,(R Z5220 u60 60),Z480,Z480⟩,⟨(R u57 Z1254 57),Z5725,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2334,(R Z6847 u28 28),Z2334,Z2334⟩,⟨Z4083,(R Z7734 u28 28),Z4083,Z4083⟩⟩,⟨⟨(R Z650 u93 93),(R Z5356 u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5866 u60 60) u120 120),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2647 116),Z7016,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4543 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4828,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z906 84),(R (R Z5506 u60 60) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1814 u100 100),(R (R Z6312 u28 28) u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z3195 126),(R (R Z7283 u40 40) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4973 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u94 94),Z5632,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6632,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3521,(R (R Z7541 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z499,(R Z5251 u100 100),Z499,Z499⟩,⟨(R Z1336 u94 94),(R Z5766 u60 60),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6891 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨(R Z4239 u117 117),(R Z7756 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5398,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1584,Z6016,Z1584,Z1584⟩,⟨(R u126 Z2815 126),Z7054,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4685 u60 60)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4857 u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z969,(R Z5534 u93 93),Z969,Z969⟩,⟨Z1894,(R (R Z6384 u40 40) u104 104),Z1894,Z1894⟩,⟨Z3319,(R (R (R Z7357 u28 28) u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R Z5018 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R (R Z5660 u100 100) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),(R Z6733 u80 80),(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,⟨Z3670,(R (R Z7618 u40 40) u104 104),Z3670,Z3670⟩⟩,⟨⟨Z553,(R Z5288 u117 117),Z553,Z553⟩,⟨Z1386,Z5818,Z1386,Z1386⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z6929,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨(R Z4362 u60 60),(R (R Z7788 u40 40) u104 104),(R Z4362 u60 60),(R Z4362 u60 60)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5423 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1654 u94 94),Z6092,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u63 Z2842 63),(R (R Z7102 u40 40) u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4739 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4786,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z828 1),(R (R Z5452 u60 60) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1712,Z6188,Z1712,Z1712⟩,⟨(R u121 Z2954 121),(R Z7178 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z287,(R Z4890 u117 117),Z287,Z287⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5575 u60 60) u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1975 u110 110),(R (R Z6476 u40 40) u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3385,(R (R Z7447 u28 28) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z459,(R (R Z5054 u60 60) u120 120),Z459,Z459⟩,⟨(R u84 Z1209 84),(R (R Z5698 u100 100) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z6813 u40 40) u104 104),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z4019,(R Z7693 u28 28),Z4019,Z4019⟩⟩,⟨⟨Z609,(R Z5323 u117 117),Z609,Z609⟩,⟨Z1433,(R Z5845 u60 60),Z1433,Z1433⟩,⟨(R u116 Z2602 116),(R Z6995 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4808,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),(R Z5486 u60 60),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1762 u100 100),(R Z6256 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z3048 121),(R Z7248 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4947,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,Z5610,Z1088,Z1088⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6554 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3472,(R Z7483 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z484,(R Z5229 u93 93),Z484,Z484⟩,⟨(R u121 Z1276 121),(R Z5739 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u110 110),Z6852,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z4111 u120 120),(R Z7738 u28 28),(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩,⟨⟨Z654,(R (R Z5361 u60 60) u100 100),Z654,Z654⟩,⟨Z1553,Z5964,Z1553,Z1553⟩,⟨(R u116 Z2694 116),Z7024,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4584 u60 60)⟩⟩,⟨⟨⟨Z88,(R Z4834 u117 117),Z88,Z88⟩,⟨Z915,(R Z5514 u93 93),Z915,Z915⟩,⟨Z1820,(R (R (R Z6330 u40 40) u80 80) u104 104),Z1820,Z1820⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7293 u80 80),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4984,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5639 u117 117),Z1129,Z1129⟩,⟨Z2171,Z6652,Z2171,Z2171⟩,⟨Z3547,(R (R Z7558 u40 40) u104 104),Z3547,Z3547⟩⟩,⟨⟨Z522,(R (R Z5256 u60 60) u100 100),Z522,Z522⟩,⟨(R Z1340 u94 94),(R Z5772 u60 60),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6905,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z4263,(R (R (R Z7762 u28 28) u40 40) u104 104),Z4263,Z4263⟩⟩,⟨⟨(R u7 Z710 7),Z5403,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6040,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2825,Z7059,Z2825,Z2825⟩,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4863,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5545 u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1908,Z6408,Z1908,Z1908⟩,⟨Z3323,Z7367,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z405 1),Z5031,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1169 71),(R (R Z5668 u100 100) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2243 43),(R Z6749 u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3854,Z7639,Z3854,Z3854⟩⟩,⟨⟨Z561,Z5293,Z561,Z561⟩,⟨Z1390,Z5823,Z1390,Z1390⟩,⟨(R u57 Z2512 57),(R Z6937 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4390 u93 93),Z7795,(R Z4390 u93 93),(R Z4390 u93 93)⟩⟩,⟨⟨Z770,(R (R Z5427 u93 93) u117 117),Z770,Z770⟩,⟨Z1659,Z6116,Z1659,Z1659⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z7132 u28 28) u40 40) u104 104),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4768,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z777,Z5435,Z777,Z777⟩,⟨(R u1 Z1678 1),Z6136,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R Z7140 u40 40) u104 104),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4877,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5560 u93 93),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1923 u117 117),Z6428,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3352,Z7392,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),(R Z5038 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1177,(R (R Z5684 u100 100) u120 120),Z1177,Z1177⟩,⟨(R u43 Z2251 43),Z6760,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3966 u60 60),(R Z7648 u28 28),(R Z3966 u60 60),(R Z3966 u60 60)⟩⟩,⟨⟨Z581,(R Z5304 u120 120),Z581,Z581⟩,⟨(R u84 Z1422 84),(R Z5829 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2547 121),Z6968,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R Z4405 u93 93) u117 117),(R (R Z7818 u40 40) u104 104),(R (R Z4405 u93 93) u117 117),(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z5462 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z6208,Z1729,Z1729⟩,⟨(R u121 Z2959 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z293,(R (R Z4898 u117 117) u120 120),Z293,Z293⟩,⟨Z1044,(R (R (R Z5582 u60 60) u93 93) u117 117),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z6508,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3418,(R Z7453 u80 80),Z3418,Z3418⟩⟩,⟨⟨Z470,(R Z5206 u60 60),Z470,Z470⟩,⟨(R Z1232 u120 120),(R (R (R Z5705 u60 60) u100 100) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2310,Z6835,Z2310,Z2310⟩,⟨(R Z4036 u117 117),Z7701,(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩,⟨⟨Z625,(R Z5340 u100 100),Z625,Z625⟩,⟨(R u84 Z1438 84),(R Z5854 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2632,Z7001,Z2632,Z2632⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4816 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z897,(R Z5496 u120 120),Z897,Z897⟩,⟨(R u43 Z1770 43),(R (R Z6276 u40 40) u104 104),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u116 Z3106 116),(R Z7254 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4956,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,(R Z5615 u60 60),Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z6580,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3498,(R (R (R Z7526 u28 28) u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z489,Z5239,Z489,Z489⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5748 u60 60) u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2404 63),(R (R Z6869 u40 40) u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R Z4200 u93 93),(R Z7747 u28 28),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5379 u120 120),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1562 63),Z5988,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2731,Z7035,Z2731,Z2731⟩,(R Z4643 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4843 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u20 20),(R (R Z5519 u60 60) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1844 u40 40) u52 52) u164 164),Z6356,(R (R (R Z1844 u40 40) u52 52) u164 164),(R (R (R Z1844 u40 40) u52 52) u164 164)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7329,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4992 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R Z5645 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u110 110),(R (R Z6676 u40 40) u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3613,(R Z7593 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z544 u107 107),Z5270,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z5779 u117 117),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6916,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z4299 u117 117),(R (R Z7771 u40 40) u104 104),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5410 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,Z6060,Z1614,Z1614⟩,⟨(R u63 Z2830 63),(R Z7073 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4716 u60 60) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4774,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z783,(R Z5439 u117 117),Z783,Z783⟩,⟨(R u65 Z1695 65),(R (R Z6152 u40 40) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2946 57),Z7154,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4881 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5564 u60 60) u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6440,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3372,(R (R (R Z7429 u40 40) u80 80) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R Z5044 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,(R (R Z5689 u100 100) u117 117),Z1197,Z1197⟩,⟨Z2280,(R (R Z6783 u28 28) u80 80),Z2280,Z2280⟩,⟨Z3984,Z7654,Z3984,Z3984⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z5310 u60 60) u120 120),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1426,(R (R Z5835 u60 60) u120 120),Z1426,Z1426⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6976,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R (R Z4413 u60 60) u93 93),Z7829,(R (R Z4413 u60 60) u93 93),(R (R Z4413 u60 60) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4799 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z5470 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,Z6224,Z1755,Z1755⟩,⟨(R u121 Z2963 121),(R Z7205 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z297,(R Z4925 u100 100),Z297,Z297⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5594 u100 100) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),Z6524,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3428,(R (R (R Z7463 u40 40) u80 80) u104 104),Z3428,Z3428⟩⟩,⟨⟨Z477,Z5214,Z477,Z477⟩,⟨(R u57 Z1244 57),(R Z5713 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z6843 u28 28) u40 40) u104 104),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z4056,(R (R Z7723 u40 40) u104 104),Z4056,Z4056⟩⟩,⟨⟨(R Z646 u93 93),(R Z5349 u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1459,(R (R Z5860 u60 60) u120 120),Z1459,Z1459⟩,⟨(R u116 Z2644 116),Z7005,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R Z4502 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4823 u93 93) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),(R Z5501 u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u43 Z1782 43),(R Z6300 u80 80),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u116 Z3117 116),(R (R Z7273 u40 40) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4964 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1118,(R Z5628 u117 117),Z1118,Z1118⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6610 u40 40) u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3505,(R (R Z7534 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨Z493,(R Z5245 u60 60),Z493,Z493⟩,⟨Z1317,Z5763,Z1317,Z1317⟩,⟨(R u63 (R u43 Z2420 43) 63),Z6878,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,⟨Z4227,(R Z7751 u28 28),Z4227,Z4227⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5394 u120 120),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u63 Z1566 63),Z6008,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7047,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4666 u60 60)⟩⟩,⟨⟨⟨Z141,(R (R Z4847 u60 60) u100 100),Z141,Z141⟩,⟨(R u84 Z948 84),(R (R (R Z5529 u93 93) u100 100) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1885,Z6376,Z1885,Z1885⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7343 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z387,Z5013,Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5657 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2200 43),Z6708,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3649,(R (R Z7607 u40 40) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z548,(R Z5275 u60 60),Z548,Z548⟩,⟨Z1379,(R (R Z5784 u60 60) u117 117),Z1379,Z1379⟩,⟨(R (R Z2501 u104 104) u110 110),Z6923,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z4319,Z7778,Z4319,Z4319⟩⟩,⟨⟨(R u71 Z742 71),(R Z5418 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,Z6080,Z1637,Z1637⟩,⟨(R u63 Z2836 63),(R Z7085 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4781 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z5449 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R Z6176 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2950 121),(R (R Z7166 u40 40) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z268,(R Z4886 u120 120),Z268,Z268⟩,⟨(R u84 Z1013 84),(R (R Z5570 u60 60) u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6460,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3378,(R (R Z7444 u28 28) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z452,(R Z5049 u60 60),Z452,Z452⟩,⟨(R Z1205 u20 20),(R (R Z5694 u100 100) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6798,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R Z4002 u100 100),Z7659,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨(R Z597 u80 80),Z5317,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1430,(R Z5841 u60 60),Z1430,Z1430⟩,⟨(R u116 Z2589 116),(R (R Z6987 u40 40) u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4447⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4805,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,Z5483,Z873,Z873⟩,⟨(R Z1759 u100 100),Z6244,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7233 u40 40) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4940 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1077,Z5602,Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z6548 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3469,(R (R (R Z7479 u40 40) u80 80) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z481,(R Z5222 u93 93),Z481,Z481⟩,⟨(R u121 Z1265 121),(R Z5730 u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2336,Z6848,Z2336,Z2336⟩,⟨Z4092,(R Z7735 u28 28),Z4092,Z4092⟩⟩,⟨⟨(R Z651 u93 93),(R Z5358 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z5869 u60 60) u117 117) u120 120),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2649 116),(R (R Z7017 u40 40) u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4546 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z908,(R (R Z5509 u93 93) u100 100),Z908,Z908⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6316 u80 80),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 Z3197 126),(R (R Z7284 u40 40) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4977 u60 60) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1126 u94 94),Z5633,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z6634 u40 40) u104 104),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3524,(R (R Z7547 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u43 Z503 43),(R Z5252 u100 100),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1337 u94 94),Z5769,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2449 u107 107),Z6892,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R Z4240 u117 117),(R Z7758 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5399 u117 117),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1585,Z6020,Z1585,Z1585⟩,⟨(R u126 Z2816 126),Z7056,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4687 u60 60)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4860,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z997 84),(R Z5536 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,Z6392,Z1897,Z1897⟩,⟨Z3320,(R Z7358 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z401 1),(R Z5019 u60 60),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1163 71),(R (R Z5661 u60 60) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),(R Z6738 u28 28),(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,⟨Z3756,(R (R Z7623 u40 40) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z555,(R Z5289 u120 120),Z555,Z555⟩,⟨Z1387,(R Z5819 u117 117),Z1387,Z1387⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z6931,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨(R Z4364 u60 60),(R (R Z7790 u40 40) u104 104),(R Z4364 u60 60),(R Z4364 u60 60)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5424 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6104,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u63 Z2843 63),(R Z7118 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4787 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z830 1),Z5454,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1718,Z6192,Z1718,Z1718⟩,⟨(R u121 Z2955 121),Z7179,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z288,(R Z4891 u120 120),Z288,Z288⟩,⟨(R u84 Z1017 84),(R (R Z5577 u93 93) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6484,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3386,(R (R (R (R Z7448 u28 28) u40 40) u80 80) u104 104),Z3386,Z3386⟩⟩,⟨⟨Z461,(R Z5196 u100 100),Z461,Z461⟩,⟨(R u84 Z1213 84),(R (R Z5699 u100 100) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6814,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z4020,(R Z7694 u28 28),Z4020,Z4020⟩⟩,⟨⟨Z615,(R Z5324 u120 120),Z615,Z615⟩,⟨(R u84 Z1434 84),(R (R Z5847 u117 117) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2611,(R (R (R Z6996 u28 28) u40 40) u104 104),Z2611,Z2611⟩,(R Z4459 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4810 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),Z5488,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1764 u100 100),Z6260,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z3059 121),(R Z7250 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4949 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5611,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),(R Z6556 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3488,(R Z7502 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z485,(R (R Z5231 u93 93) u117 117),Z485,Z485⟩,⟨(R u121 Z1277 121),(R Z5740 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u110 110),(R (R Z6858 u40 40) u104 104),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z4116 u60 60),(R Z7740 u28 28),(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩,⟨⟨Z657,(R Z5371 u60 60),Z657,Z657⟩,⟨Z1554,Z5968,Z1554,Z1554⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7026,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4835 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z5515 u93 93),Z917,Z917⟩,⟨Z1822,(R (R (R Z6332 u40 40) u80 80) u104 104),Z1822,Z1822⟩,⟨(R u63 Z3231 63),(R (R Z7297 u28 28) u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4985,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5640 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,(R (R Z6656 u40 40) u104 104),Z2177,Z2177⟩,⟨Z3548,(R (R Z7583 u40 40) u104 104),Z3548,Z3548⟩⟩,⟨⟨Z525,Z5258,Z525,Z525⟩,⟨Z1341,Z5774,Z1341,Z1341⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6907 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z4271,(R Z7763 u28 28),Z4271,Z4271⟩⟩,⟨⟨(R u7 Z713 7),(R Z5405 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6044 u80 80),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2826,Z7061,Z2826,Z2826⟩,(R Z4704 u60 60)⟩⟩,⟨⟨⟨Z194,(R Z4864 u117 117),Z194,Z194⟩,⟨(R u84 Z1001 84),(R Z5546 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1919,(R Z6412 u28 28),Z1919,Z1919⟩,⟨Z3325,(R (R Z7378 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z415 65),(R Z5033 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R (R Z5669 u100 100) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2244 43),Z6753,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3866,(R Z7643 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z564,(R Z5296 u60 60),Z564,Z564⟩,⟨Z1391,(R Z5824 u117 117),Z1391,Z1391⟩,⟨(R u57 Z2515 57),(R Z6939 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R Z4391 u93 93),(R (R Z7798 u40 40) u104 104),(R Z4391 u93 93),(R Z4391 u93 93)⟩⟩,⟨⟨Z771,(R (R Z5428 u93 93) u120 120),Z771,Z771⟩,⟨(R u1 Z1663 1),Z6120,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7133 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4769,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z779,Z5436,Z779,Z779⟩,⟨(R u65 Z1689 65),Z6138,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7142,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4878,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5561 u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1924,(R (R Z6430 u40 40) u104 104),Z1924,Z1924⟩,⟨Z3353,Z7396,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z427 65),(R Z5039 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R (R Z5685 u60 60) u100 100),Z1182,Z1182⟩,⟨Z2253,Z6761,Z2253,Z2253⟩,⟨(R Z3967 u60 60),(R Z7649 u28 28),(R Z3967 u60 60),(R Z3967 u60 60)⟩⟩,⟨⟨Z582,(R Z5305 u60 60),Z582,Z582⟩,⟨Z1423,(R Z5830 u60 60),Z1423,Z1423⟩,⟨(R u121 Z2548 121),(R Z6972 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z4407 u93 93) u117 117),(R (R Z7823 u40 40) u104 104),(R (R Z4407 u93 93) u117 117),(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z5465,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z6212,Z1743,Z1743⟩,⟨(R u121 Z2960 121),(R Z7195 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,(R (R Z4899 u60 60) u117 117),Z294,Z294⟩,⟨Z1046,(R (R (R Z5584 u60 60) u93 93) u120 120),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z6512,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3422,(R Z7455 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z472,(R Z5208 u93 93),Z472,Z472⟩,⟨Z1235,Z5709,Z1235,Z1235⟩,⟨Z2313,(R Z6839 u28 28),Z2313,Z2313⟩,⟨(R Z4042 u60 60),(R (R Z7707 u40 40) u104 104),(R Z4042 u60 60),(R Z4042 u60 60)⟩⟩,⟨⟨Z626,Z5344,Z626,Z626⟩,⟨Z1439,(R Z5855 u60 60),Z1439,Z1439⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),Z7002,(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4820 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z899,(R Z5497 u60 60),Z899,Z899⟩,⟨Z1771,Z6284,Z1771,Z1771⟩,⟨(R u116 Z3114 116),(R Z7256 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4958,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,Z5625,Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R (R Z6584 u40 40) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3500,(R Z7527 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z490,Z5241,Z490,Z490⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5750 u60 60) u120 120),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 (R u43 Z2407 43) 63),(R (R Z6874 u40 40) u104 104),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z4203,(R Z7748 u28 28),Z4203,Z4203⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5380 u60 60),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1563 63),(R Z5992 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2735,Z7037,Z2735,Z2735⟩,(R Z4644 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4844 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z5525 u93 93) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1871,Z6360,Z1871,Z1871⟩,⟨(R u126 Z3302 126),(R Z7333 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4999 u100 100) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R (R Z5647 u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2194 43),(R (R Z6680 u40 40) u104 104),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3642,(R Z7594 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z545 u107 107),Z5271,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1372,(R Z5780 u120 120),Z1372,Z1372⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6918,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R Z4303 u120 120),Z7772,(R Z4303 u120 120),(R Z4303 u120 120)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5412 u117 117) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6064 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2831,(R Z7075 u80 80),Z2831,Z2831⟩,(R (R Z4723 u60 60) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4776,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z784,(R Z5441 u60 60),Z784,Z784⟩,⟨(R u65 Z1698 65),Z6160,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2947 57),Z7157,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,Z4883,Z247,Z247⟩,⟨(R u84 Z1010 84),(R Z5566 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1957,Z6448,Z1957,Z1957⟩,⟨Z3373,(R Z7431 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z436,(R Z5045 u60 60),Z436,Z436⟩,⟨Z1198,(R (R Z5690 u100 100) u120 120),Z1198,Z1198⟩,⟨Z2281,(R Z6786 u80 80),Z2281,Z2281⟩,⟨Z3992,(R (R Z7655 u40 40) u104 104),Z3992,Z3992⟩⟩,⟨⟨(R Z594 u80 80),(R Z5313 u93 93),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1427,Z5838,Z1427,Z1427⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6978,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R (R Z4416 u60 60) u93 93),(R (R Z7834 u40 40) u104 104),(R (R Z4416 u60 60) u93 93),(R (R Z4416 u60 60) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z5471 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z6232,Z1756,Z1756⟩,⟨(R u121 Z2964 121),(R (R Z7210 u40 40) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z298,Z4927,Z298,Z298⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5595 u100 100) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),Z6532,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3441,(R (R (R Z7469 u40 40) u80 80) u104 104),Z3441,Z3441⟩⟩,⟨⟨Z478,(R Z5218 u117 117),Z478,Z478⟩,⟨(R u57 Z1245 57),(R Z5714 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6844 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z4071,Z7729,Z4071,Z4071⟩⟩,⟨⟨Z647,(R Z5350 u60 60),Z647,Z647⟩,⟨Z1461,(R (R Z5863 u117 117) u120 120),Z1461,Z1461⟩,⟨(R u116 Z2645 116),Z7006,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4506 u60 60) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4824 u60 60) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),(R (R Z5503 u117 117) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,(R Z6304 u80 80),Z1788,Z1788⟩,⟨Z3120,Z7274,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z329 71),(R Z4966 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,(R Z5629 u120 120),Z1121,Z1121⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z6612 u40 40) u104 104),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3517,Z7535,Z3517,Z3517⟩⟩,⟨⟨Z496,(R Z5248 u100 100),Z496,Z496⟩,⟨Z1322,(R Z5764 u117 117),Z1322,Z1322⟩,⟨Z2429,Z6885,Z2429,Z2429⟩,⟨Z4231,(R Z7753 u28 28),Z4231,Z4231⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5395 u60 60),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1569 63),(R (R Z6010 u40 40) u104 104),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7048 u40 40) u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4849,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z952 84),(R (R (R Z5530 u60 60) u93 93) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1888,Z6380,Z1888,Z1888⟩,⟨Z3317,(R Z7353 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),Z5015,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z5658 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2202 43),(R (R Z6726 u40 40) u104 104),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3661,(R (R Z7613 u40 40) u104 104),Z3661,Z3661⟩⟩,⟨⟨Z550,Z5285,Z550,Z550⟩,⟨Z1381,(R (R Z5786 u60 60) u120 120),Z1381,Z1381⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),Z6925,(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z4320,Z7783,Z4320,Z4320⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5419 u93 93) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1641,(R (R Z6082 u40 40) u104 104),Z1641,Z1641⟩,⟨Z2837,(R (R Z7090 u40 40) u104 104),Z2837,Z2837⟩,(R Z4737 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4782 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R Z5450 u100 100) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z6180,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2951 121),Z7167,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z269,(R Z4887 u60 60),Z269,Z269⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5572 u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6468,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3382,(R (R Z7445 u28 28) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z453,(R (R Z5051 u117 117) u120 120),Z453,Z453⟩,⟨Z1206,(R (R Z5695 u100 100) u120 120),Z1206,Z1206⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R Z6801 u40 40) u104 104),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z4006,(R Z7691 u28 28),Z4006,Z4006⟩⟩,⟨⟨(R Z598 u80 80),Z5319,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u84 Z1431 84),(R Z5843 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u116 Z2598 116),Z6988,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4806,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,(R Z5484 u117 117),Z882,Z882⟩,⟨(R Z1760 u100 100),Z6248,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7243 u40 40) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4944,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,(R Z5605 u120 120),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R (R (R Z6550 u28 28) u40 40) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3470,(R (R (R Z7480 u40 40) u80 80) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z482,(R (R Z5223 u93 93) u100 100),Z482,Z482⟩,⟨(R u121 Z1270 121),(R Z5736 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2339,Z6849,Z2339,Z2339⟩,⟨(R Z4107 u117 117),(R (R (R Z7736 u28 28) u40 40) u104 104),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨Z652,(R (R Z5359 u100 100) u117 117),Z652,Z652⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5956,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2658,Z7019,Z2658,Z2658⟩,(R Z4548 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4832,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,(R Z5511 u93 93),Z909,Z909⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6324 u80 80),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z3201 126),(R (R Z7286 u40 40) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4981,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1127 u94 94),(R Z5634 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2164,(R (R Z6636 u40 40) u104 104),Z2164,Z2164⟩,⟨Z3545,Z7548,Z3545,Z3545⟩⟩,⟨⟨(R u43 Z509 43),(R Z5253 u100 100),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1338,(R Z5770 u117 117),Z1338,Z1338⟩,⟨(R (R Z2450 u107 107) u127 127),Z6894,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨(R Z4243 u120 120),(R (R (R Z7759 u28 28) u40 40) u104 104),(R Z4243 u120 120),(R Z4243 u120 120)⟩⟩,⟨⟨Z705,(R Z5400 u120 120),Z705,Z705⟩,⟨(R Z1600 u93 93),Z6028,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2818 126),Z7057,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4688 u60 60)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4861,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z998 84),(R (R Z5540 u60 60) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1899,Z6400,Z1899,Z1899⟩,⟨Z3321,(R Z7359 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z402 1),Z5029,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1165 71),(R Z5665 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R Z6743 u40 40) u104 104),(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R (R u43 Z2213 43) u59 59) u171 171)⟩,⟨Z3821,(R (R Z7624 u40 40) u104 104),Z3821,Z3821⟩⟩,⟨⟨Z557,(R Z5290 u60 60),Z557,Z557⟩,⟨Z1388,(R Z5820 u120 120),Z1388,Z1388⟩,⟨Z2507,(R Z6932 u80 80),Z2507,Z2507⟩,⟨(R Z4371 u93 93),Z7791,(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5425 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6108,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2848,(R (R Z7123 u40 40) u104 104),Z2848,Z2848⟩,Z4743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z5456,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z6196 u28 28),Z1723,Z1723⟩,⟨(R u121 Z2956 121),(R (R Z7183 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,(R Z4892 u60 60),Z290,Z290⟩,⟨Z1023,(R (R Z5578 u93 93) u120 120),Z1023,Z1023⟩,⟨Z1977,Z6492,Z1977,Z1977⟩,⟨Z3388,(R (R Z7449 u28 28) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z462,Z5198,Z462,Z462⟩,⟨(R u84 Z1219 84),(R (R Z5700 u60 60) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2294 u100 100),(R (R Z6824 u40 40) u104 104),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z4022,(R Z7696 u28 28),Z4022,Z4022⟩⟩,⟨⟨Z620,(R Z5327 u93 93),Z620,Z620⟩,⟨(R u84 Z1435 84),(R (R Z5848 u60 60) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2613,(R Z6997 u28 28),Z2613,Z2613⟩,(R Z4462 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4811 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z891 84),(R Z5492 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1765,Z6264,Z1765,Z1765⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7251 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4950 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5612,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6560 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3489,Z7508,Z3489,Z3489⟩⟩,⟨⟨Z486,(R (R Z5233 u60 60) u93 93),Z486,Z486⟩,⟨(R Z1282 u93 93),(R Z5741 u60 60),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2346 u110 110),(R (R Z6864 u40 40) u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z4191,(R (R (R Z7743 u28 28) u40 40) u104 104),Z4191,Z4191⟩⟩,⟨⟨Z663,Z5374,Z663,Z663⟩,⟨(R u63 Z1557 63),(R Z5972 u80 80),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z7027 u40 40) u104 104),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4624⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4838 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,(R Z5516 u93 93),Z928,Z928⟩,⟨Z1827,(R Z6340 u80 80),Z1827,Z1827⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z7298 u80 80),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z337 7),Z4986,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5641 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u110 110),Z6664,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3550,(R Z7590 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z540,Z5262,Z540,Z540⟩,⟨Z1353,(R Z5775 u117 117),Z1353,Z1353⟩,⟨Z2454,Z6908,Z2454,Z2454⟩,⟨Z4275,(R Z7765 u28 28),Z4275,Z4275⟩⟩,⟨⟨(R u7 Z714 7),(R Z5406 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1604 u127 127),Z6048,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2827 63),Z7062,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z4709 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4865 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5548 u93 93) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1920 u117 117),Z6416,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3326,Z7380,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z418 65),(R Z5034 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R (R Z5670 u60 60) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2246 43),(R Z6754 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3868,(R Z7645 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z574,(R Z5300 u120 120),Z574,Z574⟩,⟨Z1392,(R Z5825 u120 120),Z1392,Z1392⟩,⟨(R u57 Z2518 57),(R (R (R Z6941 u40 40) u80 80) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4392 u93 93),Z7799,(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩,⟨⟨Z772,(R (R Z5429 u60 60) u93 93),Z772,Z772⟩,⟨(R u1 Z1666 1),Z6124,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7134 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4747 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30164 ok30164)
