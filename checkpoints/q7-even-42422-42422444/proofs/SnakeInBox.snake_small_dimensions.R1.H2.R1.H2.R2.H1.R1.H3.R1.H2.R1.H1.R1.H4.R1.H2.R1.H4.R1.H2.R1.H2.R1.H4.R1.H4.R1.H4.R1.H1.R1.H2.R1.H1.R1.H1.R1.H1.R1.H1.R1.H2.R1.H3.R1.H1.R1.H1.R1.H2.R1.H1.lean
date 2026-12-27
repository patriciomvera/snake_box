import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s32740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94567328858156) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 7896017203845363302440) (lf 55528357437477) (lf 55528357437477)) (node (lf 118211393151171) (lf 12885721178) (lf 118211393151171) (lf 118211393151171)) (node (lf 9224480056518695862450) (lf 7453160220494521352200) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155211) (lf 11275124776) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 7822338316140471222316) (lf 102816082665643) (lf 102816082665643)) (node (lf 16175079569) (lf 7114375258) (lf 16175079569) (lf 16175079569)) (node (lf 3211535) (lf 1044925282898968588) (lf 3211535) (lf 3211535))) (node (node (lf 10403094675) (lf 116561923440716) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 918833287144243252) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769429) (lf 1130488178797658132) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424585) (lf 999881586957074454) (lf 3424585) (lf 3424585))) (node (node (lf 10478020867438799912972) (lf 810733700873879580) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 32439015923739) (lf 100062269751350) (lf 32439015923739) (lf 32439015923739)) (node (lf 55531981545509) (lf 137999849865254) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506553) (lf 1044942876830105638) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335435) (lf 102263641817146) (lf 1335435) (lf 1335435)) (node (lf 810742502000967812) (lf 954855486690852904) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979623499) (lf 112157300392012) (lf 58829979623499) (lf 58829979623499)) (node (lf 974903) (lf 7453277314084833198088) (lf 974903) (lf 974903))) (node (node (lf 7527046286980976582794) (lf 131952938975276) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 33538124849165) (lf 1008900880974168108) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134467) (lf 136347495776358) (lf 14430134467) (lf 14430134467)) (node (lf 3293467) (lf 7453160227091591118868) (lf 3293467) (lf 3293467))) (node (node (lf 99516339626117) (lf 136353669906516) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550840499) (lf 9150548929844295155764) (lf 12550840499) (lf 12550840499)) (node (lf 1558297154224275530) (lf 138004682407956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490135) (lf 8191102050933888303130) (lf 3490135) (lf 3490135))) (node (node (lf 4228128799) (lf 8855256896282189807644) (lf 4228128799) (lf 4228128799)) (node (lf 4094009373) (lf 918839889582719034) (lf 4094009373) (lf 4094009373)) (node (lf 58830516477995) (lf 138004279935018) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539327) (lf 1044953872214982698) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630814725) (lf 136348770959450) (lf 4630814725) (lf 4630814725)) (node (lf 2751782949) (lf 8264952087519248678956) (lf 2751782949) (lf 2751782949)) (node (lf 15906480331) (lf 8855446078252865290324) (lf 15906480331) (lf 15906480331)) (node (lf 2056379) (lf 1044953869933281288) (lf 2056379) (lf 2056379))) (node (node (lf 1695883) (lf 12886392886) (lf 1695883) (lf 1695883)) (node (lf 1062944631225090188) (lf 1080958476085968940) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9002984002601856041108) (lf 137997836599304) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195179) (lf 7453232284685629177876) (lf 3195179) (lf 3195179))) (node (node (lf 118209782145171) (lf 15033253984) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025196665124454420) (lf 9150666023434607001652) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6376087639) (lf 1130496975293464602) (lf 6376087639) (lf 6376087639)) (node (lf 3424613) (lf 1044926383752790048) (lf 3424613) (lf 3424613))) (node (node (lf 1297054836638056464) (lf 105563586084892) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13624713411) (lf 1008908577555562554) (lf 13624713411) (lf 13624713411)) (node (lf 3014769) (lf 134704670638142) (lf 3014769) (lf 3014769)) (node (lf 14228185172) (lf 130855440302142) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 1237127) (lf 10469802012) (lf 1237127) (lf 1237127)) (node (lf 128104984289445) (lf 837764094731173932) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695947) (lf 1008923970986836054) (lf 1695947) (lf 1695947)) (node (lf 3318163) (lf 8191020978444014092300) (lf 3318163) (lf 3318163))) (node (node (lf 10805715085) (lf 123157785346106) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 837768493582991412) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 1130493675819008012) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227961) (lf 8191048005539336503318) (lf 3227961) (lf 3227961))) (node (node (lf 87421711769747) (lf 8855193845887406506012) (lf 87421711769747) (lf 87421711769747)) (node (lf 135252212498582) (lf 918834386387435574) (lf 135252212498582) (lf 135252212498582)) (node (lf 193520556769312) (lf 1130514567882424352) (lf 193520556769312) (lf 193520556769312)) (node (lf 3441009) (lf 7453376408669798318116) (lf 3441009) (lf 3441009))) (node (node (lf 1008911880453062800) (lf 1008892085149630492) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6778560517) (lf 112163071803468) (lf 6778560517) (lf 6778560517)) (node (lf 13651122103079349665842) (lf 138004280197194) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 16107233392) (lf 130857454731352) (lf 16107233392) (lf 16107233392))))) (node (node (node (node (lf 548883) (lf 954862086109429812) (lf 548883) (lf 548883)) (node (lf 88255274414891845003001860) (lf 864791195287994408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117661570228358) (lf 123158188032096) (lf 117661570228358) (lf 117661570228358)) (node (lf 958549) (lf 7453205256490795139080) (lf 958549) (lf 958549))) (node (node (lf 1155085) (lf 98967589650476) (lf 1155085) (lf 1155085)) (node (lf 837765199746654346) (lf 7896161321232462676012) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1080987069697327248) (lf 136347495776346) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3178773) (lf 792710504392294412) (lf 3178773) (lf 3178773))) (node (node (lf 12013723795) (lf 13691027532) (lf 12013723795) (lf 12013723795)) (node (lf 7084346957107568115856) (lf 954862083089530932) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 136903762043093) (lf 1103473178103300116) (lf 136903762043093) (lf 136903762043093)) (node (lf 3391821) (lf 8191246163922941165590) (lf 3391821) (lf 3391821))) (node (node (lf 88521223348365) (lf 810733701947621404) (lf 88521223348365) (lf 88521223348365)) (node (lf 11584825526706189451290) (lf 1116992771199811638) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1603345245796859940) (lf 1130525563401519142) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3391869) (lf 1044953871946547238) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597603) (lf 1080966174479351866) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 1116985074618417192) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 8265105231896812109908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130775) (lf 909801896486092808) (lf 16712130775) (lf 16712130775))) (node (node (lf 385041) (lf 12886376500) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 1080958476085837868) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 138000521404464) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211553) (lf 693635710636474388) (lf 3211553) (lf 3211553))) (node (node (lf 810733704834072708) (lf 14362132566) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388643) (lf 98963160776756) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 1130494776001740822) (lf 15101305045) (lf 15101305045)) (node (lf 3473755) (lf 7453277323980437848090) (lf 3473755) (lf 3473755))) (node (node (lf 6375596059) (lf 7896044218846057807900) (lf 6375596059) (lf 6375596059)) (node (lf 4228341791) (lf 105565599334458) (lf 4228341791) (lf 4228341791)) (node (lf 1630361895557480490) (lf 1130512369932877872) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 11275427880) (lf 1044953872617635888) (lf 11275427880) (lf 11275427880)))) (node (node (node (lf 13221568645) (lf 131950724382826) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 8855247897879028072492) (lf 2751782921) (lf 2751782921)) (node (lf 130305886871693) (lf 1080980466318475348) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056413) (lf 5534689831825006821388) (lf 2056413) (lf 2056413))) (node (node (lf 1433759) (lf 12214550582) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 7896026217641687826484) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 1130514566271811592) (lf 52232775721031) (lf 52232775721031)) (node (lf 3375405) (lf 7969876226739257507860) (lf 3375405) (lf 3375405))) (node (node (lf 963870385950048390) (lf 868452) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1098977826827436180) (lf 918839889314283574) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025162959) (lf 1130512368456482842) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359079) (lf 130852621631520) (lf 3359079) (lf 3359079))) (node (node (lf 106113677910173) (lf 8265096193911231774748) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 1008908577824047162) (lf 14161600707) (lf 14161600707)) (node (lf 132507192074417) (lf 16846274622) (lf 132507192074417) (lf 132507192074417)) (node (lf 1106010) (lf 8191246189211708604484) (lf 1106010) (lf 1106010)))) (node (node (node (lf 2751602697) (lf 136349911810076) (lf 2751602697) (lf 2751602697)) (node (lf 1044931881915957412) (lf 837764095804915756) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893198023) (lf 117654590095446) (lf 13893198023) (lf 13893198023)) (node (lf 3383707) (lf 7453160222693544607756) (lf 3383707) (lf 3383707))) (node (node (lf 11879456905) (lf 131953878499386) (lf 11879456905) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 918839889180065844) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571222) (lf 1130500272888872972) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3473723) (lf 738672806421889046) (lf 3473723) (lf 3473723))) (node (node (lf 711654513434574986) (lf 864785696924467228) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8120623145) (lf 8265096208204882935862) (lf 8120623145) (lf 8120623145)) (node (lf 15101321377) (lf 138004682506272) (lf 15101321377) (lf 15101321377)) (node (lf 3359091) (lf 130857454305316) (lf 3359091) (lf 3359091))) (node (node (lf 2886000675) (lf 85769021325340) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366530) (lf 116561118265428) (lf 116561924366530) (lf 116561924366530)) (node (lf 2007251) (lf 138004280361054) (lf 2007251) (lf 2007251)) (lf 963856091493089308)))) (node (node (node (node (lf 1138821) (lf 918834388870463542) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 864793394311282728) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973270537) (lf 136352327729252) (lf 5973270537) (lf 5973270537)) (node (lf 2007221) (lf 7453223270889304653832) (lf 2007221) (lf 2007221))) (node (node (lf 81000834017446539126980612) (lf 112161729380396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 954857685848326188) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 1080987063388242016) (lf 5839167571) (lf 5839167571)) (node (lf 3162391) (lf 1044942875085275148) (lf 3162391) (lf 3162391))) (node (node (lf 1220629) (lf 136353133035596) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497287824) (lf 954862084163272756) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 123159866687700) (lf 134700107022356) (lf 123159866687700) (lf 123159866687700)) (node (lf 3391829) (lf 6272613645666841002010) (lf 3391829) (lf 3391829))) (node (node (lf 720662262378037388) (lf 864791194482688028) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 137451504222362) (lf 8855446061760190873654) (lf 137451504222362) (lf 137451504222362)) (node (lf 13208400238163494748198) (lf 138000118300714) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506557) (lf 972870983906476074) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1409359877) (lf 116557561413716) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 92366091108392) (lf 100617059377319) (lf 100617059377319)) (node (lf 112163810721930) (lf 8855401042256591503444) (lf 112163810721930) (lf 112163810721930)) (node (lf 2039929) (lf 1044942874816839688) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 12080332852) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125925) (lf 1008900881645305900) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544308434414017740820) (lf 1130484879457419272) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227941) (lf 6272613642368306118676) (lf 3227941) (lf 3227941))) (node (node (lf 7822230220957683957892) (lf 15033172058) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 1008905279691817012) (lf 1482805) (lf 1482805)) (node (lf 14832803997) (lf 1130512368188047382) (lf 14832803997) (lf 14832803997)) (node (lf 3375457) (lf 7453376403172240179226) (lf 3375457) (lf 3375457))) (node (node (lf 10805829787) (lf 837755299711893532) (lf 10805829787) (lf 10805829787)) (node (lf 1581216) (lf 1116998273187381306) (lf 1581216) (lf 1581216)) (node (lf 131957301805228) (lf 1130525564072607792) (lf 131957301805228) (lf 131957301805228)) (node (lf 12080734260) (lf 127556502716478) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (node (lf 3288670217) (lf 7896026213243641315372) (lf 3288670217) (lf 3288670217)) (node (lf 14832738445) (lf 1080980466318524500) (lf 14832738445) (lf 14832738445)) (node (lf 25636552798) (lf 6124985642184786214924) (lf 25636552798) (lf 25636552798))) (node (node (lf 1187857) (lf 12214681654) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 819754095073476660) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 138004279656456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211569) (lf 8191327227616722354196) (lf 3211569) (lf 3211569))) (node (node (lf 32437673631771) (lf 16107044966) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309015) (lf 1008911881861857334) (lf 4228309015) (lf 4228309015)) (node (lf 123160269275294) (lf 138004279803930) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359083) (lf 747687702258040868) (lf 3359083) (lf 3359083))) (node (node (lf 123705863938193) (lf 963856089278496796) (lf 123705863938193) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 1080966172667314234) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177905) (lf 138004280148036) (lf 16175177905) (lf 16175177905)) (node (lf 819207) (lf 1044953873959813188) (lf 819207) (lf 819207)))) (node (node (node (lf 756683911430455428) (lf 102265856147496) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 954868685662224428) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 123152148201562) (lf 16040714439) (lf 16040714439)) (node (lf 3260681) (lf 7305604284502109274124) (lf 3260681) (lf 3260681))) (node (node (lf 1450129) (lf 14362869846) (lf 1450129) (lf 1450129)) (node (lf 106114751783085) (lf 1008911881727639604) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 1130514566540247052) (lf 1777753) (lf 1777753)) (node (lf 3211583) (lf 7969741119849947774998) (lf 3211583) (lf 3211583))) (node (node (lf 1286173) (lf 774704904525938716) (lf 1286173) (lf 1286173)) (node (lf 171531867439144) (lf 8855392018564662329398) (lf 171531867439144) (lf 171531867439144)) (node (lf 15101272225) (lf 1130500274499485732) (lf 15101272225) (lf 15101272225)) (node (lf 3506547) (lf 1044931881713664038) (lf 3506547) (lf 3506547))) (node (node (lf 15235063971) (lf 1116978477548781596) (lf 15235063971) (lf 15235063971)) (node (lf 116561924366468) (lf 1117009268706312276) (lf 116561924366468) (lf 116561924366468)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635)) (lf 1116978478823964700)))) (node (node (node (node (lf 1204359) (lf 100064887095350) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1008911880922333224) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 180325813092360) (lf 963882476483821644) (lf 180325813092360) (lf 180325813092360)) (node (lf 8121147479) (lf 7453232278088559411208) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552966797) (lf 123156845821996) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 963864884297777196) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586627) (lf 1080987063388291168) (lf 6107586627) (lf 6107586627)) (node (lf 3162395) (lf 130857454108684) (lf 3162395) (lf 3162395))) (node (node (lf 10182981059645083369476) (lf 14227898452) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959857203) (lf 8265105214304626065460) (lf 3959857203) (lf 3959857203)) (node (lf 136354476007636) (lf 1103492969312894996) (lf 136354476007636) (lf 136354476007636)) (node (lf 3539285) (lf 7453223280784909303834) (lf 3539285) (lf 3539285))) (node (node (lf 990879889489035404) (lf 8264961085922410414108) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4094124077) (lf 1116992771199893558) (lf 4094124077) (lf 4094124077)) (node (lf 16108036264) (lf 1103492970789290026) (lf 16108036264) (lf 16108036264)) (node (lf 3408255) (lf 7453376411968333201450) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483134469) (lf 9328967770) (lf 2483134469) (lf 2483134469)) (node (lf 819750800968704134) (lf 864790096044785708) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1495237412451287052) (lf 1080980466318393428) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905708437736) (lf 1071965572092706824) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1433745) (lf 12080463924) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 94565114347564) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 1130493675550572552) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227943) (lf 7231862348601457147924) (lf 3227943) (lf 3227943))) (node (node (lf 10256777031044682629126) (lf 16107044954) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094074917) (lf 1080962874132430900) (lf 4094074917) (lf 4094074917)) (node (lf 53332690034767) (lf 1130491477735243802) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490145) (lf 1044953871141240858) (lf 3490145) (lf 3490145))) (node (node (lf 14966579355) (lf 954868684588482588) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 954865382698156090) (lf 5033730115) (lf 5033730115)) (node (lf 131957436039342) (lf 111058526748734) (lf 131957436039342) (lf 131957436039342)) (node (lf 1572999) (lf 127556636950590) (lf 1572999) (lf 1572999)))) (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (node (lf 97318121824393) (lf 819749697295401004) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 117654590013526) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 7231790286609372577804) (lf 3162371) (lf 3162371))) (node (node (lf 2214731785) (lf 112162668904506) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 7822257255745224917044) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748119) (lf 1130484879725854732) (lf 119311441748119) (lf 119311441748119)) (node (lf 3424565) (lf 6051225692985136201750) (lf 3424565) (lf 3424565))) (node (node (lf 85231410240267290920763402) (lf 136355548954736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 100617260679318) (lf 1080969475899916342) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332690018337) (lf 1130496975696117792) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506539) (lf 7453250307880231714852) (lf 3506539) (lf 3506539))) (node (node (lf 1008894837821505680) (lf 85768752807964) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042021443) (lf 954875284074168396) (lf 55531042021443) (lf 55531042021443)) (node (lf 974931) (lf 138004280164422) (lf 974931) (lf 974931)) (node (lf 1106022) (lf 1044953874094030918) (lf 1106022) (lf 1106022)))) (node (node (node (lf 106507) (lf 117659019165736) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 105564659826732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16175079631) (lf 6845923418) (lf 16175079631) (lf 16175079631)) (node (lf 3244301) (lf 7305631306099873546252) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 1572966) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766697) (lf 1116998272784728116) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510288983) (lf 138004682342412) (lf 6510288983) (lf 6510288983)) (node (lf 3547567) (lf 7453250300183650320406) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025429) (lf 9150359765465805717532) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064487963) (lf 963870382661222454) (lf 33539064487963) (lf 33539064487963)) (node (lf 7181475939) (lf 138004279885860) (lf 7181475939) (lf 7181475939)) (node (lf 3408249) (lf 127554489401382) (lf 3408249) (lf 3408249))) (node (node (lf 12013887651) (lf 774711501998358568) (lf 12013887651) (lf 12013887651)) (node (lf 6912925767) (lf 117660629909590) (lf 6912925767) (lf 6912925767)) (node (lf 2056371) (lf 7453151213295266594824) (lf 2056371) (lf 2056371)) (lf 92368037265448))))) (node (node (node (node (node (lf 286725) (lf 94567328989228) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 810740297943646248) (lf 55528894308389) (lf 55528894308389)) (node (lf 963883583311200390) (lf 12885770330) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007157) (lf 8191029983444245594120) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 11275157544) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 918828888023990316) (lf 102815948431523) (lf 102815948431523)) (node (lf 131956429406412) (lf 131948912361562) (lf 131956429406412) (lf 131956429406412)) (node (lf 3244303) (lf 7453232280287582666764) (lf 3244303) (lf 3244303))) (node (node (lf 12013707411) (lf 117661435084876) (lf 12013707411) (lf 12013707411)) (node (lf 106114751733905) (lf 8855355988668131672116) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120901717) (lf 1130491477332590612) (lf 8120901717) (lf 8120901717)) (node (lf 3457353) (lf 127553415659542) (lf 3457353) (lf 3457353))) (node (node (lf 88521223397525) (lf 8264952078723155656732) (lf 88521223397525) (lf 88521223397525)) (node (lf 11584834534455804051498) (lf 100062403969078) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1603345245797105732) (lf 1130512369261789222) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3187075) (lf 8191246172719034187814) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 102263910252602) (lf 1597579) (lf 1597579)) (node (lf 810742502202318980) (lf 963862685274521640) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 58829979639883) (lf 1117004865827799116) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798679) (lf 1044931879700398088) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980775231620) (lf 136350985551916) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11068316686594672508964) (lf 94564711612460) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14430134419) (lf 1117024657037197418) (lf 14430134419) (lf 14430134419)) (node (lf 3490077) (lf 1071939184618553364) (lf 3490077) (lf 3490077))) (node (node (lf 117108525670533) (lf 14362034262) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170915) (lf 1008905279020679220) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275482) (lf 1130488178931875862) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359067) (lf 1044926383350136858) (lf 3359067) (lf 3359067))) (node (node (lf 6375612447) (lf 864793393505976348) (lf 6375612447) (lf 6375612447)) (node (lf 34638576148511) (lf 954868686601748538) (lf 34638576148511) (lf 34638576148511)) (node (lf 199018786078794) (lf 138004682588202) (lf 199018786078794) (lf 199018786078794)) (node (lf 10470088732) (lf 130857454354474) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 9463472261) (lf 123154631311456) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 810742497637990444) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980237) (lf 9150593983432754987092) (lf 13758980237) (lf 13758980237)) (node (lf 958525) (lf 1071975467697504264) (lf 958525) (lf 958525))) (node (node (lf 1302663) (lf 112162400469046) (lf 1302663) (lf 1302663)) (node (lf 1062946280693858444) (lf 1116987273641803820) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002017000365523092) (lf 1130511267736879112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244331) (lf 1044926382947483668) (lf 3244331) (lf 3244331))) (node (node (lf 118209782210711) (lf 131956428636256) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517816152213) (lf 864793395250806838) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087631) (lf 1130500273828397082) (lf 6376087631) (lf 6376087631)) (node (lf 3457381) (lf 7453250305681208459296) (lf 3457381) (lf 3457381))) (node (node (lf 10625756950164884652048) (lf 105563586117660) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161584323) (lf 102261427224634) (lf 14161584323) (lf 14161584323)) (node (lf 24696987696) (lf 138003205521470) (lf 24696987696) (lf 24696987696)) (node (lf 14228217940) (lf 127557845057598) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 1368199) (lf 10469818396) (lf 1368199) (lf 1368199)) (node (lf 128104447385737) (lf 8264979109117012951084) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695943) (lf 1008923971121053782) (lf 1695943) (lf 1695943)) (node (lf 3416479) (lf 1044916486805815308) (lf 3416479) (lf 3416479))) (node (node (lf 11879456909) (lf 12483067962) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 837768493851426868) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 1130494775330652172) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277113) (lf 7453205264187376533526) (lf 3277113) (lf 3277113))) (node (node (lf 102815008792731) (lf 6641602571436743295004) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107986125593821334) (lf 918834386655871030) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101321437) (lf 1103500666699710496) (lf 15101321437) (lf 15101321437)) (node (lf 3457393) (lf 8191246171619522560036) (lf 3457393) (lf 3457393))) (node (node (lf 1335331) (lf 1008892085552283676) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 1117004870659801164) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023669) (lf 138004682850378) (lf 2023669) (lf 2023669)) (lf 16644104312)))) (node (node (node (node (lf 548899) (lf 837769595577647158) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 7527091329569755938856) (lf 95119098552483) (lf 95119098552483)) (node (lf 963883583311200390) (lf 123158188081248) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 958517) (lf 6125057697579801018376) (lf 958517) (lf 958517))) (node (node (lf 42334217805837) (lf 100067101294636) (lf 42334217805837) (lf 42334217805837)) (node (lf 837764100167843978) (lf 954857685043019820) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131956429406352) (lf 1117024657037197402) (lf 131956429406352) (lf 131956429406352)) (node (lf 3195157) (lf 909804095509348364) (lf 3195157) (lf 3195157))) (node (node (lf 14161207443) (lf 13691043916) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320616) (lf 8265096207105371308084) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 136904298930391) (lf 1130494775867523092) (lf 136904298930391) (lf 136904298930391)) (node (lf 3457357) (lf 1044943975268007958) (lf 3457357) (lf 3457357))) (node (node (lf 121506840682645) (lf 8855247889082935050268) (lf 121506840682645) (lf 121506840682645)) (node (lf 102816351084699) (lf 1008906378800791606) (lf 102816351084699) (lf 102816351084699)) (node (lf 56631493189671) (lf 138004682555430) (lf 56631493189671) (lf 56631493189671)) (node (lf 3416479) (lf 7453277332776530870314) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 12886040666) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1008898682353614888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113813212455107) (lf 963886875201421396) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712130743) (lf 972852292208803848) (lf 16712130743) (lf 16712130743))) (node (node (lf 385035) (lf 112162266251316) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 1116987273641672748) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623812) (lf 16846274677) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3244321) (lf 7305604288900155785236) (lf 3244321) (lf 3244321))) (node (node (lf 954848892909928580) (lf 14362165334) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388627) (lf 1080962874132348980) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 1130496975025029142) (lf 15101305037) (lf 15101305037)) (node (lf 3490139) (lf 909811792090742810) (lf 3490139) (lf 3490139))) (node (node (lf 4228112407) (lf 837755298638151708) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 105565599350842) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16175177933) (lf 1130514568956166192) (lf 16175177933) (lf 16175177933)) (node (lf 11543830572) (lf 891820483057057854) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 10000375941) (lf 136348770959466) (lf 10000375941) (lf 10000375941)) (node (lf 3288670245) (lf 9150395803058917769260) (lf 3288670245) (lf 3288670245)) (node (lf 14832738501) (lf 1117009263874310228) (lf 14832738501) (lf 14832738501)) (node (lf 1941725) (lf 5682263784414951669772) (lf 1941725) (lf 1941725))) (node (node (lf 1695903) (lf 123157516910646) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 819754094268170292) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 1130522262853320712) (lf 52232775720983) (lf 52232775720983)) (node (lf 3457325) (lf 8191237155624174780436) (lf 3457325) (lf 3457325))) (node (node (lf 963870386419851398) (lf 16107044964) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 134152566636692) (lf 954868686333313078) (lf 134152566636692) (lf 134152566636692)) (node (lf 123160269340878) (lf 1103492969715548186) (lf 123160269340878) (lf 123160269340878)) (node (lf 3408231) (lf 7453376406470775062560) (lf 3408231) (lf 3408231))) (node (node (lf 123705863954589) (lf 954848889621086236) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 1008908578226700346) (lf 15235342531) (lf 15235342531)) (node (lf 16175194289) (lf 1130512371275055172) (lf 16175194289) (lf 16175194289)) (node (lf 1138778) (lf 1044943978355015748) (lf 1138778) (lf 1138778)))) (node (node (node (lf 9740061023700435124228) (lf 94569274638376) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044928033423917192) (lf 8855274919476792344620) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14966972619) (lf 1117010363385954390) (lf 14966972619) (lf 14966972619)) (node (lf 3178761) (lf 6125012663782550487052) (lf 3178761) (lf 3178761))) (node (node (lf 1187977) (lf 136351925076026) (lf 1187977) (lf 1187977)) (node (lf 11216124826914795126800) (lf 954868686199095348) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076770979996205891734) (lf 76973666189324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3506491) (lf 7453223278585886048278) (lf 3506491) (lf 3506491))) (node (node (lf 837756402579759242) (lf 7822194192156302082076) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8120606761) (lf 954863183272247350) (lf 8120606761) (lf 8120606761)) (node (lf 15101305049) (lf 1130494776941264932) (lf 15101305049) (lf 15101305049)) (node (lf 3391859) (lf 7453250308979743342630) (lf 3391859) (lf 3391859))) (node (node (lf 11208532131) (lf 1080949679992897564) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 116561118281812) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007219) (lf 134706148130910) (lf 2007219) (lf 2007219)) (lf 85771235835932)))) (node (node (node (node (lf 1204357) (lf 963870384875814966) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 837761895707918376) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973254153) (lf 136352327729258) (lf 5973254153) (lf 5973254153)) (node (lf 2023543) (lf 8191093033839028895752) (lf 2023543) (lf 2023543))) (node (node (lf 112710479126669) (lf 116559775957036) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538393350187) (lf 954857686116761644) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107603027) (lf 1117015860944076896) (lf 6107603027) (lf 6107603027)) (node (lf 3227927) (lf 7453376395475658784780) (lf 3227927) (lf 3227927))) (node (node (lf 46732801187861) (lf 117661971955796) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827363070096) (lf 8855392017465150701620) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1117015867454570708) (lf 137998641905684) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3424597) (lf 720660606935629850) (lf 3424597) (lf 3424597))) (node (node (lf 990879889489084564) (lf 7527091322972686172188) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1126002723126591642) (lf 100062404050998) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1612353544697462822) (lf 1130511270018580522) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3539325) (lf 999892582073352234) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483101701) (lf 117657073041494) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 1116985074618548264) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 113263322349706) (lf 9150548947436481200212) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147481) (lf 1071964472581062664) (lf 8121147481) (lf 8121147481))) (node (node (lf 1187979) (lf 123157382692916) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 8855446056262632734764) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486509076) (lf 1130485978969063432) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3309861) (lf 720657308400746516) (lf 3309861) (lf 3309861))) (node (node (lf 954862087519248516) (lf 819290) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094074931) (lf 9150593965840568942644) (lf 4094074931) (lf 4094074931)) (node (lf 14832738461) (lf 1130514567211335702) (lf 14832738461) (lf 14832738461)) (node (lf 3408225) (lf 7969903251635556663322) (lf 3408225) (lf 3408225))) (node (node (lf 10805829783) (lf 8855274910680699322396) (lf 10805829783) (lf 10805829783)) (node (lf 12953452704) (lf 918836585679126586) (lf 12953452704) (lf 12953452704)) (node (lf 16108085454) (lf 138004682637360) (lf 16108085454) (lf 16108085454)) (node (lf 12214919222) (lf 130855037599806) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 13221666949) (lf 100066027552796) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824421) (lf 819749696221659180) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906480269) (lf 1117009263874359380) (lf 15906480269) (lf 15906480269)) (node (lf 25636552766) (lf 6272559594774731063308) (lf 25636552766) (lf 25636552766))) (node (node (lf 1140957193) (lf 131953610063926) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 819754095341912116) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151126) (lf 138004682309640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244337) (lf 1044953870738587668) (lf 3244337) (lf 3244337))) (node (node (lf 50029725442067) (lf 16643981414) (lf 50029725442067) (lf 50029725442067)) (node (lf 3691307031) (lf 105565330898998) (lf 3691307031) (lf 3691307031)) (node (lf 1008928926440472734) (lf 138004682457114) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391851) (lf 7453232293481722200100) (lf 3391851) (lf 3391851))) (node (node (lf 123708011454621) (lf 9150548916650155622428) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613893) (lf 1116994970223149114) (lf 1613893) (lf 1613893)) (node (lf 16175145137) (lf 138004682801220) (lf 16175145137) (lf 16175145137)) (node (lf 1106020) (lf 1071975471724036164) (lf 1106020) (lf 1106020)))) (node (node (node (lf 92368171745412) (lf 12886278184) (lf 92368171745412) (lf 92368171745412)) (node (lf 32438747504683) (lf 963875884916981804) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040845519) (lf 123152416637018) (lf 16040845519) (lf 16040845519)) (node (lf 3293449) (lf 7453178237092054122508) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 1572954) (lf 1204243) (lf 1204243)) (node (lf 106114751783081) (lf 105565196681268) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332287348821) (lf 1103500665357533196) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244351) (lf 8191102048734865047574) (lf 3244351) (lf 3244351))) (node (node (lf 18143888236565) (lf 774704904660156444) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 9150539923744552026166) (lf 1531963) (lf 1531963)) (node (lf 1013431976714764448) (lf 137999715647524) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3539315) (lf 909818389160509478) (lf 3539315) (lf 3539315))) (node (node (lf 11476983971) (lf 7822194198753371848744) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 117660629811286) (lf 1630279) (lf 1630279)) (node (lf 2023603) (lf 7453115184498247565320) (lf 2023603) (lf 2023603)) (lf 819747500218302504)))) (node (node (node (node (lf 1335431) (lf 1080963975456096310) (lf 1335431) (lf 1335431)) (node (lf 810742502202319010) (lf 1116998271979421736) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1663051) (lf 1008918473160212556) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 8191102041038283653128) (lf 8121147447) (lf 8121147447))) (node (node (lf 6346382602072256233604) (lf 11543543852) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538124898317) (lf 963864884968865836) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430150867) (lf 1117015860944126048) (lf 14430150867) (lf 14430150867)) (node (lf 3195163) (lf 5682272796012252938260) (lf 3195163) (lf 3195163))) (node (node (lf 99516339626131) (lf 14227914836) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 963869283015376948) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905995) (lf 1130514567077117972) (lf 52232909905995) (lf 52232909905995)) (node (lf 3359063) (lf 6272640667264605274138) (lf 3359063) (lf 3359063))) (node (node (lf 1302559) (lf 819740900799725596) (lf 1302559) (lf 1302559)) (node (lf 4094124061) (lf 100062672502838) (lf 4094124061) (lf 4094124061)) (node (lf 16644907176) (lf 1130514568553513002) (lf 16644907176) (lf 16644907176)) (node (lf 3441023) (lf 7969903260431649685546) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630618117) (lf 9060565082) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 7822230229749414133804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 182524098150412) (lf 1117009263874228308) (lf 182524098150412) (lf 182524098150412)) (node (lf 136905708437720) (lf 8191264170624869285896) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1695889) (lf 131953475846196) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 1080958476085919788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510330671253) (lf 1130494775062216712) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260711) (lf 7453223277486374420500) (lf 3260711) (lf 3260711))) (node (node (lf 10256777044238822162438) (lf 16643981402) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074901) (lf 1116991671688265780) (lf 4094074901) (lf 4094074901)) (node (lf 6510338139) (lf 1130493676758532122) (lf 6510338139) (lf 6510338139)) (node (lf 3514795) (lf 130857454223386) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 105563585986588) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 8855392020763685584954) (lf 5033746499) (lf 5033746499)) (node (lf 131957436039342) (lf 134703730999358) (lf 131957436039342) (lf 131957436039342)) (node (lf 1572875) (lf 972888576092618814) (lf 1572875) (lf 1572875)))) (node (node (node (lf 319495) (lf 117658213859356) (lf 319495) (lf 319495)) (node (lf 128104984289447) (lf 9150404810258172526636) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302214727) (lf 117654858448982) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 116560715481146) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 837768492777685044) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881991) (lf 1130485979237498892) (lf 122610110881991) (lf 122610110881991)) (node (lf 3473717) (lf 6125012669280108625942) (lf 3473717) (lf 3473717))) (node (node (lf 85232590831888008332066826) (lf 6641584557038233780252) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135252212596902) (lf 1116998272918945846) (lf 135252212596902) (lf 135252212596902)) (node (lf 193520556818520) (lf 1130500274231050272) (lf 193520556818520) (lf 193520556818520)) (node (lf 3285391) (lf 792723698531827748) (lf 3285391) (lf 3285391))) (node (node (lf 1008911880453079196) (lf 85769021243420) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5704884293) (lf 963882483328925772) (lf 5704884293) (lf 5704884293)) (node (lf 811091) (lf 138004682817606) (lf 811091) (lf 811091)) (node (lf 1138790) (lf 1071975471858253894) (lf 1138790) (lf 1138790)))) (node (node (node (lf 221195) (lf 11275026472) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 105564659859500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079629) (lf 7114358874) (lf 16175079629) (lf 16175079629)) (node (lf 3260685) (lf 7453205258689818394636) (lf 3260685) (lf 3260685))) (node (node (lf 3422773267) (lf 1572970) (lf 3422773267) (lf 3422773267)) (node (lf 132503030833321) (lf 918833286070501428) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526963769431) (lf 1103464382010146836) (lf 66526963769431) (lf 66526963769431)) (node (lf 3457347) (lf 7453277321781414592534) (lf 3457347) (lf 3457347))) (node (node (lf 18143888187405) (lf 6715425576528734748700) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064422427) (lf 8855401025763917086774) (lf 33539064422427) (lf 33539064422427)) (node (lf 7181492323) (lf 138004682539044) (lf 7181492323) (lf 7181492323)) (node (lf 3424633) (lf 130853024284710) (lf 3424633) (lf 3424633))) (node (node (lf 15235113123) (lf 6715425583125804515368) (lf 15235113123) (lf 15235113123)) (node (lf 47834057990211) (lf 117660629942358) (lf 47834057990211) (lf 47834057990211)) (node (lf 1859795) (lf 8191020976244990836744) (lf 1859795) (lf 1859795)) (lf 1080956278874701864))))) (node (node (node (node (node (lf 286731) (lf 1080958477897957420) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 810740298748952616) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263053914246) (lf 131954281152602) (lf 113263053914246) (lf 113263053914246)) (node (lf 991349) (lf 1044917586049024008) (lf 991349) (lf 991349))) (node (node (lf 1400971) (lf 131952670539816) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 918828889097732140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159128408208) (lf 136347495743578) (lf 123159128408208) (lf 123159128408208)) (node (lf 3260687) (lf 1044926382410612748) (lf 3260687) (lf 3260687))) (node (node (lf 14161191059) (lf 13690945612) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607913) (lf 9150503893848021368884) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120967257) (lf 1103472078591655956) (lf 8120967257) (lf 8120967257)) (node (lf 3490121) (lf 130851950542870) (lf 3490121) (lf 3490121))) (node (node (lf 88521223397517) (lf 810733701544968220) (lf 88521223397517) (lf 88521223397517)) (node (lf 11584834534455804051482) (lf 100062672404534) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1603345245797105700) (lf 1103492970520854566) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3219847) (lf 8191264187117543702566) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 102263641948218) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 963862686079828008) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 1117004865827848268) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798647) (lf 882780298319216648) (lf 7986798647) (lf 7986798647))) (node (node (lf 139275) (lf 100067638165556) (lf 139275) (lf 139275)) (node (lf 11068316684945203691532) (lf 94564845830188) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1744981) (lf 137997837049864) (lf 1744981) (lf 1744981)) (node (lf 3522845) (lf 6125012668180596998164) (lf 3522845) (lf 3522845))) (node (node (lf 117110136348821) (lf 123159664394326) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 98962758123572) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224209946) (lf 1130491477466808342) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391835) (lf 765696603209416730) (lf 3391835) (lf 3391835))) (node (node (lf 2080595991) (lf 7527109337371195686940) (lf 2080595991) (lf 2080595991)) (node (lf 4228341815) (lf 963875885856505914) (lf 4228341815) (lf 4228341815)) (node (lf 199018786078762) (lf 138000520953904) (lf 199018786078762) (lf 199018786078762)) (node (lf 10470121500) (lf 909823886718648368) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 10000343173) (lf 131950724382820) (lf 10000343173) (lf 10000343173)) (node (lf 3288670247) (lf 810742497772208172) (lf 3288670247) (lf 3288670247)) (node (lf 112713566560397) (lf 116555078467668) (lf 112713566560397) (lf 112713566560397)) (node (lf 25502318652) (lf 1044957168468213768) (lf 25502318652) (lf 25502318652))) (node (node (lf 1433735) (lf 116560447045686) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 6863008549512073887796) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834291348) (lf 1130512367248523272) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260715) (lf 7453250299084138692628) (lf 3260715) (lf 3260715))) (node (node (lf 819742003734659206) (lf 136354475212896) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 134152566751396) (lf 837769592289312822) (lf 134152566751396) (lf 134152566751396)) (node (lf 6376054863) (lf 137999044558874) (lf 6376054863) (lf 6376054863)) (node (lf 3506533) (lf 909815090625626144) (lf 3506533) (lf 3506533))) (node (node (lf 10625756950164884652048) (lf 8855355975473992138780) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235326147) (lf 102261695660090) (lf 15235326147) (lf 15235326147)) (node (lf 24696987696) (lf 138003608223806) (lf 24696987696) (lf 24696987696)) (node (lf 14362402902) (lf 130856379940926) (lf 14362402902) (lf 14362402902)))) (node (node (node (lf 1630343) (lf 10469851164) (lf 1630343) (lf 1630343)) (node (lf 128104984289417) (lf 837764095402262572) (lf 128104984289417) (lf 128104984289417)) (node (lf 1827023) (lf 8855446079352376918102) (lf 1827023) (lf 1827023)) (node (lf 3482023) (lf 1071938084570038284) (lf 3482023) (lf 3482023))) (node (node (lf 1187981) (lf 12483084346) (lf 1187981) (lf 1187981)) (node (lf 11215841098488869093392) (lf 8855274923874838855732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571270) (lf 1130496974353940492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3359035) (lf 1044923084546768918) (lf 3359035) (lf 3359035))) (node (node (lf 102814874558611) (lf 6715389547731715719196) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691421737) (lf 8855355989767643299894) (lf 3691421737) (lf 3691421737)) (node (lf 15101321433) (lf 1130525562998865952) (lf 15101321433) (lf 15101321433)) (node (lf 3482023) (lf 8191264186018032074788) (lf 3482023) (lf 3482023))) (node (node (lf 2617548835) (lf 9150593952646429409308) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 963886881375436884) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056437) (lf 138004280311896) (lf 2056437) (lf 2056437)) (lf 16644137080)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105565330522123) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 819747497198403624) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973270597) (lf 1117015865776078944) (lf 5973270597) (lf 5973270597)) (node (lf 2040053) (lf 6493992579054663139336) (lf 2040053) (lf 2040053))) (node (node (lf 80999653353768227677749252) (lf 102266124582956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199679471754) (lf 8265096202707324796972) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131956429389968) (lf 123152148234336) (lf 131956429389968) (lf 131956429389968)) (node (lf 3227925) (lf 972854491232059404) (lf 3227925) (lf 3227925))) (node (node (lf 12013756563) (lf 13691076684) (lf 12013756563) (lf 12013756563)) (node (lf 8855234388183685070992) (lf 954862083760619572) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 136904298930389) (lf 1130496974890811412) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490125) (lf 1044953870872805398) (lf 3490125) (lf 3490125))) (node (node (lf 121506840682637) (lf 9150395794262824747036) (lf 121506840682637) (lf 121506840682637)) (node (lf 137451504287914) (lf 1008906378935009334) (lf 137451504287914) (lf 137451504287914)) (node (lf 1612353544697692230) (lf 1130500274902138922) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3441021) (lf 882798990016888874) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1089541) (lf 1008918476045942860) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 8855446054063609479208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 927853687049044106) (lf 963886875335639124) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577650871) (lf 127552476135432) (lf 16577650871) (lf 16577650871))) (node (node (lf 647199) (lf 116560312827956) (lf 647199) (lf 647199)) (node (lf 130304007577771) (lf 1008900881242652716) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544308436063486623764) (lf 1130480481410842632) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3277089) (lf 7453178241490100633620) (lf 3277089) (lf 3277089))) (node (node (lf 954862087519248530) (lf 131955757547606) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550824099) (lf 1116991671688183860) (lf 12550824099) (lf 12550824099)) (node (lf 15101304989) (lf 1130500273559961622) (lf 15101304989) (lf 15101304989)) (node (lf 3277151) (lf 972862187813453850) (lf 3277151) (lf 3277151))) (node (node (lf 6375596055) (lf 8264979100320919928860) (lf 6375596055) (lf 6375596055)) (node (lf 12953452704) (lf 105565599383610) (lf 12953452704) (lf 12953452704)) (node (lf 16175177901) (lf 1103500667773452336) (lf 16175177901) (lf 16175177901)) (node (lf 11543863340) (lf 909834881834975294) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 11074117765) (lf 92369446043676) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 864791195556429868) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906480325) (lf 116555346919508) (lf 15906480325) (lf 15906480325)) (node (lf 137455329968348) (lf 5903624713299868942348) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1695919) (lf 12214632502) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 8264961099116549947444) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 1130525561388253192) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522861) (lf 7969885233938512265236) (lf 3522861) (lf 3522861))) (node (node (lf 7896026205551422750854) (lf 16643981412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 963875885588070454) (lf 1499191) (lf 1499191)) (node (lf 1008928926440472734) (lf 1130514567479771162) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424615) (lf 1044943975939096608) (lf 3424615) (lf 3424615))) (node (node (lf 123708011454623) (lf 954848890023739420) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 8855446063959214129210) (lf 14161633475) (lf 14161633475)) (node (lf 16175177961) (lf 1103500669115629636) (lf 16175177961) (lf 16175177961)) (node (lf 15033491552) (lf 1071965576119238724) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 756683911430455428) (lf 98967321215016) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044931881915957384) (lf 9150422824656682041388) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16040714443) (lf 1080981565830152278) (lf 16040714443) (lf 16040714443)) (node (lf 3211529) (lf 6272586616372495335436) (lf 3211529) (lf 3211529))) (node (node (lf 11879587985) (lf 13691781196) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 963875885453852724) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061472918) (lf 137998105034764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522875) (lf 1044925283570057238) (lf 3522875) (lf 3522875))) (node (node (lf 837755303000948874) (lf 774704903854850076) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 171527438237736) (lf 954863183406465078) (lf 171527438237736) (lf 171527438237736)) (node (lf 123709890961569) (lf 1130496975964553252) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424627) (lf 7453277330577507614758) (lf 3424627) (lf 3424627))) (node (node (lf 11476967587) (lf 1116978477548732444) (lf 11476967587) (lf 11476967587)) (node (lf 112163408068740) (lf 116561118314580) (lf 112163408068740) (lf 112163408068740)) (node (lf 2056439) (lf 138004683014238) (lf 2056439) (lf 2056439)) (lf 1008892087766876188)))) (node (node (node (node (lf 1335429) (lf 100064886997046) (lf 1335429) (lf 1335429)) (node (lf 99517145063557) (lf 837761896513224744) (lf 99517145063557) (lf 99517145063557)) (node (lf 180325813108804) (lf 954875278034370636) (lf 180325813108804) (lf 180325813108804)) (node (lf 991351) (lf 1044925282630533128) (lf 991351) (lf 991351))) (node (node (lf 112711552868493) (lf 117659287601196) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 8855392013067104190508) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 123152416686176) (lf 5704933443) (lf 5704933443)) (node (lf 3277079) (lf 1071967771384430604) (lf 3277079) (lf 3277079))) (node (node (lf 10182836931262867980292) (lf 14227816532) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 9150539922645040398388) (lf 1466419) (lf 1466419)) (node (lf 136354006221012) (lf 1103489670777962516) (lf 136354006221012) (lf 136354006221012)) (node (lf 3473749) (lf 7305631313796454940698) (lf 3473749) (lf 3473749))) (node (node (lf 990879889489084556) (lf 7822239228152575868956) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1126002723126591642) (lf 100062672486454) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136905372803241) (lf 1130512369530224682) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359103) (lf 130853292720170) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630585349) (lf 1008923973604081750) (lf 4630585349) (lf 4630585349)) (node (lf 783718705347707014) (lf 6715425585324827770924) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1679437) (lf 1008922871206723668) (lf 1679437) (lf 1679437)) (node (lf 1693419988264583256) (lf 8191246156226359771144) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187975) (lf 12080414772) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 9150593961442522431532) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237829) (lf 1130488177992351752) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162407) (lf 7305631310497920057364) (lf 3162407) (lf 3162407))) (node (node (lf 1237015) (lf 835674) (lf 1237015) (lf 1237015)) (node (lf 3557187621) (lf 98962892423220) (lf 3557187621) (lf 3557187621)) (node (lf 1826911) (lf 1130525562327777302) (lf 1826911) (lf 1826911)) (node (lf 3440993) (lf 8191264180520473935898) (lf 3440993) (lf 3440993))) (node (node (lf 14966595743) (lf 9150422815860589019164) (lf 14966595743) (lf 14966595743)) (node (lf 12953452704) (lf 8265096210403906191418) (lf 12953452704) (lf 12953452704)) (node (lf 16108085422) (lf 138001863180350) (lf 16108085422) (lf 16108085422)) (node (lf 12214951990) (lf 909835981346619454) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 13221798021) (lf 102265050841116) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 8264961094718503436332) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886822541) (lf 9150666041026793046100) (lf 130305886822541) (lf 130305886822541)) (node (lf 210014640521278) (lf 6493920523659648335884) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2214731789) (lf 136351656640566) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 8855256909476329340980) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215052822) (lf 666609718516678668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260721) (lf 1071978767037743124) (lf 3260721) (lf 3260721))) (node (node (lf 50031738724379) (lf 16107044970) (lf 50031738724379) (lf 50031738724379)) (node (lf 7986405415) (lf 105565330915382) (lf 7986405415) (lf 7986405415)) (node (lf 122609909481630) (lf 1130493677161185312) (lf 122609909481630) (lf 122609909481630)) (node (lf 3441003) (lf 8191102056431446442020) (lf 3441003) (lf 3441003))) (node (node (lf 123708011454609) (lf 1008892084881145884) (lf 123708011454609) (lf 123708011454609)) (node (lf 6778560579) (lf 1080966172667330618) (lf 6778560579) (lf 6778560579)) (node (lf 1085498367919587504) (lf 1130514570432561222) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 819211) (lf 1044957172494745668) (lf 819211) (lf 819211)))) (node (node (node (lf 92368641532038) (lf 112161460944936) (lf 92368641532038) (lf 92368641532038)) (node (lf 58827026571307) (lf 105564659728428) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101190349) (lf 1080987063388209242) (lf 15101190349) (lf 15101190349)) (node (lf 3178765) (lf 6272613637970259607564) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 15033958496) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849705) (lf 105565196697652) (lf 132503030849705) (lf 132503030849705)) (node (lf 5973401685) (lf 1130525561656688652) (lf 5973401685) (lf 5973401685)) (node (lf 3277119) (lf 1044926383081701398) (lf 3277119) (lf 3277119))) (node (node (lf 18143888236557) (lf 774704904928591900) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399019) (lf 963870381855916086) (lf 34638710399019) (lf 34638710399019)) (node (lf 1859683) (lf 1130514568150859812) (lf 1859683) (lf 1859683)) (node (lf 3252619) (lf 972868784883220518) (lf 3252619) (lf 3252619))) (node (node (lf 12013854883) (lf 774711500924616744) (lf 12013854883) (lf 12013854883)) (node (lf 6912794691) (lf 1008923977160851542) (lf 6912794691) (lf 6912794691)) (node (lf 2056419) (lf 1044912088490803208) (lf 2056419) (lf 2056419)) (lf 819747500486737960)))) (node (node (node (node (lf 1597575) (lf 105565598990343) (lf 1597575) (lf 1597575)) (node (lf 774711505958748292) (lf 7822338313941447966760) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 50033081294923) (lf 1117004865827717196) (lf 50033081294923) (lf 50033081294923)) (node (lf 974951) (lf 1044926382142177288) (lf 974951) (lf 974951))) (node (node (lf 7526974222789667537028) (lf 11543560236) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538393350181) (lf 963864885371519020) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916739) (lf 131948912394340) (lf 14295916739) (lf 14295916739)) (node (lf 3244315) (lf 6124994653782087483412) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670547) (lf 14227947604) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 963869283418030132) (lf 3959840787) (lf 3959840787)) (node (lf 52232909840411) (lf 1103500665894404116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408215) (lf 747682204699901978) (lf 3408215) (lf 3408215))) (node (node (lf 2214846491) (lf 819740900933943324) (lf 2214846491) (lf 2214846491)) (node (lf 4094074925) (lf 1080963973644107830) (lf 4094074925) (lf 4094074925)) (node (lf 136355549880488) (lf 1130522265135022122) (lf 136355549880488) (lf 136355549880488)) (node (lf 3473791) (lf 8191264189316566958122) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2483200005) (lf 9329000538) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 7896017206044386557996) (lf 1384489) (lf 1384489)) (node (lf 13758980293) (lf 1008922871475208276) (lf 13758980293) (lf 13758980293)) (node (lf 1121531563521933528) (lf 1071967771115995144) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302667) (lf 136351522422836) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907620) (lf 1116987273641754668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834406084) (lf 1130496974085505032) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3309863) (lf 7969732111551181389844) (lf 3309863) (lf 3309863))) (node (node (lf 10256777044239291965446) (lf 15033204832) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3557072917) (lf 1116991671688282164) (lf 3557072917) (lf 3557072917)) (node (lf 6510338135) (lf 1130494776270176282) (lf 6510338135) (lf 6510338135)) (node (lf 3375461) (lf 7453223284083444187168) (lf 3375461) (lf 3375461))) (node (node (lf 999887088878043286) (lf 1008911880117026844) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 97322144410151951708749891) (lf 9150539925943575281722) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16040706222) (lf 138002265882686) (lf 16040706222) (lf 16040706222)) (node (lf 1573003) (lf 999910174259494974) (lf 1573003) (lf 1573003)))) (node (node (node (lf 581639) (lf 10469720092) (lf 581639) (lf 581639)) (node (lf 128104447402121) (lf 864793394579718188) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989323) (lf 1080981565830021206) (lf 6375989323) (lf 6375989323)) (node (lf 3227907) (lf 7453151215494289850380) (lf 3227907) (lf 3227907))) (node (node (lf 3288604689) (lf 117660227125306) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 8264979113515059462196) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 1130488178260787212) (lf 122610110881943) (lf 122610110881943)) (node (lf 3522869) (lf 693636810148102166) (lf 3522869) (lf 3522869))) (node (node (lf 85232590957989897477251082) (lf 6715371533333206204444) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135252212596886) (lf 7822338321638029361206) (lf 135252212596886) (lf 135252212596886)) (node (lf 1585320401457315872) (lf 137999447212064) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375473) (lf 909817289648881700) (lf 3375473) (lf 3375473))) (node (node (lf 8265006124671624773776) (lf 1080949679992815644) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6778626117) (lf 112163071672396) (lf 6778626117) (lf 6778626117)) (node (lf 811059) (lf 1130522267282505802) (lf 811059) (lf 811059)) (node (lf 1106026) (lf 1044957172628963398) (lf 1106026) (lf 1106026)))) (node (node (node (lf 352267) (lf 123156577386536) (lf 352267) (lf 352267)) (node (lf 90068884532267570048622602) (lf 1080969475228827692) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101173905) (lf 131948912345178) (lf 15101173905) (lf 15101173905)) (node (lf 3293453) (lf 738667308863750156) (lf 3293453) (lf 3293453))) (node (node (lf 5570256915) (lf 16107700336) (lf 5570256915) (lf 5570256915)) (node (lf 106114751766673) (lf 8265060178308352278580) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120901719) (lf 1130485979774369812) (lf 8120901719) (lf 8120901719)) (node (lf 3211591) (lf 909809593067487254) (lf 3211591) (lf 3211591))) (node (node (lf 10478020867438799962132) (lf 6862999529118679597084) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 34638576115755) (lf 9150548930943806783542) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913024067) (lf 1130496976098770982) (lf 6913024067) (lf 6913024067)) (node (lf 3449251) (lf 7305793449980110340134) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 6862999535715749363752) (lf 1351717) (lf 1351717)) (node (lf 56630151012419) (lf 1117010368217940054) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859763) (lf 1071938084301602824) (lf 1859763) (lf 1859763)) (lf 837764092583575559))))) (node (node (node (node (node (lf 286739) (lf 1116987274916986924) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 8855247895680004816936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117661100425350) (lf 136352327729242) (lf 117661100425350) (lf 117661100425350)) (node (lf 958565) (lf 7453178234893030866952) (lf 958565) (lf 958565))) (node (node (lf 1663115) (lf 136350717116456) (lf 1663115) (lf 1663115)) (node (lf 783720904639398026) (lf 9150503889449974857772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 131955221430416) (lf 131948912394330) (lf 131955221430416) (lf 131955221430416)) (node (lf 3293455) (lf 7453250294686092181516) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 123158993305676) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607889) (lf 7896161325630509187124) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709622509781) (lf 1130493676355878932) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195211) (lf 1044942875756363798) (lf 3195211) (lf 3195211))) (node (node (lf 86322065875085) (lf 810733701679185948) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584834534455803985946) (lf 1080963973643976758) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 13134604253569890156580) (lf 1130514568285077542) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375485) (lf 1044946175365038118) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1597587) (lf 102263910383674) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 92366091010088) (lf 30239321546787) (lf 30239321546787)) (node (lf 99739700883462732043010058) (lf 963886874530332756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986667575) (lf 891787497708175368) (lf 7986667575) (lf 7986667575))) (node (node (lf 253969) (lf 102266661453876) (lf 253969) (lf 253969)) (node (lf 11068316686594672459788) (lf 94565114265644) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 46734814781461) (lf 137999045009434) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178785) (lf 6272586620770541846548) (lf 3178785) (lf 3178785))) (node (node (lf 117110136283269) (lf 14362116182) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550856883) (lf 98962892341300) (lf 12550856883) (lf 12550856883)) (node (lf 1558295504352788506) (lf 1130493676490096662) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440987) (lf 7453250302382673575962) (lf 3440987) (lf 3440987))) (node (node (lf 4228112411) (lf 7822257242551085383708) (lf 4228112411) (lf 4228112411)) (node (lf 4228341807) (lf 105565599252538) (lf 4228341807) (lf 4228341807)) (node (lf 199018785882154) (lf 1130511270421233712) (lf 199018785882154) (lf 199018785882154)) (node (lf 11275395112) (lf 127555160490032) (lf 11275395112) (lf 11275395112)))) (node (node (node (lf 11074084997) (lf 131950724382822) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 810742498040643628) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849485) (lf 116555346903124) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056429) (lf 130857454075912) (lf 2056429) (lf 2056429))) (node (node (lf 1695879) (lf 117659958689846) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 7822239241346715402292) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 909801899371872264) (lf 1761367) (lf 1761367)) (node (lf 3309867) (lf 909808493555859476) (lf 3309867) (lf 3309867))) (node (node (lf 963857191810515078) (lf 835684) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 134152566751380) (lf 837769593363054646) (lf 134152566751380) (lf 134152566751380)) (node (lf 105784551419033653416149022) (lf 1130511268944838682) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3539301) (lf 972865486348337184) (lf 3539301) (lf 3539301))) (node (node (lf 1297089471455674384) (lf 954848888949997596) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13624729795) (lf 1080966172667232314) (lf 13624729795) (lf 13624729795)) (node (lf 16175194345) (lf 16846225470) (lf 16175194345) (lf 16175194345)) (node (lf 14362435670) (lf 15973810238) (lf 14362435670) (lf 14362435670)))) (node (node (node (lf 1122313) (lf 131951865233436) (lf 1122313) (lf 1122313)) (node (lf 792726454291169416) (lf 837764095536480300) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1958095) (lf 9150593984532266614870) (lf 1958095) (lf 1958095)) (node (lf 3514795) (lf 5682272791614206427148) (lf 3514795) (lf 3514795))) (node (node (lf 10805715081) (lf 12483117114) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126824) (lf 9150422829054728552500) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8191327264458147414166) (lf 792710508083281932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3391803) (lf 6125057705276382412822) (lf 3391803) (lf 3391803))) (node (node (lf 6862900449933387776138) (lf 6862963500321660567580) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120623157) (lf 7896161326730020814902) (lf 8120623157) (lf 8120623157)) (node (lf 123710025179297) (lf 138004279853088) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506545) (lf 1071978768111484964) (lf 3506545) (lf 3506545))) (node (node (lf 2885984291) (lf 85768752889884) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 116561118183508) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007267) (lf 138004682965080) (lf 2007267) (lf 2007267)) (lf 105563585478663)))) (node (node (node (node (lf 1106053) (lf 105565331218486) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 819747498003709992) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294601) (lf 12885770340) (lf 4765294601) (lf 4765294601)) (node (lf 2007253) (lf 7231862342004387381256) (lf 2007253) (lf 2007253))) (node (node (lf 81000833945388945089052676) (lf 12886310956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 954857685714108460) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 123152416669792) (lf 1728595) (lf 1728595)) (node (lf 3293461) (lf 7453367388276404027404) (lf 3293461) (lf 3293461))) (node (node (lf 7748434236364146507923) (lf 131955086458956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 954862083894837300) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1117015867454570708) (lf 1130500273425743892) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3375445) (lf 6125039693076896153626) (lf 3375445) (lf 3375445))) (node (node (lf 121506572181645) (lf 6863008536317934354460) (lf 121506572181645) (lf 121506572181645)) (node (lf 137451504287898) (lf 1008906379203444790) (lf 137451504287898) (lf 137451504287898)) (node (lf 1612353544697692198) (lf 93466340605994) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3473789) (lf 909820588183765034) (lf 3473789) (lf 3473789)))) (node (node (node (lf 872488965) (lf 1080976070084001868) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 92365822656552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113263389532298) (lf 963886875604074580) (lf 113263389532298) (lf 113263389532298)) (node (lf 136356019486902) (lf 130851011018760) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 647215) (lf 117659824472116) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 1008900881376870444) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974708232082422267924) (lf 1103463281693196296) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3195173) (lf 1071941383641841684) (lf 3195173) (lf 3195173))) (node (node (lf 954862087049461892) (lf 136353804124246) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824083) (lf 1008905279289163828) (lf 12550824083) (lf 12550824083)) (node (lf 14832804045) (lf 137998776123414) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 1044942876024799258) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 837755299309240348) (lf 6375858207) (lf 6375858207)) (node (lf 1581232) (lf 1080969476168351802) (lf 1581232) (lf 1581232)) (node (lf 15906480301) (lf 1130522265537675312) (lf 15906480301) (lf 15906480301)) (node (lf 12080701492) (lf 972885277557686334) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 13221601413) (lf 94568469331996) (lf 13221601413) (lf 13221601413)) (node (lf 2751766537) (lf 7822239236948668891180) (lf 2751766537) (lf 2751766537)) (node (lf 13758931085) (lf 1080980466318491732) (lf 13758931085) (lf 13758931085)) (node (lf 7986733119) (lf 6051198665889813790732) (lf 7986733119) (lf 7986733119))) (node (node (lf 7600842271574581133446) (lf 12214648886) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 819754094939258932) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 127552476585992) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178801) (lf 1044943975133790228) (lf 3178801) (lf 3178801))) (node (node (lf 1269787) (lf 868454) (lf 1269787) (lf 1269787)) (node (lf 4228309031) (lf 105565330817078) (lf 4228309031) (lf 4228309031)) (node (lf 123160269340830) (lf 1130525562596212762) (lf 123160269340830) (lf 123160269340830)) (node (lf 3457383) (lf 6494001601647080685604) (lf 3457383) (lf 3457383))) (node (node (lf 106113677893777) (lf 963856088204754972) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 102261695742010) (lf 15235375299) (lf 15235375299)) (node (lf 132507057856689) (lf 1130522266879852612) (lf 132507057856689) (lf 132507057856689)) (node (lf 15033524320) (lf 8191327254005001420868) (lf 15033524320) (lf 15033524320)))) (node (node (node (lf 79174032212100) (lf 100066832859176) (lf 79174032212100) (lf 79174032212100)) (node (lf 1044931881915941000) (lf 918839888643194924) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14966972615) (lf 1117010363385987158) (lf 14966972615) (lf 14966972615)) (node (lf 3227913) (lf 693631312589963276) (lf 3227913) (lf 3227913))) (node (node (lf 1319057) (lf 14228652116) (lf 1319057) (lf 1319057)) (node (lf 97318524526761) (lf 105565196599348) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 1130512367516958732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162431) (lf 7453232285785140805654) (lf 3162431) (lf 3162431))) (node (node (lf 837756402512576650) (lf 8264916049926136627228) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1405189058061565992) (lf 954863183674900534) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 15101304993) (lf 792723702222815268) (lf 15101304993) (lf 15101304993)) (node (lf 3473779) (lf 8191147093527231856678) (lf 3473779) (lf 3473779))) (node (node (lf 12013838499) (lf 85769021341724) (lf 12013838499) (lf 12013838499)) (node (lf 116561454579844) (lf 1080980471687282772) (lf 116561454579844) (lf 116561454579844)) (node (lf 2023651) (lf 16846274792) (lf 2023651) (lf 2023651)) (lf 1080949681804935196)))) (node (node (node (node (lf 1597573) (lf 100064887078966) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 105564391292968) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477229060987322376) (lf 9150539935839179931724) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 8121147495) (lf 6494001586253917896712) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552835717) (lf 11543461932) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538124898341) (lf 9150539918246993887276) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107619411) (lf 1117015860944093280) (lf 6107619411) (lf 6107619411)) (node (lf 3293463) (lf 1044953870201716748) (lf 3293463) (lf 3293463))) (node (node (lf 10182981046450943836164) (lf 123159530176596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 963869282344288308) (lf 3691421747) (lf 3691421747)) (node (lf 136354476007638) (lf 1103490770289606676) (lf 136354476007638) (lf 136354476007638)) (node (lf 3490133) (lf 7453205266386399789082) (lf 3490133) (lf 3490133))) (node (node (lf 990878240020267148) (lf 7896026204447548293148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094124085) (lf 1080963973644058678) (lf 4094124085) (lf 4094124085)) (node (lf 16644964585) (lf 909820591069544490) (lf 16644964585) (lf 16644964585)) (node (lf 3383707) (lf 7453367404769078444074) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 117657073172566) (lf 1409392645) (lf 1409392645)) (node (lf 819747502366670982) (lf 6862999537914772619308) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 182524098199620) (lf 116555346821204) (lf 182524098199620) (lf 182524098199620)) (node (lf 136905775456473) (lf 1044943974328483848) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1302673) (lf 12080431156) (lf 1302673) (lf 1302673)) (node (lf 130304007577741) (lf 94564845912108) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237781) (lf 1130491476527284232) (lf 121510599237781) (lf 121510599237781)) (node (lf 3211559) (lf 7453205263087864905748) (lf 3211559) (lf 3211559))) (node (node (lf 10256632915856606773254) (lf 868442) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557187605) (lf 98963160858676) (lf 3557187605) (lf 3557187605)) (node (lf 53332690034775) (lf 138004682424342) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473761) (lf 1044946174559731738) (lf 3473761) (lf 3473761))) (node (node (lf 10671579287) (lf 918839887569453084) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 954865382295502906) (lf 1597507) (lf 1597507)) (node (lf 131957436039342) (lf 138001997414462) (lf 131957436039342) (lf 131957436039342)) (node (lf 12483387450) (lf 972886377069330494) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 73735) (lf 12886179868) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 819749696892747820) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 117654455795798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 25636356158) (lf 666609714825691148) (lf 25636356158) (lf 25636356158))) (node (node (lf 3288473613) (lf 12886425658) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 9150404814656219037748) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038389123694614) (lf 1103463281961631756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3309873) (lf 5903651740395191353366) (lf 3309873) (lf 3309873))) (node (node (lf 32437673615379) (lf 16643981418) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638307581975) (lf 105565330948150) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 1130494776672829472) (lf 1843297) (lf 1843297)) (node (lf 3457387) (lf 1044926384021225508) (lf 3457387) (lf 3457387))) (node (node (lf 864779649745649808) (lf 85768618590236) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 46734412128323) (lf 1116994970223198266) (lf 46734412128323) (lf 46734412128323)) (node (lf 974947) (lf 1130522267014070342) (lf 974947) (lf 974947)) (node (lf 1138788) (lf 130857454567492) (lf 1138788) (lf 1138788)))) (node (node (node (lf 92368641532036) (lf 116559507521576) (lf 92368641532036) (lf 92368641532036)) (node (lf 58827831877675) (lf 105564659810348) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174932173) (lf 1117015860944044122) (lf 16174932173) (lf 16174932173)) (node (lf 3195149) (lf 720652910354235404) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 1572964) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607919) (lf 105565196730420) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426882133) (lf 127552745021452) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309887) (lf 1071947980845924374) (lf 3309887) (lf 3309887))) (node (node (lf 15944730714125) (lf 8855211860285916020764) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638710399003) (lf 963870382527004726) (lf 34638710399003) (lf 34638710399003)) (node (lf 6913040483) (lf 1130525563267301412) (lf 6913040483) (lf 6913040483)) (node (lf 3375481) (lf 999890383050096678) (lf 3375481) (lf 3375481))) (node (node (lf 15235080355) (lf 774711501729923112) (lf 15235080355) (lf 15235080355)) (node (lf 6912860231) (lf 117660629893206) (lf 6912860231) (lf 6912860231)) (node (lf 2056403) (lf 6051198663690790535176) (lf 2056403) (lf 2056403)) (lf 963862688294420520)))) (node (node (node (node (lf 1204363) (lf 105565598990347) (lf 1204363) (lf 1204363)) (node (lf 810740302977712260) (lf 918826689671823400) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 58829040083011) (lf 1008918473428697164) (lf 58829040083011) (lf 58829040083011)) (node (lf 974935) (lf 7453250292487068925960) (lf 974935) (lf 974935))) (node (node (lf 7527046280383705464964) (lf 11543593004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 9150548925446248644652) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 136347495776356) (lf 14295916691) (lf 14295916691)) (node (lf 3277083) (lf 7305586274501646270484) (lf 3277083) (lf 3277083))) (node (node (lf 117110136283283) (lf 131955623329876) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 8855401024664405458996) (lf 12282405043) (lf 12282405043)) (node (lf 50033349713947) (lf 1103503964429336596) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424599) (lf 7453232287984164061210) (lf 3424599) (lf 3424599))) (node (node (lf 2214846487) (lf 819740901202378780) (lf 2214846487) (lf 2214846487)) (node (lf 4094074909) (lf 1116992771199942710) (lf 4094074909) (lf 4094074909)) (node (lf 136355549880488) (lf 1130525563669954602) (lf 136355549880488) (lf 136355549880488)) (node (lf 3506559) (lf 1044946175633473578) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630683653) (lf 136348502523994) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 810742496966901804) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832738507) (lf 1008922871877861460) (lf 14832738507) (lf 14832738507)) (node (lf 136905574121688) (lf 8191327221019652587528) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1433739) (lf 102266795671606) (lf 1433739) (lf 1433739)) (node (lf 1062946280693907596) (lf 1116987273641771052) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406036) (lf 1130500272620437512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162411) (lf 7305658332095684329492) (lf 3162411) (lf 3162411))) (node (node (lf 84023517546408279781031942) (lf 15033221216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33538661720085) (lf 1116991671688314932) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510338127) (lf 765696606900404250) (lf 6510338127) (lf 6510338127)) (node (lf 3391845) (lf 7453232291282698944544) (lf 3391845) (lf 3391845))) (node (node (lf 1318945) (lf 105563586068508) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 963872580879171642) (lf 13356277955) (lf 13356277955)) (node (lf 1974385) (lf 118755108257854) (lf 1974385) (lf 1974385)) (node (lf 13691314252) (lf 127556905418814) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 1122439) (lf 123155772080156) (lf 1122439) (lf 1122439)) (node (lf 97318121808009) (lf 7822257251347178405932) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989319) (lf 1117010363385856086) (lf 6375989319) (lf 6375989319)) (node (lf 3293443) (lf 7969660049559096819724) (lf 3293443) (lf 3293443))) (node (node (lf 9731940489) (lf 12482986042) (lf 9731940489) (lf 9731940489)) (node (lf 1071953480082866342) (lf 837768493448773684) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 135804250415303) (lf 1130491476795719692) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178809) (lf 7453178242589612261398) (lf 3178809) (lf 3178809))) (node (node (lf 85232590957989897410068490) (lf 756690506419077148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107986125593821334) (lf 918834386253217846) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 193520556818464) (lf 1130512368859136032) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408241) (lf 7453367401470543560740) (lf 3408241) (lf 3408241))) (node (node (lf 1008911880453079184) (lf 1116978477548650524) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6778691653) (lf 1008918479602712652) (lf 6778691653) (lf 6778691653)) (node (lf 679987) (lf 1130525565817438282) (lf 679987) (lf 679987)) (node (lf 1138794) (lf 1071978770393186374) (lf 1138794) (lf 1138794)))) (node (node (node (lf 614411) (lf 11275108392) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 1116998272247857196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174915729) (lf 136347495727194) (lf 16174915729) (lf 16174915729)) (node (lf 3162383) (lf 7453223273088327909388) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 16644571256) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 918833286741590068) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288981) (lf 1103466581033435156) (lf 6510288981) (lf 6510288981)) (node (lf 3408201) (lf 972859988790198294) (lf 3408201) (lf 3408201))) (node (node (lf 10478020865789331144716) (lf 7822230220953321111580) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638576050203) (lf 1008906378532306998) (lf 34638576050203) (lf 34638576050203)) (node (lf 15235301538) (lf 1130500274633703462) (lf 15235301538) (lf 15235301538)) (node (lf 3473785) (lf 7453367402570055188518) (lf 3473785) (lf 3473785))) (node (node (lf 29140078370853) (lf 7822230227550390878248) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 123158187999322) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1728691) (lf 7305586267904576503816) (lf 1728691) (lf 1728691)) (lf 105564659351559))))))
set_option maxRecDepth 524288 in
private def p32740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6dc8515177a2e6015c147806b0cd619b43c187850d6a1a2c8528d8122ea33b414c82951ae6094c6d25175810619048b88d13022a05c40b5816d016e004c04d5171810619048b8517381061904017803119da344c8b8c101030e05b2873c31b074a0e12372c0e121cd19a633486e4a2df011c80a516d848a361a8b5c2451a79407680e8cb4a2d3119c0675167858e0b246be5165808a40528a4c45f08ba45228b1c0df2241426605b80bd213133668b1916519b205cc66e516582f605d468051639a0634e40bb8cdea2c316d42de85bf08b20baa8a7c7830d7d44f68a7913d19c901ce0238072a2bf1594275515d9b3611a46ca515b885e33bc21a9159805e023a8abc7750d71455609b8d2aa2a7036c06b8caca2a308fc1238cb8a29f0a7c14a8d6ca29b1aac8a5c7750cdd436602d824721b145266c384691b05451e02c80b121da04fa8a2c4c7099e15546c451438f2e1b92677c08708d210bc2218ceea283037406d8cb6a27f43ec174513d8522338289dc7850ced40062f0864520021da289cc6550f2b19148008794a26f3fac39e51358b0a42ce2f090b30e7944ce81c85848f1b1e34322513181ca44be026809aa24701840219122a25b1e14360512b83a60ed2894c05b2229441e2379106a24f0f7481d51258cfe1e0c33a512381be01ba890c0810086026a88fc061223b01bc88dc649008601140cb50af88c242ba88cc6830161445e0f1828ca22b07a411651138086018403750af810242ba888c22b221f03e436bc6d70d75443606890b180be42c2885c0250519442686d8d5aa20f138c2aa51059b5611a46d450a38106428a881c045205d44066a484691a9943fe0358001026d4096023902485d70bac05850fd811a0b9433b90fb8f0a1b42036c04500d901de02280e700ed43e604390f788c2033a87ad0ed016143ce3ba8692a1e3037485050ef80c601c2876c6930eea1a0a36bd041026d0bae34382eb0cc3198436b50eb84a232d2874c07b00fa3502873c0810312426236fc059067a0db409b86df0f061a42683c08102e205cc04d804b1a0d439602c803301b201ac84fc0b1213e19aa871c75b0d3d438632081f3051901060f3807d089e110c6e98de300820ee40065049a0920b9286fc23d04660d3409b50b7a16e1ad2111d0a1212e088a86ec1a5026d436e0c290c4a1b300c403550d784aa01c286ac7830d69434e02f806ca1a30b0c867c1ed0519433607083b4a19703740e090c98162431e84f86a6a18b1904861c08302d5426e84d8175010233e2860c0ff028942fe11590bd8d2a1d6c35d50bb826e01ac85cc691216f1e0c33550b58f0a1a2a859c7970ed142c6021806ea15f110c2175037810e40da856c69703d208ac855c6610d7942a63cc87538f161d4a851c6412145088e8098dec8437086c00a8222a14f020c85150a583d208aa851c10702dd428617280b10d9e427e3c1867ea13b09841da509b82e205cc0ba8d2119f24266025809aa12f117c22e90959bb611a46f1509383d608ca848c5ed0bca18e23b1c5c30ccb19943b14fed9fda18d2847c0492029423606f8070a11713f444a508981ce01b2843c641210b020c0b750538a0a414a31dc60f0a1218ea0fbc1f503ee1802049c5330125199e3338780a107183c32650818c2e18d283fc15502f941f631a86050cc61de283bc61120ed19a633487878f0e191283dc7890ab541e631183f909a141de18f8346a0eb18ac83550738aba1e2639986638cc61e24322507183de00aa836c60d09361424836506f8c421952836c125097d1b662ad87110f161cca0f8c64503e21b62835c60d0c751db63b685e08e271df43895069868e014410e50678e1e1c8e3cb87228eef1c8c3cb8776a0cb1344387871b8f2e1c6a831c641071e0e441968286a0c31df436c505f8766417618382f7019d416e01280270afd024e0e780930329416616c8286a0af194482ac5c10f2a1e5c3ae50538c6a12362ad877b0efa1cd2241c48301761232828c60909ea1244255407380be098c039504f8686040c094442d878e10b2234c08708d20f1c219504d8c220d12825c129004a087a824c6b5208f1e0c36743938c820e4a377c7830ddd411605d80cb03b1410e0328404a0831d6c34a503f86420d1281ec0c1018e00aa81dc6070b1240e6322874103e31df43c641ef83de07c430044e789ce01942348404a06f11ac21950358b5616bc55d503381de01ba818c0e70366075a817c0e7205b017c03741e181fe04aa0edc1e1016e076a815c5af0c9918fe306863ea0531194245502780be03a412f8070a04b017c1318070a0470b5c2dd442d810e11a421644ed89da17c427350218ade193280fc5630c994076664851d1999406e80c84e6a017021c1e0900aa033118c2a7c065077e10122a5c54f0196152a80bc4630915405602f80eb00e1404e0da8569202311942a8500f80be4036075806ea01710f4230842ca013118c20145e98bee17a4803c5330c99401621085212007191439190018f2e1e1a7ffc2db05113ff63bc873f8f161cfa7fdc2a31ff3191436587650f1d3fde2fb85e91feb16bc7f9c52b0c993fc62a186509fdf10842934fed8eee3fae3cb87949fd3127424f802a9fcf07cc16c823a9fcb14dc24b85209fc713e47f14bf589fa14145fa4bfd97fa13e460646358c0a18d27f1c3f90829) (ReplayFast.packedGroup 6 0x357406c806b0cd619b43c187850cfe1a4433b915b01560b241668da51b220e1c8df828d051e33b4012808d23a705c40b6515b8362357406c81b91b8a066c02b915b1a2603d409c84cf1b6e11a46de807f08ba02c28adc1b11aba03640dc8dc50336032c05e80570c8245c40808ced02da01e40b880b108ba117c8ad8dbca3a336941ab8d2ca39f05c40d890a30336070469251cd859a01f434280b10b7a472e84b8deca39303e40d2807d06fe0d5c0ac91b121e61a728e3c68704f2471639786c6a38719046b88d8d010a433a8e0d1c11aa546d60f691b4a3830dfc6d146f7834e01ec37b51bf810219041558288a37b17242dc46f78756056437b872f0d41449689280b0a3771a0405851b99b1a0dfc6d251b7810a46728dac641010a0aa4145514da29a07028d9c0b7061146c607c8136a35f125c29b8522a127018c84951ad80fa09e28bed17d016105ae04186490c820b5418480b701c605ac8438101033146a6323864105860b04169828ca33b19048ce46e78f161b9a8cdc05701b2067c0e0813722ff43cc35550eb8eb61b123eec231214645fc41242318462466c6a190eb0fba3404118823d22c9466e3ee8d01046208f48cd805f008a03a4038519b996a20942fc85ed06ba20942fc85ed23520184118823d235a093c8cd8d3aa35b20948d5c5f90bda0d6a8d4c2d506b5469e13d91a5811a468e36391a18e5e19f28cfc08101c60acc897519d83e60b6414651999172219648e811310c91f760889199046208f42f285ed11720dac19e87dd12ae34ec31c8073196a09241288d3d1a860b548cdc1eb0469351e2078d46a33317942fc8346a32f06fc1d851958d8e00348c9c72f0cbd464685180cb0b7234da8c5c2d50465461e0098043033205b2864d0c9038945f63ad8684904b20948be83a511a1209e05b80c300d920968be90e10c8220948c388271a46462c07f81450366354c1d9918f85ae119c8c64827a30e1904413917d21c2428c8c789b102d605b406480b7019606c400981010766349467e817b1a6e336c2dc82ff0135463e851918722fa43848c581010306421c1d980c9019634dc8c6c5cb0b71462e32085e50bf2462c1a38ae2a31719045a383650461461e3208b4706a245f2333c6670e2d424e16a9092a2fb234447d85e50bf219046a283b1010606c48be816f02020d1a8bec23106ca22e2569c7990e4b1e2c392477b8efa1dea401cd45214634ba388c78b0e2108c6441813b82762b4c118917d1006460e06480cb227f16f46e44803a2fa460c6ae88030c8205bc0129187227e37248c4c4670b7944fe6d28d91058e01f406e80cd1b920b746c081e904f616cc36085bf227d461e3209188a307200c8be91830c8206c40b790db004a461c8c4c28d05b637228c3c647057e29ea8c1cda50c820ecc0d8816f02d6436c012810102e233b4689807901ae00dc04686770f0a1b4417282c5058e46061468d90a2fb428c8be917f8bf217b41ae42319a8a08c4569917d875e4382823c6bf208e0b92870c641230108c687085f90bda08c41ad50e195a604ec870917d1a79438640190e122fe0ebc53d517f8c8e45fc15e5181a2ee2eb28becad3044a0ebc8be48038c8e021404082bf100545f63208bad1a8a17e42f6835b22ed45d602d8641214a08ac88b8d4095a704ec8ba8ad305de0bec2da8d5295a745d46a28ad30bf217b41d2917d14b145de1d28b56a2eb428c8ba82f9113d45d62fc85ed06ba2b4c5ab83a51a5e0d4c6c0825b1b8d2b4e3208a6905f22eb209dc13b06391e8617686558b7e16ca18ec64111cd061630f853d0ca904ee8ba831d1a8a428c6978059051e0e1c6c8827315a6360485286bd0e5e1a5c2fc85ed06c62e1409d9087033606e46e28541027904ee18e91751a8a428c6978059051e0e1c6c8827315a6360485286bd0e5e1a5c0c286ed0df21e840798137027606b430f865495a7428c2fc85ed06ba2b4c1d78b5695a717942fc82531ae60d145698205172945d618e9177214634bc8c1918122e9460e85183531a5d0e1e0418641070d45d68518d2f00b2020c14785e50bda19046c091831ae609540f5825704a6330414586391b4a45cc6c880db052a01ac676866d22e21e14689868b01ea45d41b38c12a307020c14785e50bf219040fe83452306421c06482891b220a6467691711a26461619e88b8a30717e42f281fd068a0404689833d15ed4606041828f0c820d4c1d883af1b0206c4179825321b60a246b98ced053236428bbcd45063b0e9418e4cdd85a60eba1c3c28b051200940649086863b0e1c2fc85ed19ba428c18e4185873206141c3838906360c6466e90a3010617942fc85ed0c820d745ab8ad307620d1c0d8810102dd337614786411a82021414482db1aa50e1e1c383a519ba17e42f69177075e2d5c1ad917f84ae35428bbc2611aa1337614785e50bf217b469d82910532350c66e834522ee45f61ad825b1aa145de5ab8ad307620cf43728d00870f0e9485185f90bda0c761ae88d0830b0e641c28387063a0c6c18c827322ee06128bdc2911a7545e602180df205906161478d45198245e467690a31a5e037c89081851aba067c8b88d1300b204dc34886950f061d6c34486bb22ea429401e8d8104aa35ca8bcc299052a35cc12f8da4a2ef35148bc8d5d0362436c67680d322ed45e606c9176a147)) (q (ReplayFast.packedGroup 6 0xb2c17551e18c822d3c1d28ba6a3bb001469e81351b020dfc2fc85ed06c619041a888bea37b015c12190f5806601aa33dc00523ba19ec6a280f9233605c48ac467b8336477433d91b501b206fc06480bd00ae19041688d67047a090c8f08289237a03e48d8919b0d2605c40ba877521ea1bcc1d983ab06fe33948cf8d6ca37b001406480b71a8646f46a851e18cf6066c8ee91b5000a032c06491e11a8643d417f85b91aa547860cd80d905a2359c12181bf0196032402b91b10d261dd487a86f307660bfc1d585b906fe445a33dd1dd037e04d400281bd01b2066c06480571a7a360407c91b10cf6466c3498ce302e205cc3ba8d0b0de642648f08d7d059e478e1bf83aaa3bb0d4c8ee51e1851e015c8df82af1afe35ac165824d00660b94035914b0da519ee0028d3d00f603640cd80c9017a015c32081750382477c356837f0eb635f433d8289051e00bc04651df81f201ec8ef8158a303032405e864103c607a48c05159837e04d400281bd22b236d420784131b6e370c26d85650a9545660028d4501f201ec0df8135037a03640cd80cb016e015c8f081390d221e0c33a86a723c6070c2ab8485086a113c8ac8ceca3c702dc05e817302ea344c676804b089e02728f0c0cb0186131c2a585651b8613346db83bf0805477e34e869b0eea1e1434986a90272070c26385570a9547761a88d80a1eb43d400280cb019216f46a950f5833646d487a816aa36b036412382c91acd43d602b819b23621a443c1866b01b2032c06490f523ba01ac01991b4a3bb090c06580c9236b16f488bcda3236a35ea87ac057033646c434a875b0d8a01ec06c80cb016e03240f482cd1ace08f418485bd051e09e4872c37f1b9105ae06580c90b7a36ca002c005019603248db91dd21ca47640b550e580fa01e403f8ce504eb42bc6cd416b82d646dc06580c9044f16f46d1416b844e439488b819b00ae05ac0009173026e0b3c87a416b844e439488b819b0192030c05e80570c8205ac0b6802501e604dc34887830cd601ac11e8234844f06c403380d9228209d46ad416b8362019c0b5822702d60b1c0b891dd21ca445c0d8819b00ae02c433f868323c61e0c3ba91df0d4e1a4c14a813d23c2356a163c2cf058e36920b5c17123ba066c06580c900ae05ac13a91e3016244fe167913ea3c7439488b81b10336015c33f86830f061dd43538693026e04f407a915b23c314f40e1515b99be45c468142758362032c06480d922b505ae0b8814f0fba06c40cd805701a6477c1478275016219fc3c1866b00d608f41d8816aa3bf034c8ee90e5222e066c06580c300ae023433c86770eea1e143498681027a02c426384cf059e10246db51dd83724732872d117037243941a88dc4a39b032c06485bd1bd943968728005800a032c06485bd1b15439606580c923b243928c8c3511b7943961a6911721ca0d4406580c9018602f46de8433005208ea872c34d232243948e651db86a237228e6c0cb0192030c11d85bd03d635ea872c07f236e445c0d8819b019603242de8dc91ad2368c16790e4a3230324061823d0471445e85190ff9a6e02ae06580c90b79001685180cb019200142de8d36800b06c403380050156089e06c91411ab502ae00280ab036206e40cd80cb0192015c87f82470486356c8e191cd0eb61a543568226a1ff02ac0cd919105a2359a85dc0c9017a1904852822b222e35626b3c05721fe1cbc35e822b000e000c85d4005815606e40cd80c9017a015c3208d6723220b448ed800521fe1cbc35e90a50456445c6cf50ff80ae19cc34b90fea3b7359c8c882d1015606c40cd80c900ae03640698cdf22e246fc6818d5901ea475636b90a4800b359c8c882d10156066c06580c900ae47543ad86850d7608ac00280b123b316f484b51d5815647648ea81b1019603248ad51d98d5a1a546b380ab214617e42f6822506c606c406580c9141a2d3c11383050b7235a28c8c0ab036206e40cd80bd00ae19048b98d5d1b8a0364035866b0cde1e0c3ba86910d5604dc09e80f30a7a46428eac6ad0d2a066c05e80570c8204dc09e80f30a6e46460b681710385359e06480b7047a476418881b10486359c8c891d51af217246bd51d9836208f41218d67019603248c891d51ada0e1c17f85b91af547568da8da123aa17246d151d5a36a032c06485b91b45474e3ad86f4a39f35648da8d549acf02dc06480d901a635546b38cdf056646f62e9830ca32302ac0d881b90336032c0648057239a1d6c34a86ad044e456e6b391bd1ad1089e0cd80bd00ae190409b81c101e6474a055c0cb0192089c1ab80ab048e431e6d28dc70ba616e46e4481f8162431c0e342278362428c02b86411a4a34bc06c82d1044e0ecc8e88247083e0e9440f441fa14606e469a915b03360324058867f0f061b3c17685bf2321089e85191cf19b600bc0dc8d3522b634bc16881b11a4a03640cd80570192475405886810f0a196c33f87830d4e19ac33a814f0fba02f4320806b044e107c0b691d782e2070220fd0a30362349406580bd004e03cc0808433001a33f4699841f02f6023a8e7d0a3037234d48ad8d2f05a206c469280d90336015c06491d5016219fc3c186a70cd645c467e803100d6090c69391cf233d475603e80791a5646fc66d515b88ba117c69984691a6102ae0d880c9017a015c320835722e6) (ReplayFast.packedGroup 6 0x1402080db02a6350c8c6906882a7032c0648153036a16f46f685cb0c8243d406480cb0b7a054c0d98d37037a2efc265853d1bce15c45e041bd833600140de91b721d2172c0a981b3083a032406585bd17661a743ba86931a6e03e402b913f898e04e287ac41d0192032c2de90e4a13737b42678d368b9702ac02080d31a0e172c6f14d07a15e33e22e5c153036a02ac28e8dec84eb367c672851d04e9054e02080d902a635a2113c0570066079c8ca827e82a7010406c80cb0192172c2dc40418196032402085bd20d1010600281bd236e43a40cd80cb0192015c0208227036606d40a991cd01621a043c2869b0b7a368c5d9cd371b9203e41bf815e844f02ac11381bb008200140de91b721d2066c02b841d1a6e372407c837f02be1a743ba869323b646c220ec0ab037a100e8db8da2844f06f406580c902a602ac0de91cd008200148db90e90336015c05886810f0a1b0434d90e90336089c0ae90e51b45089e0cd80b71b4635a46e4909b06fe0a3c0af800704f101066838041036a4702020c1bd0336032c06491dd037601040b585bd1b920dfc69b8d6900ae477a0b5d1b7044d054e89f91b71b2216f46bb4041a1ea02ac6b481bd236e341c6d1816b000a43a405b8057008102be2638402808305d4057815302aa190484a909b19f2108c20e828f05662ecc13e8d7b00821b0c3ba865ca1eb06f48db80ab21ea47966bb8dc8a1eb47740558005037a46dc874819b00ae02c433f86810d061e0c3c287750d4e1b043498d6902a605540b881bb02d600140de91b721d2066c0b9817521ea35e4263854b0aae071a87accfd19b6467c87a51cd819603242de90972399477668391c1815637b428e9094a307457428e8d9e9a0f341c8c15159886a10ba888c7830d4e071a87acd2b19b6349c84c81e723c935e602b81389a0f06f48db80ab1b4602ac834837f000a06f48db90e91a0e066c02b8d7701621a143ad86f50cfe1e0c335816b0192030c8888057047a094c12d90f51af1444611c834d075541a60028d529aef0b3c6d14d6d881e364a683c0ab07e606f48db80050336015c22f8ce11aa6368c6f690af1b9206d40dd8cf906fe35a469b817523bd0b8e263824d81f204e2005c3a120010026167837f0012002c0af842504fd05ae0b580cb019216f46e481bd236e45241268005037a46dc874819b00ae35a48e081b3036a34dc6f6909701621a143ad86f523b60eaa126c24d037a032c06485b9037e0ecc68382e3236e452400290e90336015c32386411b92354c6d191c123022e9c5d682bf04a2428421190af1bc50b8e06580c90b72372417180cb019216e40de91b70c8235b45088da3052235ec12b8dee9adb032c06485b9000a06f48db91c09a0f06f48db80cb019209342dc81bf076600143208baf23823722126c1bf037a46dc06480c30c8e444405585d50766452412682bd03d6095c11a4ce19bb6116c6f1424d8b7e06fc00281bd0c9209346bb8ce1037602240ca8d07052a35b48ac8d2e9adb19048c08d529a0f00140dd81bd236e066c02b8d411b2234ac0ba80f923be0e948cd424d80ae00cc126806b0cde1dd436982ec99c306f48db8005033602dc02b8d77037641a46938d731a7633846838d6d06fe477a834c1bd0192030c2fc85ed03d6095c1ae82329aef35dc12b9068a3b319fc058518186fe2972888c0cb019247642df8005037a46dc874819b00ae45241289110a0d317942fc81eb20d2086a8a4c2c705963642888c0b10cfe1e0c36782ec837b032c06485bd0379440622e845f2201172e06d85cb1ab543fe06480bd0c82078c0f491108613117422f8dbd08d236da0dec1bd0447362c1688dc8837b0c240de81b3044600140cd80c9017a015c3208d8b1aa635a46e48ded212e01ec058867f0f0619ac87f8da3051a07b48de8d7aa21f0c141d950ff800a354c03d819b00ae425c05886810f0a1b0434d80cb016e02f41bf81e904f20a3c84d815d0a3a378c863c46919bf10cc6ed83c10d6b103c6e9467b8782351a184c1bd036603646b44223837606f687f819b0192015c2fc85ed026a19ec8a490c705a20d5c1b182490d6a088c88780d3037a06d418490bb19be1ae48df87751ab242b637991e2837b0d5c1688135000a066c0648057037a46046d88cf5237e46c48568d9ea30303e41ab82d10196032405e80570c8247741bf91810456078c2de828d1b4546060cd86bd0e5e1a5c09f853d0a8247840e68b7ea21f0d5c12482d10336359a111c67b2292431c09a85f90bda0d8c111430986ae092435a81b507660c22111c05705a20d5c12480db01561ad403d80050336032405e910f23ba190411191c1051e0a2235ac2d1000a032c06480bd22ea1ad43c186cf1aa616e42df91811a86036c1765181819603242dc80050b923542863d149049200146a290c7229144461468d58a18f0d4c863476b8f161dac2f050c7a302066c02b91110196032416490c6a21f015c0cd910f2175473e06d8d66a34302348d086bc861301ec1ab82d1033602dc0648057036a46c434a875b0d761b1485d823d048e090c6ad91cf061207a41bf91e5851e09e28eec641117d452633d8d57036a36248a480c9026a36042fc85ed06c6001469e807b0336032c05e80570c82362c2dc85bf23ba35f4146828900520a3c2198d870a3a478417f8d7f01b6))) (q (q (ReplayFast.packedGroup 6 0x46348f280b100c60b8c0028641222e162e1bf8823233503ee07d846708ca37b207dc009236e119c8f28dc900f6015c05886810f0a1b0434d82e30c82445c1bf8bc5081e057c0ae864f1ba6001c07e80fb1956402c13c8de30742168480041a9834e06a46e2424d859a4292004c009049a41a46e4424d8012119c6e44009800a069c00484590b1615448348557239609348098691222235a26e5c459000a1544670900b0aca372c2098dd6a3971164002855107e6338418ed00b0639162e8e5845920d100260d3807b00ae00242329069044602c434187750d2600142a891e7049900268f790691b16069c03d805723de41a411180b10b160fcc0d3807b00ae02c434087850e0e1b0434d82e30c82445c84a80f106fe07a400484271046057413c8435011605c414780a119f1162e1118ddb0d021e14360869b034e0b8c03d86411bda32ac88b837f03d205740af82791786193c07e80fb0742162c80051ef88ce088c8f751f188c6376a8f7cd8b034e01ec02b80b10d021e14360869b05c619046f68cab222e11846f1837f001707a45e2815d02be09e42d0864f01fa03ec00551eb8dfa1e143835167810a0b4c067442f810e10ba6afc0ed03b110f6263840685c710f41718d5f01b233ba6afcd5f23d60b8c8ca8dc89abf0b8c6e4843d05c647ac00285550aa241a46af8557098e01ec6c08db71b4a33bc23491070082459c0ce8dbd1a5e36448f7842301f207a46bc86910d2a1e0c3ad86a70d8a070c0aa827ea3df357c21e800523d6155426382e300f6015c6db91071a5e03e40d291ed816243b409c4d5f887a00148f5855105c610442b28dc29a0f06746ae4cefa02635725a3c08708650b8e21e82e301b2036c5a391eb20d2404c6b44b47a026356a20ecda31a0e33e2171c41d06fe0b8c5a3843d08d611a4138814f0c92191c32091ed20d236a46778089052a404c15f8d5f032a05d44b351ed883642526eac08708d610cc1e08005063a15426e7c411081e373a18ec411081e15946e742e3834e10f4002805705c611642aa8551098e155c405831d1baa441c69980f902721a443c186a72026071c6b0431d883a0b8c1bf84230639202e00284590aa2116c6ee42e3968e1074167807b034e015c05886830eea1a4c21e800523da1554263824d232a0b8c4058de91baa441c699424d800a47b42aa84c700ae09348f7480b887a00148f685510aaa131c20e82cf00f6069c02b80b10d061dd434986810f0a1b041bf864105c607a413f84211bd247bc40585b3202611ec1d98ba090170b5c40551ef9bb6441c69b4de9834e01ec6f4480ba3da00142fc85ed0c8216f46ed8065220e477c1b18d3706ae202a8f6c46f08e6376a6eec4110aca37728f5c46508792d1e5a3843d000a47b406682dd23ce15425a3d1eb168d37961a790a4968f1074138843d000a11945a3855105be10442d985650b8e37928f6cb47087947ae21e800508ca47a65a3855105ae479e2b284111bcd2d1e00284650aa210442de85651bcd107621e8b4708d6021c21983c108d2460c20e86b4a30711ac20d915d000a1544208918285c7001402b8d83220e11bc69482e30aa904f602b91d1027a34b28efc46f233703c40674b47887a431c00285f90bda19046d18de3010a46746c591df19c2108c88383631a6e404c07c83571ad22d1c0aa919aa3bf368c042919d1b16088c0d3807b000a477c6ed910708de34dc2aa80f906ae131c8a351df800a10446f384650aca154288bc6830eea1ae46d18085233a362c111800500ae190488b82d304860794146822b003600941a68357028a34da863c473218e465616e85bca18f001423981a7218e47048ca91cd220e01046be8d8d1a56477612391db86ae359a8e6d15902a636528acc45b22b1470616582d11afd46560028473232a46fc0208d94a37f11cc2aa84c7034e01ec88380411afa37a46955195800a11cc2a884110b7a0b6c8c1c5651b3945660a98d9aa18f11cc834c2d70b7937a607c8357228d1116147821c887b10f42228dec9a0f0b4c8df4cdf84fe001c0ac444599be10f46f484451b9206a403d90c705aa41a486382d51a0d431e8e091831a0f425c1678057016219fc3c186751b66021c683829508c245648ca4445887a37a42228087019a431a222c43d088a37222e5c0870b95111621e8de919be06a403d837f088a47060698d06888b362c0f482cf08d2021c84b805701621a043c286c104f2460c6d986b5052a0f0467c84450861460e04380050b97118407885cb086535b6230843299bf35b40668cdea0d342bc87a4cdf887a37a4234808719bd1ad635a8dda9adb37a48e09069236e460c8058d6ca383021c002864101a2034c13a828d003643da834c43d044637a484b81a900f6015c058867f0f0619d48345195805e0242834c08700f619046d18289051a0a3c01481ed086235ec21a84430066024467c4de9887a14746f14dd9869e361a6e8d14b0d8510f621e84670b66171c6f4443da312033405f851d20d211a4217843d0b66171c6ec840f1ba143d606d80d319d141a606685b30b8e3782265c641010a0a3400d84ca99e333c415f8bc1852a4602265c6470c820214144828d019e07b42654bbf8b7e0bb22e5c01d019d132e07282c2883b19040dec08505b60a34014846d0865054e233804185b616f2002c0c90196) (ReplayFast.packedGroup 6 0x91c20291db1a61002e0628dab1b524744696800b00fe02bc8a344dba3ba34c2265d1c1001200146a18d4d1a9234f406d8247099615542718d230356476a265c00900fe350c06d80691a9e44042c543098a364002171c467232a119c1f982e3214610cc062831d238216f416d83091b56361c8ee8d328867002400285ed0bee06ac0d080691a4a15542a884278ace13aa18ec00501b2036c88490f486130eec22d807f23821904041800502de03cc8518057016219fc34086830f061e143ba866b0cb61a4c35c8309063a1076694914502710c763208083000a05bc08080f32146015c0f4800d0062343c67e824706ae4292184c641010600140b781011b1a343486c8d7c85c7119c0048d510b8e16ca163c2c722923632062d18f018a372209ecd6d1b7903168c78005027a0b8c16a80c504f10b8e171918f027a001432082790106057e0b78019004e10146ed4153801201a43208083000a05bc07990a300ae368c6f6815f00fa425c34a875b0d0a054c05842e3827a00148f4813d0012001417180870866009c1e090871a8d0b8e8c783f3044604f40028ce104f203141698da300fa1904041800502de03cc851800900d234dc84d8d8b06ae054c8a340c58c921904062413d85c60334063918f04f2428c32080c1000a04f2171c465019a00142e5800900d2463c11180cd018200143208279214605bc01280f3051a02b40a9c0d901a6054a13cc0091aa504f60b78025027902b622c8057015a01f405886830eea1a4c0afc0571a6e057c6c540ad88b203340608057015a35f4695807f06ae02c48769154835306ac69b415f86ae04da0a9cd6921b633e209ec5f90bda0d7411d40c5810643140b780190202033c07180ed033102b600480050c8235346cd910b02dd01a60d581af1a6a428c6a740098012036c0628db3018a372409e837f05c60314056864100d2284c12d8dee815b03146e482e3027a0dfc06286410bf217b40568d8a827b002406d80c51b660024069841d018b119c834800901b60b8c6d2831d000a119c834800901b603146d2837f0c820b8c06890f50102208406782dd235501a60348008815b0d6c1a78b44801736ac22e8db08013002c00482e30c82057c0569097027a0dfc6f6901307662e9a09ecdc9015b04f40d4800b015a1164002805704f2109c1848d811b8a36dc123855509c6131c69780f91af21a443c1866b00d600d40a9442785c600241dcd1ab063b0ebc8f042798352057c0058459000a116c22f82791b8a36f418e855084f3002c22f845b00120b8c1bf82791baa202a13cc2710c8e19046ef90af057e33d414a8a608353002c22c91950012369400582e3000a17e42f681a91b52441422e8db12026441c1d9836323c106a6005800908b6117c6d58dd51b61057e005800905c6057c84b85f90bda37246d18ded010a467480983b306b647820afc00b008236440af915d083611748638d9e82bf117c8ac91831b3d010622c8040818b363416d84ca80170ee46e48427077206a403d80570016002406291b7229202c434087850d821a6c171864106fe208c0af815d000e03dc0b88279051e0a541488d2119f235ec0288bbe884f0ee420180c48773031409ec2dd231103160d4800b00f6015c3d0822301621a0434187850eea1a6c35c80c5027a37220a9d0191b6904f61118d8b035201ec171837f02be03cc3208821000a015c12390a5069a05145d940c582a606a403d80570f42088c05886850eb61cb434087850e0e00241718005018a36dc6eb8d9100ca11a42658dbd017240646da83b9084e104c21a84091b86121426384db0aae151c6e240c58f42362c0a981a90f42088c35a813d018a03346ed90191ba6104c2048cab1bcd1ad63d08da2827b021400586410279054e0d4807b00ae1e8411180b10d021e14360869b00160fcc0a990e505c601ec320882302be057400380f702e209e469086b5051e0a540298cf9177f039404d41538f42362c00487a1035201ec02b8223016219fc3c186cf001600141238d071b46132c05c8bbf05c60fcc03d805701621a043c287070d6a402c6f183bb02a5341e3d081a90446002c32080c1019a368c09ec13d05111e860d4800908ce1e841638d070b66369e2e38dc69a0f01ec02b80b10d021e14360869b08ce002c171864106fe208c0af815d000e05c413c828f052a0a44683858b80ae02c433f87830d9e162a3d0c4670f4201046c847a18352119c005807b00ae0b2c058867f0f061b3c02087a11af935ae23385b29a0f338c8988d6a8f43119c2c5c2470f41054e2138435090d04f6147858a801700246d98467232a00242338da5034e32a4171807b00ae19048e08d7f01621a0434187850eea1a6c360869302a636a48828041027a36348dc800b1b61054e0048da5034e0b8c03d81532372057c0ae8411081e03cc07b81711b5e369c6878053097204aa655c4c709c237a469b458b80f605ae02b8247214104f6002855509c6131c09e40fb9b62133c6964009800a002403182d501f611642c5816b0b7a372484b82e3000a19046f6837f1b96208c8ef458b88b20b541f985cb20d2338207dc0fb0353069c6839013035103ee07d800905aa46dc03182e3000a32ac2de8dc91b4619042c54dd788c636da655c46723e103ee00482d501f646346e4807b00ae00248db82d501f6)) (q (ReplayFast.packedGroup 6 0xabc6b4828f0bf217b41b191e12382069c03d86b501ba43842118d8b1af6016c11f90a0863b17e42f68363076647046d98d6923c2069c03d80dd21c2108c69b805901621a143ad86f5034e362c6d1835723c504f60e2813d1bc505ae18e804301be107209ec0c5076607140b58db3087a11948e08649032a09d406685510aae35a40d3807b01ba04f467181750fce172a09ec1a700f6016c09e85ca887b03140e2843d08cb45e40344309861237b221ec3b30c92065421e83091ac910f66f684db19f109d604286470c824344144416b818a071416f827500d2017c21e808101be05aa21ec0c5038a0ecc6d986470c820afc6d1843d04ea03141d991c108ca15442ab867a84eb031413a41c5818a191c32081c5010a0b6c144828d003607b4161869501c245a40e282db0b151a5606281c505b6162c34a46b580360054002806f197d1a56323808505b61904144828d03da0b0c00d828f008247040d3807b0d6a1a540028cbb2282454402d90a08d6b001465f869581be45a20e2c0ab0389162e06585bc887b2f04671427584ea10f20e2c0c50bf217b432081c51b360dfc1ad83af1bb22d0a20ec005205a332218ecd9b1b56191c3208cf0838b03140e29013083a162c18e800920260314002901d07710c761bf80c52382069c03d86470c820afc18e829501ae29843fe8a690a3a108c6c480b103d2471a2c5d0130b151076809841c838b119c06291c1034e01ec002864107661a5465d8d7d1afe355c02f80eb06fe037440e8bad174e108c28e80b11b1219fc2a887830aae1a9c0e2817302ea342c671804b00dd1a56062805b04ea47041d984670aa2155c33d869506fe0ee42338641175a10845d0847b0b651a5623385510aca155c1d991c10c8236346ac8d9d01ba0ee434a8bad0842108c5d091bf089e36542068d928d2b069c03d85f90bda05540e286ad0eb61a140588423239a45dc88383628cf7016c3248647057e065433d86950d6a19048c0913d008e403a35ac0050c822f04656469586fe19046ad8ce902ea268a33dc1a700f636346728d5902ea035c2e5c1c5138626ec356842322f9151e34280b084eb016c06283b32382069c03d86410a8e09d41bf858b077214746b280dd175a108c05886850eb61bd4219458b861236c213ac08904ea0ee22a3c6490c8e190415f81950a8e0dfc2c585cb0a3a2f0467a45cb8c822e9a2c5c6411ab633a46d881750a3a26aa2a3cce51ab2367c26dc1750a3a26ea265c0050c8232f480e837f174d10f61848d8888670d3c8f1441d8612367a18eccf5061314741dc42e382e2056213cc01500e1088e02d91c8835303c423180ce82d711940674091a24a02420afc34f06a234a20a9c64f06ea0df4184413d82ea33e2062d18f00d237bc056c2650ba61662034c00519a5002e88f90308013010c817400580120014320800b1a8a020c0b78027027a002400588031a8a1904041800502de03cc00c8025018a0c748b9807f00d236048db82c71b920b7405780ad035a371407dc473232902b602b80ad016102be22c9194815b015c33f86830f061dd4335869321be01aa034c0090016200c03481ad033e33bc6e24069818a002c6d28009100635143208083000a05bc0808d13063a436433587830d2219fc164807f01e6015c058813908b2117426385551b89002e0058069015e106c0569094815f11b48ca4069801611a40048005015e01a42358555168e10cc1e090a309ba373c6a440af818a470400584690836002405791051a92360c06d90a309b502be00580ad810e001432080ad02de009c6b640ad8012118433d8b468017002c13c90a30352002c07d9095001602b48db82790c82020c002816f01e6009c062831d214600243ee8d7701f6015c03f80af016211742118ded20260ecc47940af9a6e1a0c3ba869300c6015c6ed843d027102b6005800904f2428c057800b0446031407d82790106428c18e8641000a05bc01280f3015a1904041800502bd03ee00580c501f646dc13c90a3063a06a413c80051aee0fcc670815302d63774808416b8c82020c002816f01e6428c6bb805700fe34dc05886830eea1a4c232913f0aa9054e13c8641010600140b780f321460fcc670805702a601fc05886830eea1a4c69b909b0271054e02b8d9b1a66377c03e84cf23d903ee1f9800b001209e485180fb00d2119421940fb818a002c11182790c82020c002816f01e600942f690a3063a0fcc2fb80ad01f615548af855081f7002c11180c504f2020c851831d0c8200140b7802501e602b41f98ce100ae0b8c05886830eea1a4c20e800b018a088c13c90a305c61904041800502de03cc18e83f319c2054c07d8387051e05aa171c07f1bc503ee6d591d11a5a03ec03f914682a7054c13c40ad8c82033414680ac8017119c8ca82e308ce031400484cb2146002c057c1ab034201a48098d248017031423382e30996020c8518005063a19040b785bd05b603cc8e080570016155426380af1afa34a46c3807d02721a543ad86850a8e02c2057c467000a031417184cb0106428c18e864102de006401391c1015e10146d445478bf217b41b180c500121f7421191e120260eca005c0c508ce0b8c2658083000a19040b78019004e002c2028d828017031423382e30996020c8518005063a19040b7801901e6009c8e0800b015f) (q (ReplayFast.packedGroup 6 0x8f409b807f0106190407d815f238205ac03781fd02a603240cd81b904f20bac20180f5219e0aba07ac19b1aae340c85d80f50dad0abe32080dd214202c45a1868304ee1dd46868693055d100e00486490c8e45c41bec41d08ad0bae8f086411952470c6d885a10a362d0c1ba837d0c9e400213cd0a31a4a34b406e841e82a7428c0a7882502d609e404186490bca17e432090c502de00940808199068e0264110413b86a6091450440718012002c09b800904f2017c09d80b700e104ee004827900be020c3248641218a05bc080908d033104de2fc85ed21460d741d78083000a330465f8cb302a60b2c1a88137141246741228cba80df0ecc85180fb0bf217b41b1815300fe08f40a7813b23824784211842508420d140d5843d019202dc1758d5b1aae35541ab90ff21761af439786870cbe02c406b915b01ea01ba175c1ab2382428c07d827522e2100c06e80b1214219fc147878322421a9c8eb427585d609d4232913d214111966748d711b1a0a6401c8090887b428c07d91c1068a020c320816f01e6040421e8d571aaa340c1ab81e5007a08ac00691930d7910f6320808302de040486281710356470485180fb2196100e07d8d7f1a1e35c48e881e5217e0aba1a2d0a31a4a34b469381a101ba42841478291070e34aa0a9c07f047a053c09d90a3010600142fc85ed198232fc6598139059601640d583b3228204dc1c3919d051e0d8c850842323c104e603f81b1218a060c0b890db2146001465f8cb322a632b465882cb00b206ac01b8139011a19dc3c28681016211748098ccc827300141478295070e32f2055c05d1a6202ac69b413780fe428c0028cbf228232cc65b80590356054c65880f5068a06e4666845d016219fc34187830eea1a9c34981c7026e04e41a6853723c10d1600290a31966016403f90c502e2070435586ad0eea1d6c3498685027202c4263845908ba15546664153800a32f465f8ca50c8e19048b88101195a0afc843829514f629d40dc8a5d0b42054c66642af81ea04da037c03d0019002e00482af0362020c320816f0016004c00c80ed00dd08c611891e082d705ac8f042af8012002c074902d04f3011404186490c82461a12ccb4304ee29320b5c42102d60d445a4423188422d220e2c047204d05ae694834f169103ee02c805b1a51002e0028cd305ae00142da85c919a1002600285e50bf2191c320800b236e00241188ca71a8a353465a8d411aa6168416e80ab1a92116c0e28d4301f605ac12a9013075e34ec15e83451a9e0a4453a8a390c9e146c52e8319072e40020b5cd43000a32d46a280630bf217b41d782591a460d741a88233141207ac1258d3a81f7350c0558d4900ba35148db8d41059e001465a90e91a72068406e80fb047a09548bd90a081f746dc6a28d39034235041678d4301ba001465a916f1a8602ac6a4805d05ba46dc6a090e91a760a448b04009801600241578009001603ec0b580051982018c2fc85ed075e09641ae8dc9000a3304073806305ba09e4119416b800a05ac6604009838a00241bf83af0c82235a12cd03122364222004c00b236e071416381a701f643a40028647197a36346cd8259047a09541d782bd0012339489e80d714f629d43ff84232141096600591b71b4607140058063236e03ec1d78005197a17e42f682dd04b2005488d823320620d7212cc005236e32f407390ee82d7096416a806302d6005411a43098366033a0b5c25901da43ba07dc00b01f605ac6e442af800a330412e8dc682d70b742338da70b7103ee0e283b3001646dc00280fb02d6332207dc00b038a0ecc07d830908060dfc15780eb00c601ba1dcc1eb04390c2600581c5076603ec8db806305ba119c2dc85c71b420dfc157900c85d7037406a8ce8855f19243238641008a010c88d804919b2115c4d589b10842269207dd1b7099603ec03441c58016463c03480e904b20b5409ec06304f208d2062c00519a102ae2389194801702ac80980ab027a03146a78005196a039c69e8d450bf217b42fb83af06b60ee41a785410a762d345a88571001613a2055c13d1a9a03146a291c11a860ecc69c81c51aa6351469e82310bf217b4157845b084635248f083630156441a157c07f055e03740d0805b01621a143ad86f50cfe1e0c367864105da0bac14783091a8202147ff43098462190413b83ab04522eaa0e2c0c5027a350c69c80dd1a8a06841d98d3d00b6353403f91c10bf217b46a79101016219fc34187830eea1b3c35c835b22d60d3c176880f22ea16fc06685b31aa504f60628005027a33046de8309087a06d40e2443d800a330407385e50bf2371428e8dc7204a440c6b983451a260cf4458441d8092403a184c13d018a36f41848dc8863b188480043099b4a357406e819d07663604164805b00f6091420e8dc5087a02c422d8db7000a330407584730592016c05583090b7e0c7221ec0dd059219fc3c186cf055e0bb220ec07b0c82117428e90a110562e9c601828f04ee3ffc6c8431d81ba06740028cc10aa215548838557098e34bc07c81390d221e0c35386cf03860ba40b88175051e4484676430988e616ca157c4730ca907161d780e700be44740eb413d827a404c0e242898a3e40020e2c1c51bc607140628308827b07146f1813d016e032405e80c507660714320843d03760c74144828d04ea) (ReplayFast.packedGroup 6 0x1bc1ca82e2883f09fc361877508790b8e20f82e289b7068406d81e900fa0b2c04090d90cd619bc3c187750d7e1aac13d81c1051e0a440b891311e310b8e03e82cb00c2386478f8f3f01b6069c1bf84cb1d8203fc0a280b703763e1426d87850d361b0413f816b000e0b8a26dc0570d021aa4058853f038d132e0b9843385d207021cac23100de0e542194473859610f635c805b069e02ac852440581b643621cac1e9036601f41658061028a052c0128013004e03cc08480ff072a10f46a58e071d5a036c123803108e6101413d8347051e0a441108f1888e706bc79a84e309ba3cc42088f3288cb114c810440583d2016c03e86c30d821dd43c2865d0d721a04006911501620fd422c84051e6110f6070808106fe04ec0b8809d013607642d7852b0c9a18443078d1910ca2b8a219c23100de386478f81b300c2051407f8ec104a200c4079801306fe069c06d80571b0a01f4211817102b21a743ba866f00d5108e0708081013a026c7fa81d8846308c479484231ed9109603081b30289108e7c582af85a201ec0f4837f04fe1b043c286f1034e10ca118c06f055e08c420fc3ad069e2302205c5af0579100e06b829502ea0e1a1fdc0f301fe04ec1d4c3a902ea05cc72e43a99cf605dc75b438780fa0dfc13f86c70e5e19f409d800101190d16165834486fb1b0c3ba86b900b60b2c6f2434581ba0b92175c34f015d04ee03e81a706fe04ec0ac42af85963dac78f807d034e0dfc1188f3f01ba448c741829502ea09f4363872f0cfa1a8415742e980fa1ab4354875b0f0a1b1434d8cde84f343ec360423180c206cc0a28013046109668d2827c84630184819406f80de08c47b98fa51f1e3bf479580f9034a0b2402d8353048a4752118c2311e523db47c58efb00f60dfc16881e904fe1b0c3ba869301f508c6165917904f208c47938ef91d0e01ec0d380f906ae035c12c8f59058e3d0c0ba81a701f645fc0e042c7808e40ba12cc0d700b6017c0f2823f007208ac35e872f0d0e197c34b80b1001a04fc1db83fb098e40247cc4231859601f40f4823104b23b7a157c08d00020562118c1e900fa016c1658357055e0d5c0f4807d00b60b2c1bf823104fd0abe739829504f608c611886c284f30b2c7b58f1f1dde3a0c03e81a706fe03e414a827d0d8e1cbc350815902ea05dc79f8275a2063b02118c7750d7208c212cc37f04fe1b0c3ba86b900b60b2c0388231848a429207dc1a700b60d5c8d8406f80de03ec79541ab81b6066c13d86c10f0a1a0435486d10162070c17484590aae16fc245419b81b601ac01a8fad01020a3c227809e82df00a4110406f80de3db47b58e191e3e3bbc038815282d701f4040827f04fa079c147912f1ea5054e0d38057059646c43498775215901be03882d102a6381c7948edf01b6091c037415385a201ec0d3815306fe07a413f86c10f0a1bc48f1415382a63e2a0afc0650815054e16881a71df2387c12391ce827709fc09cd0eb0d3d04de0778486815f0b4402d81a723c602bc85240ab848a02aa07dcf731f4a38a477e82c901b6091c07ac1a506a6359a057c6b90eea1bca055c2491c4101c61a783511ddd01be0d58d66808314f454c400b8f061a62004c0050bf217b432386410012053c851800b075e0d74412806f199234cc8c8805f168601048db8d9b04ee293415f82bd0086037c86b40418bf217b400490a306ba002c1d7864100de34cc8c88dab1b7a06ac0028cc90106361c8b6813b008235840d890c502de060c0798d1b0dbe35d41318de0808301bc0058dab22da361c1d785f90bda0024851835d1a6646446de8641168620340d580590596053c41280dd00e2366c1c3828f21e201046f14071a14a09dc824406f801217e42f690a306ba020c320806f036205bc012801900e202ac6e482dd047502ae004806f0362436c0388ced218a060c6898037029e200c02c800b1b4a00146608641010605bc012817100fe36041a98245015602bc6c883872352098c6e340af8592035c8528295234102ae0388009000a3304320808300de06c407a407180de00240d890c50306436c0a785f90bda428c1ae882500160ebc323813923c2108c2108071236e0b1c15f80ab015e03ec12a913d06a2293207dc009001601bc0d881390c82020c07ac16f00264052057c009001601bc0d880710272039c320808302de00646d982dd22d102ae32391b7057e01fc3208d2d19fa336c695803701ae0a540558a5d07520242038c009029e17e42f690a306ba209400583af00de04e40d890db0c92191c0af837d046101be03f8009029e17e42f690a306ba002c1d7813700e208f403788031aba369402c819f01ea36048db8255058e36446b982911b9202bc87840f5829e200c0cf805900fe2094320835305922d3c5a1842321e20a3c13b83871b2101be038823d0012002c09b807f029e17e42f690a306ba20941d7864723c2108c210806f236e095416382bd01ea03ec84380c902a605ac6aa8d5906a20a44526416b83560164163814f0bf217b4851835d104a0ebc13a917102d5054e3208d8d06a2096207dc1ab058e053c2fc85ed21460d7441283af01e604040a9816b1aaa03ec681416b835601641a882ae82a706ac6b88d0f01f70d4436f40f580fe428c055834480df00240a785f90bda428c1ae882500160ebc8f0842300e2))))) (q (q (q (ReplayFast.packedGroup 6 0x6847568edf23ae132e07f90990757172c1b0c1470c5a0d6a055c1e905920d340558e29048e093435b90ab225a19cc13d828f0dca101476340ab869a02ac0f482c9049a1adc855912d0ce609fc13d837f051e381c37284051d590d6607b813a82df0d642f9836082a70024037834d1e3e3dcc7b58f6d06fe0b3c0a98e83052a09f436291d30ced054e78f8f73034e3dac167837f1eda0024037834d010245e470c80db02a63bbc03086f71e7e0eac26586f30de23b04365912d009603fc13f827d03c6079c147802b1ea605bc198825106d91bde78f81a706fe1bec37b81891d811bde78f837f034e1bec0b882cf01ee1bda37dc0e1059e05ac37cc6c523a60eaa0cdc0570335132e0ce84ca870f0b3c1c3416f802e05ba03cc07921f9024603c80908deb0114816422780fa089a09dc2cf02751bb6028904a8dc72fd45fe41a980ca06a2370c19f2369161e002901c80d7015c03544b38c0e161a0acc07b02b108ae02d822a84f701f413d415b80f6056a046c07901190ffe02e83fe82bb01ec0ae422d80b608b2117c05b045d04fe02c813e811f01e404743418c160d02257c609095d12c630484b2895b182425844298c1212b213fc07d04fd01fe03f842889571824255427d80fa09f22c4c6070b11160e30385828b0b181c2c2406d80c201b236fc77d0ed91b763be874c8daf1df438f46d58efa1c02368c77d0e811b363c58708801b1dd400646cb8eea1b82358c7750d611a363ba868c8d8f1e0c8ec46598f061962360c6f90dd91afe37c86dc8d7b1be436646a58df21a9235cc73b0e711ad639d872a8d671cec39046af8e761c5a356c73b0e191aa639d87048d471cec35143bd8eca0ef234fc7650ead1a6e3b2874e8d331d9438546978eca1c0a34ac7650e8519763cb865c8d271e5c3a846918f2e1d22345c72f0d651a1e3ad86e28d0b1d6c356465b8f0a196a341c7850d5d19163c986448d031e44322467f8f1e19122f0c7730bc119f63b885e08cf71dbc2f0465d8ed217821dec6fb0779003632e800c8cb7196c00646598cb20032201c0d900ae100a33bc37f034e0b3c1d5424d80b60932337c0f900b24372171c19d05c5197e06f86558086434a31ec063231518ee298906c8c7318a431d45e5810a41622e5c051209d1726075901681470204051409f8102027a1a4c611069108ce03182328863021c218423b80c608ea11bc063046d08d603182348473018c11c428d810a0a32142c08505090a1e042828685170214145438f8c820e3a25fc60f097d05160308144829701840a5414d80c2053203ac05f00e90276040809c8137020404d40a1810202820a4c0610291051e0308146898b183c26244c18c1e130225ec60f0979130e30784c2868f18441a3434b8c220d2a2dac60d0c7116ce306863c872319041c8438d8c820e320b4c08302d1059e041816682db020c0b6440780ca101a204c0650811168620d80088b17184481f455980c63f9a2a8c0051999147e0028cca89c3001466444dd800a3312239c0051985108e0028cba883f001465c437d800a32da13cc005196108c60028cac838f001465a41ab800a330209bc189084502c6229864c80df01bc09b8f731f4a3cac7c782c900f607a40e38f4501ba02c47458295048a06aa058cfa5038e3d14795819d1f1e01ec8918e2904b202c476341aba08e09ea058c0ff0096091c06e81e90592016c0308145029202dc0dd8fbd04f20a3c84c817101ba06ac335866f0f061dd433f86ab0162070c22f8559046109e60f482c900b609ec36087850d0202c422f8fb5203213847d684131f7509660ce84dc84633eec2708fb4838f3e3c0f48f2b00f63e9416484e31d8e071c74580d7052a00dc0bb91a6838f138c7638f2b038e38a40188fa501b603dc0d98f8f03d201ec1648dbb00c205140128013084605c486c866b0cda1e0c3c286bf0d1609ec08a828f05220cc41108f5c838f0384889413780de08c40e3841f059604dc12c8f1f1c0e39cc7938f17048e01e414a81e904f609e41a24259834e096402d837d1c3e3a1c7a180db048e00bc0ba8403a29a01aa1bec07b05960dfc0f4827f0806091c1be4403859638242018df284b301ec1658f6b1c323cfc741837f01b605d4017829504b104de2398f271d0e138c76281771ed6387c12380db00b6069c03d803105964364335866d0cde1e0c3c287750cfe19dc36980b1011e0bb421a84590b7e04da239c4e3059601f42398ead1e3e381c73981e9052a09ec36187750cde1012239c07d09c60b2c0d3837f0a3e07a413f86c30eea11ca29fcdf902ee37ca28fc07d1d063b0414a80f702ee09f409c815889c706cc21ec0612181071e11881c7083f3ca47b683719f1601ec1bf82d103d2107a171c07b01ee05cc0ac41c7846201bc1718f271ed6387c03d81a700b6091c1b88f4309ba3b1407f804b00c205140a481bb1f3a032c05b80db0596138c0e38559087a3e6a271c0db05961aac35687750eb619bc36a806b05da00d42df8f97089e121a26ec0db02e6453486c4371836636647b58061028a004c21181b300c2051407f8ec5031a042c009814b01c2091c06d805b034e01ec6cc82cb087a3e6c25f90d90ce20d3c3ad88c1118a1b8c0e983710a02232a21ec0db0102138426e8f991f3a117c850828f013e103c2278f96872b1d9436542e38462) (ReplayFast.packedGroup 6 0x151c745837f034e09fc361912d21e646ec07d84591cd206cc06783910f6d151e16681e9233e458c147827b0d8643cc8ab84332062111407d80711dd6090412644458cde3bf2219c2f90cbd09d60b8827484fb1bd41d4419d834e06747a2427580de0b5c71e806f05ae3a548b1804305de434a139ce8b047f0dfc0d3834f047d089e2e8864c80f715a40ef403384e638640198e8301a63dac78f8f73059e0dfc13a807b08663cfa03dc2731c323dac7b982cf00663a0c069827507863d4c0178f1f044e000411e8675011e0234147827d1d8210d40d3805700f6361c6c2806f088a11642a3816ba3a605aa222c0ed090a121c2e8902084fb089c34480f7026e045408b81e306620f6c10c80551efd09d678f8f6b04e638640198e8301a600bc13a806b049e3d4c78f8e8302ee3b04028823d02ea3cfc7b58f7306fe0b3c0b586f1225a09fc13e81e3088909d60ba8f3f02ee3b047b9866b0dde05aa0eec56903b905ae33b834d09c601c2019cf1f1ed600cc79f8f7302d609cc70c80d90755079e2e9848a806705ac019823d00de09cc70c8f6b1e3e19540c48ec100623dcc07b822702761a240f181e7022a3d4c198827482d700cc03782731c3205c40b5465584e63864019806f02d7467c1278f52806701bc1398e191e3e3dac0198f3f01b205ac0008f7285bf14bc3264001844e19ac0358001000604ea113c37f059e002c8a78227000e09fa0b5c0d901c605c40b9919f1d823d4c025809b051e0f141678f72806701bc1398f6b1e3e05ac7b98e190066062476080f7006204ec11381e303ce1a747a9868d009a0acc08a8331043209847c34275809a0acc10c422786fe069c0ac416b80de09cc7b58f1f02e23dcc019ce19233e3d4c0718d871b0a0b3c1bf80331d821b94025818f056e1932019c16b0d861ac401981e701ee0cf4055822704120a3c1ea809b009e3dfa139cf6b04e609d47418f1f05be3cfc0ba80d51ee60eae167837f08650b7e741823d1ed601dc7608f7302ee00dc07b82cf06fe069c09b815903c6079c34e86a11ea61a348e28047022a09f419882de84eb09cc11e806f01d21952139cf6b04ea0eac0378f3f1d06035478f817501d207147a983c304e61bd476043ab875601ba139c1e701ee00f419e87170d121a3c005868b05c609cc103472b825604cc081904c88670674219472181d240b238fc0370e3d0eae07490b084eb3dac78f806f1ee60eac7418275038a3d4a13ac1e7026e09d21d5cf6b1e3e3dcc1bf806f038a197c7a983ab1d821b940c482f920620e440b78071117d0eae0f382cf01ee00f409d83ab01550fae02a83ea8e3f0a640554717807a0cf408a4683853e0fba32dc01320590f663348382877b0ef433d411980f6016c016804b009a013c0358ec51eb23e5c33680f703ca0cf485a86830cb604641ec82088cf3023408a868d0cf11c3607f814502520d34198870b8cc20932384c6870d7519be1a9866e87870a641e147078b7e1662382c52f097d1c0e23184848e031734326418f81ca063c228809c8df700a41f646f983de087237bc60d0c99178636085e08273056409c827e8de7009411046e183de0882367c4710a9d1b2e0cd86c28d67114c04f46618d761a1c1b645cb89b639a22a1ce0109b70d4c12690bd0cdd132e359867c88cb1c8c29c8520880b06740b9803108050f160f3803304f6374403543c38072079c04691a304f50eae147817122c50b2602390d2857303bc0ec429f878a0f0c3004259857219320a9c06b217219ba055c1e7067a09ec10386b10d8501be004806f069a054c0558fa51e523e2c167837f034e07a411fc6f904fd08be3ca8650826f05dc1ac40ab8156054c11781371e4e3e3c7438f43034e05d41d68245047e387c0178402847f3a1c7a18f2702ea08fc7ac824510e6098c7cf423f859208fc06b8039053e01e2117c153048a00240378153026e3c9c0558e8701ae0d3412c8e1f005e08bc855867300d50bb60778484845f3e3c743816f1c3e00bc0d980d705920d34115822f03c6001c0f28f5906e201e414782ed1d8a03fc02881470c5a0d6c1a1822085db035c0d3807b0592016c176909f08090dc60d9817102ee3b1407f83aa85db00bc06b82c9034e01ac3358673001619840ad82ed0c3a150c82b425981ce09647ac8345808e40b212cc0d70592079414f9049045504de0a982c901560024037834d03d204dc739829504b209ea09bc1e9059204dc12cc6c322ae0914115419ba2ae093209bc27f04f60dfc14a8e8a8157054c8bc80ab1f4a0dc479440aba2f2054c004806f01563c9c7c78e1f034e04dc7a182591d8a0d343708ef91f1e036c12382c9033608ac00181e5080601ac7ac81710ce6132c330828f0689066e1a686e11df23e3c06d82470d7642ac86a86850ce61b3c0e091bd068a05c47ac828f099504de0b781b300c23664004813703363b1216fc28f0431066e07080db1f1e069c03d82c90102016c00484050cd61b1c22c80cf05be11640708d991f3e171c2458465090d04de02581368157054c1649179001201bc1a681e90156136c7148f2b1e8a091c12c824d1d8e1adc855912d0ce609ec02580e50335136e0f482c9069a136c1238e0706fe19dc13f912d0de1136e0f482c9069a093435b86bb225a1a1413f827b06fe0a3c1488e071e2e3c6406d84db0dc2)) (q (ReplayFast.packedGroup 6 0x7a405480d106fe09fc36186c522ae474c2b4823d00da01c433b4007800e000c037803303d2000405480fb022f08fc71440fb815201dc1328fbf00ee08f408881e906fe088c13f86c322ae09f4126834d09c5001e0018111006607a400080a901a201bc00380fb04e601bc01980010152000c0b8919f01ea3844120811881eb0344025902c800f05c40b582af1be6001c08c40479d1603547a24003806607a403780010152000c0238117038a056407a80f7027609047ae415982a23b1c745871f1eb905460f48114822f010c2a38ec7202a097c7ae80fd86964612023ce2906b237e2001c1710006011c1d4919f01ea05cc07e40f584823aea023c003047a05c40f4816b000e37cc74590150482011c08b4007847a467c32f82411c21000e08c8007038a000a003c1e9022a001a001c11902e205ac00180f5206205441758e8a82a310cc8b1411983d238a408ac37f069e1b2c13f40f584ea150c2e5803d22c601ae14780aa800f3b1c0b98f4480070abc6fc400182a200047938d97006601bc1708f8f05a2069c124834f01ea068477c8f591f3e098400182d104920d3c0d08f59034e365c17080f7006201ac335866d0016435489d822b03c6001c743817702b1001e124803100d619b485a80f702320acc8cf821902e20cc408a40039d8a000c743802f00d619ac336800b21aa44ec115800703760566046815906ee3fea0ddc1751e860dc4271400385a209241a781a11eb20acc8cf86e502e23d0c20181c100061aac8ab822a834307948de90b704550676238904282af0c7c826415180de000470f803302ae09040a8415780023e3c0378e1f006605441a782d103ca08ac35d868701d20db419e86f51d8905460e28f58826f03dc38b40f383e20d02000c0f3000201bc01981371e560924739802f00d619ac86a8568826f3cac09b824903423c5c0a8866b237a01ac78c8031233e06247564151859a07a486a914f049a0e8c13f41379e5604dc78b824901c60b340f4834f049a1adc35d90ab225a1a14339827b038201ac1478171005a026a09bcf2b059a07a4124834f049a1adc855912d0ce609ec035828f00621b94756400180de03c407980330492000208bce7f026e3aea047c1bb028900060798033059a07a403e805b00de0ba400081a7033a070c745802f00d619ac33690d5229e44ec85a824d04fe09ec1a6815102ae0a64271808f0cb23d747638435076e045c25283d707d63eb20e1c1a71b72067416681e900fa016c170808905361b9476380f7006201ac335866d21aa453c32c90b5049a44a413f827b0afa18941c0837b02a2045c24a865d0d921c5c1534035831a1932000c06f006603cc17482cd03d201f402d8001006a09fc1bf83811b723a2c017806b0cd619b433890d50d8e44ec85a8685049a44a422c834d0c4a0e1c76384e31e8a05d404781c3086a155c24485d31f7d0e1e0058386806b0b3403e805b0d8644b48a59157237601ac8948459006a00bc1fb8e8f0a9e3a4a000c06f006603cc00082e9059a0a6c1d58f45080a3b1c025809b02e20b3403e805b0382100c35586a7006a455c3638fad225211641fb854f1f690eae0408061059a01f402d81b30dca3b1c018806b0cd61b1c22c80cf05ae3f02000c2cd03d201f402d837f000209fc0b886c3225a467c8a59157237646f4035912908b200d41fb8f5f0a9e3d821c3c0f702ee19640ad808f022e15f41fe849907ae0ef2174c2cd03d20e1c77e837f000209fc0b886c3229646f40358eeb005e0ba21c3c2cd01e90ba68cf8e6885370a3c15983c51eb909d626d8eea81fb090479e40f380de03c4019806f01e63cac70382cd01fa05c48588e73078605760e28f1881fb0b340f4815d1ce6071478c829901f9057616681e9233e458c78c828f01fb090413d834f0d9503ce01982cd03d201f402d806f04ea03cc0ce80fb0756331c7148e0906fe04ec1c382e904fe03f414d81c30d8a44b487191bb0f0e11940ae43ab859a0f0c21282cd078607141d58f3c81f7022416681e902e205d41d48e091e8a01141bf827f0d8643cc35880fb1dc60fec03681c5025208f479e833100720a6410340f3859a07a40b580f31c520dfc09b865504fd03ce16683c301e610960e28f5c81e70b340f4837f027604dc111827f01e61b0c8ab827d084a07141a68ebb049a08f403b416b81120b340f4817102ee0abc714853f06fe09fc0b586c4855f0abc763804500ee08f426d8efd03661c3213ecea100ee08f4038824c84eb00cc16681e900fa016c037827504fa067433a8e291be638241bf822301020ba413f8e0103861b14896806121c646ec0ae84590a7238ec0dd80cf05ae38f233ad0b11d160eac73d427d84ea00cc16681e904fa38a41bf813b04fe03dc32ac6c502d637e213ec27500660b340f486551d160dfc09d822304fe03cc07b8e690d86109472e806d22ae0d3413e465580de010c0198547202a09947df4547859a07a41bf827f0d86455c32a901484fb08f4126427580de00cc16681e900fa016c13a8547033a09f4714837f04fe44b48dd8459231a38f213ed0b104f919be0f482cd04f61b0c8ab8655847a15a61a7824c8a8f09d40b88033059a07a403e805b0a8e38a46f9837f034e020413f86c3225a43cc8dd80fb08b23804184c0610611151e01982cd03d201f402d806f00be) (q (ReplayFast.packedGroup 6 0x3c041a98f768e731f2c29b87ce8e5f0554396cee106a63c8238fc0bf004208ea2e6c0c10166021c040802300220fbc22b85cd09151c6618683b48de307641d846cb8a1609ca339c7b50f5a1b2c2a186f10f4a18143e5831b07320204008808302aa191433986c10e320e1414c834f06a20ebc76d84891db11c6618d8e6706a20e1238bcfeb0ca51c361d2857c8dfb0f8c2c146f18d1e1f3a377c3e30dd319f4372c6af09551b2e3da87ad0c0a0e6433187790a0a186c31a46c982aa1f2a363c305075d1b1634a86da8ce3020404282ff0ce11a3e04080830d1d1b0e08881968d0b14a428381ca89b70204041868509b51ace14c82911d111ac673e82951eb51aae13b86728d4f15e42c246a18fd620f413b8659810a1964350817502ee3ac2350c6590102021472981731ce91a7604380088d1f14b40e981948d1b124c214468b8f4a1ec408987c286af09dc2108f8f1df20d5c7b546898af209dc21085a88d0f1afc38c40fb8102007c008808301f60642342c68506ae3a6c76b817b1ccd1a1604080831e1e3a940bd8e6a8cef19fc33ac6650b8119ce0428083071234fc33446718b5a0afa337c27707121694336c69f0dd119ae33f86950b05198610083708cb3020404280831cda3c440bd8ea68cab1a7c2d245e1874a20522e5c7950ca515f61cc81fa89b70204041849989b6126475981771ced136e26d8f128ad307141da454f8a76148a2a3cf2d1e8e05d47464543803e02f40a2453f8cce10a229cc0c10166122a0aec15d0f19149613a84aa89b73aa40bd8e6e893305cc0ba8e56892b0b640f982348913094c1dc447185aa07ac129823488cb013c04f445994420f7450e44458cc61e6421941fb84ee0f620fcc1f903f6180203fc45b07760ffc8f5807e8867187432940ed81da06d4067442588e21022202c4051c4609247b842c981ce0b22202c24504a238721fec3df207502962968507093602921fdc57909650fde2e183f58cca1dfa1f8cad30a450fae028812e87d3043484243d780aa00aa1eac0bb079702e42dc414d836e041c0a643c988de10221e2c5a5078709c41c643bd8d6a1e7c394869f0b460ede2eb865087570adc189c0e3013d0c2e18980b906150ea61d8818b0c990e8e193838c870f14cc04c819887033fac328437b86a23bc21b8c5770b090db62bb85850b1e0d66348873c86ab15dc89a42e98a521932099c529097904b6099801302590b8e25e82cd8be241aa157c6d10ea90a6e0fe904c84ff0fa400b83f084fb1d8c33f427b81ca027a13ac6af0d0109ce314906a84bf14ec2ae423f86420e4a116c7110e7e160c2ed84aa84470c841a4421986420d1a104c7870d26169a103c62d09dd07a6316835c83c7126c26041dd8cfe074634f85a88397126c25f41c38c2219320e0c38f0bd619320ddc1d30761069e388853d03431ccc2ad418f8a7614920c6c06f02d7124c0b3c72702bb1c4c214415b8d4a19120acc21102ad054609184c2827714042148111033206fc2b041398bc6193209bc1d10396033a08cc1250691045e17f83b2822b1e1c18c9143071103f6190838c81a30c641c440b183da0a1a055c125069502a63bd875480e30be41d74035806a01c41a98f72814f15e42d440a5824a12fa037c4930a4d01b634d867a80d703bc0ee4047a2761bf2021c52d033100f6021809c806b01c477e40338b5e115a018c1010362060c0b3400d843608741918346801714bc84140078a621932002c3cb07921802001c0e90de9000603780330002034405480031b32366c0028e1f01b2034c7a18e8700d6366c6cc800700623d62003c24303ca3b147c7833d069e198411540058006000405280a7015200cc03780051e86002c06a8e871b32034402180071b36011a005cf431e4e365c02d8ec5038a03dc0b98f5903ca00f409b833d0d121a3c00590d50cb21a2c171815b093209040f2822b045a15f4103831b07320d3c1aa85e107050016881806f00063b140e280fd1eb1000e00080d1006601bc001800501b2034c0068d4b1e2e39cc01a8ead00d7012c0364047831e193201ac2491e5600141a78d4b0e160cf478c8031a33e01340c68046801b000400180d3015200cc0068e8b04920542006c0030066092400680010006036401981e9015200c408a8f44806307a4372828f04f61b0c8799157049a0d34271807108890036000800301b200cc0f480a5014e02a402d806f006a3d1475b837f01ee00c413f81390d8605c48ab800d233e0edc79e824322520fd403b8f4a806b000c01982490002000c00280a501520344019806f022e03dc0188151015600d40268f5d067a0d2c43640359b7602a40688007006a467c04d806b1eb902ae01881e900b60464026804f1eba3eb419e80ab051e02c40b8813b0e2d02c66dd8005014211440584119806207a402d811904c23d7419e80ab051e026c04f8171089e1c5c7d6813b8d121a3c32c868b07aa082208cc0071b760014033826b006a467a08bc1e9022a3b1a03bc4632085000e000803300de000c7038f2b022e443473980d51e2e01dc0e28f19053219ba08bc0a91d5a4434739811704823c640398f36822f1c7c0ae40fb825e14c40ca40f5893612f2036c18f008f1934003c2b70d65000e00080330006001c07a804700da37cc06a8e0881eb000c01981e9000202a407a811680db) (ReplayFast.packedGroup 6 0xd9c5c54cef99360d9c5c74ced89ea2492674c8f107f223e2672c397073e26c2671c66319c31de43b74cdf93160e6c5724cc38c8a19fc360869f19850abe157858499b71b4466b4cd9873e270a66bc3df07f522961b488a499a71de431a4cd186ce0dac43749b995d60e7c4dc4ccd85fe0eba665c1f305b20a32048ccd719f601640484cc9924213ec4894caf8af216a43aa86d107be12ca048cd1f1a2234546848d17195e06bc01d82d108be034c04841dd95ba2cbc4c181dd1661269e1cb839f134d331e586897f15b22c440eec6070af20e6c0ee4cc58af207725abc36716ad330e2d485dd0af20e2456f4cc195be0e6c4c24cbf8a0213cc5904cbd95c60e6c4c44cbb931a0e6c57340a98ede15e405485a89973140445e47b18a5a1ec203cc0d700f11ace30e858c8d631acc358466f873219ba65bc0eb0de932d61cd907e8fdb0b643f6482b904a20aa3c1c60f0f0517ee16a85fa80d706d40354cb38c8205b401390c31963032c656cb4700111fce28487f2995715ec2d44ca98be60e32653c2f90765329610282a497fb0c9c1ad4bc1840616125dfc5c5037e0b841da42e38c960b8a5d9c3390b092e9e286906a96a30f742c44b4985aa08e25a2c1eb046d2b4e2ff835e94c30c841c7425384a6424a51cc0e5014128861cb88a8943b2e8c1cd89b894270f8c1fd49a5873e0e84525422b8a5212fa06fc1e505a208aa01ec0df0079212e0f6821c908f18547f68650908b140483e45e583e61792421c0e700e917ee12d82388beb14b441045e783d608ea0fbc5ef0bce17d42fd825b03ee0b5411a4049809240b2420c5770e661cfc2c1483d8a66066241cc52f098520de24984aa8f131e242b048358ad61932419c531039520c628c8517105f14bc24d84c28ccf199c31a482d8bfe17cc277482b9f96104c7ec4825881e10447e8481b818e02d4226881b090d208e71b840d1c6120862d6864c902312e440845a1818e017c00e8b4709c31684270481d8c22401a0b9c1731e2a05dc73c417382f605cc738481b803a003c2d583ec903308142c448178e7e1c7240ac5770b05204600e800f07dd203631485b49007124425547f98c561fd23fbc7f90c521fda3f9c6290fe51fe63e687f70fe613fc3e047f78f9a13e43e247f380ca018424d84ea899b1e9c40187b283cf2044032806300c2017c40a84ed03ce38fc7018e1b1c6a0d4c26690751025079e408906b10222054030806509da031c05a862b0c7e079c3f9859509151fce3fb87f30ff20fe440641e7818e02d4031824904a2079c7b74815818e030c139855290231f6427887cd101f1874398c55b07021cc2406c06500c6018478483531f05202e31585b4900f003c00d85af0441200e11487d890031f641fc87c48fff04ac1a547fd8f661e9c1b287ae8ff714cc09547f580c6018418f835e83431db40d044cb8c46132c83c47f1892241e42ad871b0e611fb60f9849505f60a1a3f5c327071d1fa629884bc8b7b40f482141a5817602e42de413f83ee08ca07cc1a501f204fa3f3c3cf0c011f760818015064604a23e1c61120551ec60ca8043020242123d6c67f0d3e168a3d0c6eb0d6a148a3cbc69f0e511e560a383628f2722d44308791822624623c7c7a30f82044c3d7478b80c2051c00f80ce8f0b19043264783893618b4300477d87be1dd62bc85828ee70f742c143bd8a760ef42ed85d90b461dc68548650877b14ec1de87388edf185431a476d89fe1da61ef822c894f176c25384b28ecb0e843ab47638b0610dc3adc6ad0e891d5e045867f0d3210ea3a8c62d09c91d3e192811f06911ce629d85208ce316bc04c82be8a871edc2a180c1017e1ce43fa85bd0ce20e943a0c3531e091ce600087411032205c39c8577010202141b8858303fa0b042d783dd10211ce600087390e9b1cfc3a4c75f075e0b842e147418fb608a4338c0010ce2030405f85b70f6e008411983a51ef51ce6338881b0ce221144238081010a21242bd87390e7a0dc42c181fd058216bc1ee882e8e73211c424857b0c4a1fec11486910b1d1cbe2cc85b48e5b1b443b0471fa0720dc2364c081010a0be4355c21105751a861a88f50800300043db46739e0a0d3c77b40018f6a000433987ad0d1e1e9438f86cb0a86030405e80830f9605542aa872d0d4209dc2a088368d4302140418f1b069e3c92339c0010f6a19cc420880707321a3c3f8831b02aa1aac42540018ce600043f245e18c12111618d870c80030304059873900021d0422286290b6a173424244db84021622222c7390f8d000600087390e3e1ed42a184db0c7211143f444db8e72030405e80b309b61fa431485b503b2122c2a6c5d30769136e38f87b50a8602f4059801f0022076409586c909b5111606080bd010620cc2a6872e80031ce43da8543088a17843e5871f010e020c0428001017a02cc00f80110a3a1d040ec812b09b61e922f0c5e10d421d0631c87c68d431eb413b80bd0166007c00881d90256196429d87ec8bc302f4059801f00222004419863903b204ac35044458e8214cc298871f0f6a150c04380350e921d3440085e1106220e41cc860908891d36210853b10591d26421853b10791d0639c87410b6a183434e864d0a721d0e2e783ae8e8318a4419853b10691ce639c87410f69173629985cc8e83131c38f8543018202f42a983a50e77)))) (q (q (ReplayFast.packedGroup 6 0x2c7463e837918e90f3e09d82810c82026429981c1079e0f6437b8bf087b31904299841b0dee11f461d83bd18850f3e09d827108360f3c1bbc3770b4d0f3e32085330dee106c58e8c8a82770f6432188fb050202640e0847d027630dc1e78c3e827702640e0847d083604ec0bc8940838300740e0413b813220ec63d847d0c2a31cc28086350ef204ec39f85db0b0a2f040fe8a2710130be4161464f894200aa08ac03f0502045423b801d168d190e29986410dee255a290c55d085206fc088838687b309c420d83d9117214842d3875306ee1d7c301c5c11625148658e8b2a86ef0264299841b0eb21ad4037814f08c20dda23ec533010e074c23e819502c643da1ecc28104e222e41ec880902290f6623d85330c821bdc04c841b07b207440bc88b283a32cec0e88b3287b314cc32086f708362c945968b2306f315e42808d1886ef2d1c0cb8283804e005c09741dd8bae18d20e0c0c7168d04ee29987790f021c4435c813a837b122c077819482f3124c29982cb0e4e1c94389873302750456299808708ee11fc0e08163019d03461ef8282807f11a4138841b007e03441048115134e0e7c1cb89ab02f215e44d7417989260e5c1cf86430b521d543ac86b50a420b2c2a089ad13523fdc4e889b50c2a1b7c68f831709e21d444c7411587b2082432181bd04e2106c6638cc1092615e42d487590d3e1ad4037811512fa0ddc1bc867b077a18546e481dd197614ac37b411588360f641388209198215e42d487590d6a01bc3aa8713092605e408a43d995b60e6c4c0420999ca32f2068c60301a2182c138841b0411034601f860304e2106c4e580d1139a124c4d883190c1627a41ec87870e46148432790010aee27ba068c271083603424e8c50b0dd718a427240d181a2182c5dc8cab179d04561ef84ac81a3055406886eb0d6a01bc08a49cb807e180c5e289db186e044c63d83190c161e3483083410406289c0388c02937b09042c747778d5e1d12301c03f04e2106c66386090f0e1c8c3018cc519862b7c59281551309180e5718b291312055403745b9851a00a45a3446d892614041658d1f0e4d0f3e30a853b20a50cfe1ae8333836e041c0b440a981de122a01fc777007e0a04234841b08da09c4199852b0c823fdc32686030bd6178c1e789bd015208241cf89cb0b4e15e43aa86d1176502a6301833f1a2a082428180a9092634842d3433f8bc6180c104839f13be27b424985a70eaa37ac389854113a613942788429067e32ba236c46d0b7126f648e8ff713ca26f44f489d1185f02443b749d189e213dc27289d0937b3fdc1cf8c2f137a1e1a617cce309e213dc2728c5a93cb32244f88493073e044c3c687870e261c8c214852109e215042728c6e937b1c8c4f243cf86663fdc1e78209137a2c7458949bd9fee26f458ecc0f0b4d2796687806e937b2cac4c58b39092615e42d487550eb21c4c35a806f0a4205e42a08429163e13c427243cf967e2ca44c48b110c2a124c1e78cfb0c6a1de438887251a2d0f3e27884f709ca2c72199c9bd0c1630bc1e7860b1a3608241cf89e513c227542d386150af2124c3aa83330dbd346e68d8d1d0a020ef40544d218eaa347e389833b085102a605489d69a3b0ef44ef4d1b8c1634561cf8208985f182c68a8c3f18a630dc4e6839f0f0e338c39184f109f61ce46178367091e1d445b74d15928234544ed807913e13456305839f1a2614046714d13989e32220b3c2cb092614040b349bd9a2626f44598d150a0202a41de8b249a3316a43aa877b0edd345e0378179085134561de8b2c83a307441654d13967e2ca459880791621343e0a7838e9a1b15dc3354cf3a0ce12b20b5c4ff02d60b2a655c3df0226124c13a84ac989f400c1654771989e30e430e8cab0a761dc2631c315071d303e3a989c98ebe1702371c5410dc5271e30e8650937b2c241de8b0a879f08241cf83cf139126e62bc8bc090cb13c483a47ed83b20ed23bbc60d0c8210fc32646e387f23f7a19fc60b0f260cfc662450f8b6a18fc3148510879f0ef44e3438b8a7614f4613403f88ee00fa165c4930e7101e624987390a0201e2155c4a30c010636249818d00dd0a0e5948b31167e124c2808739031b419c25541318a82318a048c3df045a1de203cc615031900fe01f843f038100fe5a38027002e04c41e08ccd0c8211a4138841b086a0a3c0a78169016e06dc01f82ab05f611ec686860b087e174c11390d30fda02444328793198a26f403c89b8831b1ddc31a417b8da21df201fcb47004e05a40d881b70716053c66682830c820a3c22182c31a1e303c5a38017043e344411e860b08f62d1c013801702620f041e783cd08d209c420d843f007e178c38089bd00f22fa44dc8cc480f313fc03c89bb137e14ec1ef8fd480f3182c1cf8113198a0634600403f8c0213bc28786e31ac633cc6e68d1d1b8236b401f817b059601e2688c43f0ded303e6878ccd08f62d1c013801702620f044e18c0b181e2fb460181130a760f7c7654d0f829e33341388d0d88362bdc5758aef15e601bc0e8c57903a21ca20e0c6410381342e1b588829a130fe42c64d0787be4142681c6af0f021dba67ec4f120d50f664d8831907b133ee3318cd299f3182c089815c99eb1a7c3ce8652822b182c08a8bb8937b33d41cf89bc99eb30243058cc4935b0e5c1cf89ac99e3) (ReplayFast.packedGroup 6 0x18244f189db13120f344ba4079888e00fe0e8806f007e106c0b580d100f2070464d407980f21d6455840d181a22cda1bbc3df0a4905ae5538b29191231cc1ce816a838318241bb8ac3073a344a01fcd17007e0bfc20d806f01e6270c04c8c030382190a037c06f0c82344468b446d8c82401a223c60d0f0a345c299844682f705ec393406f80de07462308d2082cf1e7c4e340a789261492037c0f30c12106c0b381d100de11b44ea8493014e148467d40a78af21ca435a869f0d02029c1ce82710746296c18b86210cf927563048aab0a430e743d6446d957a0e74649406f8c12106c037846d13d2345c21c896f0a661e142f18cc106ce2952236c41b08da2a844ea839d085a306c29987850bc633041b38b7e88db11b42908759873a32ba290c96d0a661e142f18cc106ce294a236c5010c121dbc21c877915060b2e1f1822c80df18241658377155a0e743c3872300de053c3f58cf085971824551839d0f0e1a4c5e08c7883a3182420d846d16762cb459981d10af2124c16582710e4e0e8c56b862119c21b7a236c4690836345c2368ca90eb227a44c18a410bd214cc3c285e30a4213c427b84e5163127a624985790c2a182416587270e521b7c34f83150786029a3accb23147e1404290c5790ede1de439f87530b0a0a5c053446d88362c9403c8b2e88730e745e243cf98821c5425543cd873a313a1bcc33720010dde30483ce82f30e74654416782ce0bfc230842f007f111c01f867082cf0ddc0b38179181a106c223803f01320b040fe8c11180e0b2c66d872682f305e4223803f0ce20bec4f741798836111c01f80990ce205e417d837882cf106c0b38c0d1822301c16587270e521b4434f80a704e22f8c50c8a1282cf0f345ff849318122f7c2818166879b182428083cd079f11b462743cd980215e468a8bdc86ef106c1e6844706ee2cb45998493059614ec39387250e261ccc65c852086ef106c223809906ee2bba1e6c469083610c41e683cf16762c145968b33092607440b3827109e227a465f43cf916614045798579079e124c0b38ae8879f345457d416b8a021824671416787c612ac38a86950d321a7c5098439014e07f40448271058103ce68e87590c12106c5718113073e059c3188cd901e611ec0b583cf040a1e343c390610e460d0418b8b8f05962e121e7c41b1a3d05ae0b58c8e81e710bc21880f3019a00a4143416b98f6106c0b5416795c60e7c089860908d2106c0b3847b085e10c452c80cd00520a1c5ca80f282cf182468d83cf0c12059c1028d238f1a418436883410bba161268dcd1b193d2b8e304841b1652291c57183a108f61e1c59887230595348623d842e9a3f2a9c0b58ab082cf2a9c0b38ab09a3b05c42238d169a3731ec0b38c8e9a33080c4fb4d09850e0e323accd170eb211ec1cf81130c12106c3d6860908361e1c3498bc118f205ac6464cfb95560b2c55a4c938c12324c6278c7e8eb305c420d8d17088e33ec65483a10eb22f04522475987421d6435a847b1a1133ee0b88d17088e33ec1d08a4299f7345c304841b19f5345e230842e9a2b0f8c4ef4d09947e0b2c5204cfb8f0e1c8c59282cb08f62cba672c4cf1cc12ae613880a694b30e7c0898a591571338618a838c93a327443a24cd9864e0e8c31585e506b5335e315835a998f1dfc34d858c998b15ec68444d386a2134a0ebc0c903ad149630485249987182433f869519ad330665583a2997b0d9c4684cbb8c562f3a657c6090a06338a655c5e517f932a63048c7d82f61e3262bc4390eb612ca620c6950ee930fe36885849843013405149ad935a1e32605c31706392ece2f985b4885b0f8c30486810f1a331435686d108720a6450940f382260e7c304842d08362ae45d980f2980b124421447e7879a1f9a55cc609150a2ae456183e30d021abc25884ad09e2123c24886eb15392e56079808b0d021ab41b3843907c60e8c5ca40f398420e8c0794a5982260e7c3048a8515720f8c34083670d5e296425884ad09e213dc247875115392ece0458bb2979f16542da4bc5840a26ba5e0c57b0b452ee62bc866a97671a0435683db08712d8e3068784963b0e745384af18da2284a079ca8516c6081418b80f295c7291c1d08609148e2cdc58083e301161a043568438944f013404e4a1b8af21dca362c6c5068128660fe8203057a0bec50d49ef86d628624f4cca909c92796072809c93bf160c4e9cffd0edd274635784b0939b08b467049ad8da21dca13ac27509610576248815c8d470f8c401447d8d4619f2223c03f135a111c15f82c105f60e341c8832d08fa087a4d6c03f1359272e0a78390935f15e489949ad8c8219342f5838c8f5b15e43d649ab810e3fa425e84bf0782047401549a988c22d1a41dc50512791dc666c8af68b73009c5a345a78a7a315a23ec013002e05a40658b4682a314bc1f3815087b31d54368877485a718143038b3a822b032c0a2403f807e14cc04c811507b211f4842819707d604bc161801505a60a3223ec025004e0a340668b4687b3032406585b8879f344c64d437986d6285a1bbc17915e107060bc8c0a8277005c10f4115807e09c420d8115027607041bb8b1d17dd0dde0e0813b04e2106c1bb8b1d18090a061b38b4e83830f3c09d828101320704138841b08fa0de41388b1d04e21dc462043798132070423e841b06ee)) (q (ReplayFast.packedGroup 6 0x181c5dc87390cc62fec3cc8d8c9773181c1ce8af715da15e4210861f092e3f9439387290dbe1a7c18a83c30b51149e3038be114de2f6c57485790c3e125c1ce852720022e560a78c6294eb03ec0c78a7496a308145a84b7f8c0e14c459183d3177129d63038aef17ba300c53a839d0cfe1a546b2442d884210b258cc2570b69063e47d88f301f60c842bc88ed08422dfc1908d1311de14c40928b19029e063c394869f1a8616a25bfc4ff0319272e4e591ae9653108444840fb81f623da1dbc53b0c12198c5bf8799076d03ee320853314b203ec47e463b8c0e198c3c387990e461a4c1e2c53b0af22e5432840fb81f6223a14ecd3d071d03ee2998b29053a03ec1e2853b03ce35a431d4b7f8f0e1c8c349854f16fe169231dc5330c762bdc5f6839d040a2c8c5fbc3d3207518ee2998d5b0a122c8c0e5812307ca31046be43c598062fdc59183d3055f17043968774853b2ca431d8d7111f62ca431d8bf70a76362c303829d0f0e1c8c69d429d965218ec5fb853b06420f14149c5790b860a4c14e82af1af5362e1908bed1afb0f142e04bf79ad22f9a594cb291afa053c2d38bf71b1630025bacd8d19b22dd26c4c39d1b112ca66be814f165201045398d8b14e92ca66be814f16512d1e29d853d18b92ca65a386071652198c3c387990e4636446c9c5230bb219426c8cbf31b1b187c3284b29968e0e744798b291b162bb2594c321168e23cc6c58b29068e04945f24d8b8c3e46bc35a879f0ca1362680191ae9b0f187c3108b769b0b181c5dc40418a7601026c1c61f0c422b22152c2050549360611d82669aff14ec29e8922968f14ec5a34d7d871e0c8407d86410a6629648318bff817203342454b1996322ffa67accf51af715e42d24d79840221b26bbc29d0b8535d61ef88369ae329ec6b88a709ae71cb42e24d5d87be029a523ca47147e124c6ae8a429ae329d46b38a769adb039c0cc4d698eda27226b3c4ff079f0f7c24983ce8cab19fc2bc86549a5f08a42c74b298926148c3938713165213cc4784b29892634ba580c4ad0eee1dd257fcb2916021b645884afb961a2bfc36c8b249503181c540839d040a44ca150c3df09fe181c51f8afb0ab61ccc39f86cd0cc6284c150843a9acb0f741fd820514e9358e1ce888e95e32bc43c646998d322bdc27f83df1506029a34cc69911d92ae60fe858a831b10841f18837031a1c540a7869f15720e4a6b0c29f07d9357627f816a9ab72fa457589f314e135661f180a69aaf29d41008a169aab00140af4d538c0e26ba6a8c3e3106e353e3bb85889a9b0f8c50987450d5e12ac2488bf29a97064c0ca804b025d154e05d85529a93032c2424d4786d22302085c10b02911d9e3b3855a9a8b1a644484d4384e203f26a0c46b085d34fe25086009a7b053c2a74d3989260c842808d390e4e34ee2a7814f14c134e63898d2f9a5e10a269bc11120ed34d62a08d338e46148a698c4f91225069e27f81a720a134be08883468db30f6c27f86d9106d34b666d8a4e8ecf1ae43b349f594a60d944fa4d2b87b614920b3c6b502cd0f163af875d0ea63fac32885d7078934a631086509a4f0f6c82843f58b820fd48404d258efe1a6c2c74d2186ce232234cc493084213fc1ed84ab086e1a6438a40e18326065c070809e9a3f0e8c2f287eb02ca058c5fe816f0c5a051a2a7c4930a9d27564ea8af89a3b11a42724b0b8a0a140c5854d1b86d621ca68ac94509fe2482664cc091151319e05e8b189887310c27f8cc89887310c2818c66988730a427e8c429a27020c1c74c6789ea319a688c367111533ee3f5816319e3051c0b74ce18af6169266dc62120ad32fe1908cb9824a0d1a655c4f9115d324e29e853b162d1ce62108738991f22cc27d88ae98f70e3c1c88085188131e60418085072103ee05980bd03be03ea639c165071d313e27e8924988b2aac8d78a9e98830cb4197802a9837020c0408196982323041b28872981b077c0ca411588d210bc08a84ee981326e447f45278f0e1c8c8d7852717b610845fd4bff8326065c07081de935326a422b4bdf8f0e1c8c7f74bc586ce232a1dec42107792f062bd83c4972b17642d2852316ff09c44e543b3839e0eca5a3c53d17e52cde233848a9647126c28484bc9633032483147398f0e1c8c33f869f031e1ce40a785db0b5209c41c84af38a821942361c3a30c5a32aa152c60b0f1a19fc830839506820a9404486c295c714146714aad87f21aca1c0c7870c3a14f41c046eb89361baa550c39d113d2a0e1ce8a7a94b316ac37b4a198b5a1e124f9c607087127be1ce82050cf9169e29d85a68dd7142437549e98a621e124f1c1830761276e1ce897893ab0e7453f49c38a8214ec6334971873e0e744b849b986ce23024c4c5050b0a1d667fe86348ddf177c290403f9a2e00fc372c60f0b5614bc3c2467d8f1a148683086d10682148425946438c0a338a290c3d30222130a246c60b0a422f043aa869f0da219fc1ce848c8a43182c6228439152110fe5e090a9086500fe01f8d170b563334230843f168e1e1401485eb1a120bdc1d7448d951e26e44f9403f807e23ba223c48d0edd0f361ee89de83a32f0485489c683830c5c377416b87be0f3a079c6e50e8900fe01f85ab1a2d03461ce868080f30e74037c205207500fe0e8806f007e1834079841b00f203442368d1681a3) (q (ReplayFast.packedGroup 6 0x10614b81670082227c4d7c607073a338a020c2970082059c4d789cb0d8634424e5c53b0c2a181c1ce822e935f31cc33e848d1a2119f62bc86150cf90a5e0b38505052d26263bc87250fbf343c291479f84e21d4c6bd4297852e01040b3853b0eab1dbc3c086b9232e1572246c3a30bca33ea14bc297115104d609a816e80830104361848d1a42059a394c76f0ef21cfc3be404182ce0a5c458872900822a9c64082050ddf15dc8408ffd0b09010630a8527040a0104423467d840a2622246c2971161059e14b803f02f21f7c0b386c3093614c4303853b0eaa0e3c0a7848d040a0e743c686810d6a1bbc291448d9586296c2bc83c30a761c72144cc091179059e3ef81790a6200fc14b860705120e8c3f585e5029e2ff42f8853b02ce123435a8c450a4608141ce85db0bbe19f2246c79f0d020e744e38abe82cf14ec5908b3d02ce46ba144c7df02f214c401f82970c0e0e3c0a78755091a31bc5be8a9f0af20c5c3108205073a1e3414490008eab14ec1c68271167e2b5c2bc871c891b125c24646ef8bb61bba2a7c3d309890a5e65c81790a9e34e414b89368e5313ec491465d841a085401542978a020a5a2a7c91d0e722454462853b209a07f4353873d1fd634a21e2c38f03060d1a14bc615052d05e601f894d007e05e455a89af166608141ce8c9b198619720bcc9af007e1974303817914962b0c2bc854f064e296c5558493053a0f122a7c03f15862aac1c7814f0a9e1ca434f8bc1157d0a7618b86210dbd05e632e89af053a0c9c18a803f0eaa05e44ab4755807e181c59f8ad70af2188459684930dbe0f1639387550f360f1214ec65d135e00fc30389cb167e32241ce87870e460a724e5c179007e2cb41c7814f0a9e1ca434f8bc1167926be26989af0e730c846398738935f00fc32e83210fbe14ec1c7814f0a9e1ad43cf8d2911a91f7e01f893a8e730e8c2f28cc10c5a33ea38ecd292152169238bc03f12990a061408aee852f2ae429342938c0e0a4c3318787135e1d7c34985c3052235ea149c2930ebe1cfc3a986a7052e35ea1ecc3d91af51236303848d0af22b0c6c48c88891b12341ce8c450dd6296a246c78d0d02123435a91af17111bae24687268cbb00fc490463b8c0e2bc2293c6351ffa1a9a269c03f12890ede2d5846c87231ddc1fd432d97ba2fcc6ab83e3092203cc50941d18e2e1d7201fc1d1007e24f20e8c1d1007e25020e8c03f03a200fc0c788f483a322640e888b3040a354a152c607226507461ce88b2830b14242d9411d8cba1cf435340fb891a1e3201fc1d11292074407d8185031e00fc66c86410c72047430586630f3224cc29d83b71a522daa08ecb250a7604720e8c185007e03ec0e882a50c0e1e1c3918937065a18e448e432d8a9e1f7c0a784d307210a96303878d0c760a941028896854b15e461f41d181f6063c45c860701f606140c7803f16fe19fc34a863b0efa2c220c2ccd9007e06140e888b50c16361c2d3822e830b00fc07d818506590a262478520830b06142988527126e24ac30387870e4646bc7f289cb029e0a2413885dd054a227a293c63b1246181c279c6630f32187c29e8650830b149c3038cd90cc61c743cc818512561e1c39191af1396053c04284d399ba418a0c2cc5b170a30dc30f853d030a13cc24884d28a4f181c33f86950cc61e6431d8527153208141b88c588a4f14f439c448d862e189c36f432d807e07446498cd91b06181c11742a1829e064a01fc0fb19b2190401f818f05420cb429d8527023b2b3c66d8b3914de047457d42a181f600fc3148cd90542278c375811d179e0e744fa853b091a2a4c36c8a84891b0e746a285791502108424646eb873a063c66c860d0b621e1429886ea93eb0e744fa49e385420e7407d803f031e3364320853314b218e4375c6eb0a76278c0d08a9293c714ec1ce8d671a5a2a52375c6991ad22a2a0d0c4ff03410a8607d803f031e33644f189e9023a2bfc15088ac823b18a4298849b0a122c8c25f805307da04741df86eb011e13aa150cd67054127a629d88b08d531aa43a249e381f600fc0c786410a6629644f189e904e618e427881a1162127a60c786410a6629644f18cd90c722a844f48a4714752a8634c8d67162527a64f48d69158d27a6694879d0cca0a4a4f1c53b0d3218e46b48b08807f00fc0e888b50a4f0e7444d432d964a0e74551403f81f6152c29381d1065a2a844f1839d13d200fc57a82030d8e21aa57ac53b0d8e086c5948f6493d318342d889e915e9278e66c8b7513c50cb60e8832d15432a8445c432d8a4e07442a58cd9172a19042998a5915ea278c6b5853b1ece0cec76a812304420cb40f6838c95eb336457a8b9586722dd66c1853b0ca21e643a98d7b052e222257ac53b13c635ac7b3833b1daa0fac02886f293c714ec66c8d830abf194489b86a68a4f03ec0e8852713c61a642af839d112d157e51f8b27138e1e643cf873f0d721984501910f037e157a53ac4f30d4529be2998a5893c7149c82a87399a522dd234ccb2b073a2aa2293c041073a324a0e8c0fb031f0c8453089e3068d03ee47b80fb031e29d4293860703a21a6439c88fa8d332f845bf869917b1074607d818f14ea358c537853b15ee10840e88af494df29bc1ce8ae885131e1c391861f235e2e5414445278a76149c5dc8a7b0842074453c4bb98a76) (ReplayFast.packedGroup 6 0x14b434c849b097a0a243148d608307029c307803f14460edc34c86c50c0e28cc3cb89d50512060c115838f029e123a3cbc03f0d32288c0538797030628ce01f852d0ae619f423c8554945314b43264a239446255c51189590526228a28dc9ef0a35060e0c1838e94471a6438b803f0a5a190437b85b1014e288c2268b22944700fc053852d0c821bdc34c85b10f3f0e3c28d816313dd1e5e166822a891f0c9c3cf848f12762f7c48846998f2e0c9c63980a7007e141c34c483f8c3e187463545a9883616a241ecabf040a2cf23cfcc8902ce31ba3cbc0a7007e143436282888e5341ac144451b8a5a146c0c185728e2f17cc83546eb84da0d1413446c5997e029a28dc44d098906362488a22814f0cb4053818d0d8a2474375851b15ee29ec5f08c03073a356228dc18d014e1b1448e86eb076e178c660851a8dd718441db8be107c6300c68188368d8b029c39488ee8c77185410285268a372d5c57b442d878635ea1e7c61920f906360538c2f03190e4e32e904c831b063448e439187ee1dba0c6ca7102f30a4c48f40a7807e029c18a85eb06420c9c0c68393076e0f3c0e98179085a0e445cf8365221e28ca1c8c1d30c0e15e428d849307be0e4437482050c42296a28dcb8906ca443c514442d8c0e2c1459f8ad7165a0f8c2bc84930c421ba20bcc03f03a614b454b8c53182e2c541028579187610841ee86c518ae04440bc43cf8bd60edc19383210c0e27545f883cf182615e428d8493085a302c52d451b955618ec60e43cf93aa0f3a216c20507220f8c5f14393814e06341c943cf960a2cfc525842d16590e4e1938321062a0c741c9879715861bac6444393967e0f3c596431d8c0e2a5c6298b1516e630ec1ce8579063a181c33187ad0f32146c694418d807e1b2c01f81bb031a0c845f68c0309261c5a0c6c03f037606341e788f2831b0c9c1908a7101f72f9c4568be51696125c1c940a781f607044ab879f01f6029c0e0883d031a2a1c1ef839103fa08148268b04907b1e7c05380fb038200fc41e81d31a2614b4320883f14ae11e41c7816320bd295e2d881c315563074596839d0c77081431d483d980e06345f1479f81f6070449040a781f60704053879f18a62b0c64486eb167d1e7e053803f053611ec3cbc3cf148d0a6e3038a9708722c52053c611076e0a6c6298ac31912328c1ef8837014e353a14dc79f0c220edc3cb803f0c220edc52384930a5a19040e181d308a620f408884290e2a1a541ef829b07f5291e645877d13931cfc4e447978f2e2a5a3cfc79f18250e461c888368f3f24841e78c068f2f0a4c62a471787be2bdc541852483831b2c01f40fb81f607041968bf1180e2f8c0c68c128dd70e746ae43938c4e04720e0c1c1065b06ec01f41c183820e3c0a78c030f2e24720e0c3930382291c1c7814f092e150438b8cd9092e1bac57541c18382309c54c8c19162e08146a641c18af200fc29686410dee16c45f381c119760cb20e0c4910c3e181c5ee8b4f03822bba1c9c38f029e0e4c3cf8a47922606345ed479f8a82125c38b88ee872724545ee829b1a9903ee07d83928cfb058c633439392ae1e7c33e839302d630ca4facd330f0d0e4e30f83928f3f30ec3aa8c5e8d330e3c1c681630bca33c21f8c61f0c422df207dc641007e14b452c8c7301f60fc43cf814f0d32247424983df09561c5438786950e46148c2a08c6d153a1624053c49309561c543328d77014d1a6601f80fb0a5a190452c869893df11d42aa479f807e074c2968a611a9504762bc8607040a0c5c08e4699879e0e3c0a78699123d0fc607d83f117da0e3c0a7879789260f7c255870f1a6a2fea1f8c0fb079e190401f852d14b21e5c5f743938a820fc4328814f0f321e7c1c94797871e053c34cc3f105262a221f8c61f0a82125c1f8865081f7190401f852d14b2336449b88970af2181c3cb8293170e317424889ef0d3203ec59549ef868e04441ef8b008f2f0a4c61c437789220dda3aac49102d51c9e85983708dd7181c5ec8bed16962f947f785790dd51c5e29187270e2635d233ec493092e30ca246c531097d01063cb8fee807f00fc49e803f091a010419383210b4d123624686c30fbe12362468041007e169a246ccb9091a1b0c020803f0cfa169e466836711691236639848d007e010433e85a70e2d1ce61b38b248e2f181449988b506ce295c5bb839d0e7119f601f8041126634e448c417981120662020c717007f00fc0208321064e19f40bc8cef166105e60bc867d00820c84459417982f219f40208327178919f6020867d0eaa27bc1938cbc93df19f401f89568eab010433e832111711b16102839d0d8a0fea33ec67d02f214144f7817900820c844f48754822b350408a49ef80820c9c01f8c09064222a233ec04102f20c9c33e8d1089a7181c4f74179807e228c01f860700820c54190857902f217fc45e853113dd059e2a08738808327d436184d300822f140b349f589a6059c0208bc50fbf0e8c2f28c7319f5134e02084d28f2b31cc1c6838f0bca058c3ca4739892e1a0435a87de82cf01044a08167008222ca0b3c167008227d439c8899068e0e3c0c18a1310fa443c149894294270da446549f5808223d24f1c3e50985059e020803f02ce2cca4e5c05507da177e014821c82cf32e40bc404182ce1414020454f8bbe148a14bc1110a9d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6c5514bf197560e945aa4bef88c61022391c53b1fd61c8c6c94be78a5e13125f2c5950c7d2f8e72d8eb502ea3aaa5f0c60f05d12f7e012812897bb008c1f64bdb9966071a5dcc0b70196121a5d9c31b07092e561b388ba94670d3c77342d981d601d2119cc93116507ce0f982d90465209e07f88270289041e0838a3297130114097465b8296052405b865a970b086c1dc8b7f863e01441a34b7da2f2099a5bac5ad05792dce07f814896b72ecc8264b578c0e41f42eb9132969f049483b4b4b8bfe17cc27449c993921a9a59fc74d06e11cb61ee87098b821cb42c1436f869e037c384836e966317cc8264b2b87be140c594c7590b112c8e1b6834f163901b6036858c964308941ad479d8d361e7258ec433226e0dc258bc55904d12c562df8d6b0af608f430a8631162a2c5c2e187610dba16342c78249081a16747eb908f1c8d2c5e30a857b048a163c36e87610b812c562bd8615072218d41228d2495db15e434a869f15da16122d1cc0f0b452c4681b8d1c8cab181c32a4b0580c231ec083802a96031c4437f42df8b560b7a57bc7cd15ee2c143f14af78f8a13ec58088468c5f14f43e6417995ee2c4431881790c5d2c463f18af716131f34582c1e7160314f43e24aff86a20d3c7794af78c522bdc3f14afb822612c257bc7af0c5a0d9c3d947f58c5a1fd257ac3590b2114fe29f863495e31cfc3a9837115db35ec0fe827105792bae17083ae86db18741b645b38c5216ca0e0c09903810b4e30582d295af181c83940df869e037a561c6070cc50bc617e82f1019d16ce28585b2957308448264aa7864a0d1a551c0ef22d12a861cd8662953f08442c54a9d915a0dac43b4a998a7641ba52bc0830102295a549c82b1c812a2e0a084eb150f058427442ab86520aaa542c1d3221d2a0e28287ce907f185441f45d583a6010a0e7c3050baa073c8874a81836242121f5c199032a04041f549c380a604ba33ec9c30cfa31da53fc0b5018e1212250c4a107a129ce0419085018600aa531c62d1a7d11be23788fe94c3351c43942a384ee0a8a21fc421087d296e68b800894af02cc05e8c0c8cdf15ec3374a47816e3522519c1b7028d288e06491b2942307b41454a09836e041c0a249d58b4206540cc808313aa04040298009078200aa4f7c39d072e298a4eac029004a32c484249b98986227e2ff834688df346c454416188de410a087c161032606cc0874797863e0d861b0816e8bab1e5c2ea4865877e0caa3cac79514111f7e2828c4e855718b4155479f823600aa195c323064a00aa194c329065505e6031817889b31364300479788ce1212195c32b0055133e70284cf1c6d1e561d28a108ea32ec41d28b5a8cfb14f462f438b871619f2251c62d09460cac3004729892e150483c46d98cae10cc642853b192d1b163a8862d0bfe0d6a361c4fd115d1a664588541115d19f66148541186918ee6bf89310a822492247c4ff1a6110e65d183a516950fc62028c1110d90a263158288863b14b437b410382060414300429b8c2a0fc2144c32b06b507062998032831f04040ca417b8a761b620bcc06102dd059e47784f511e1048e14484f711e103ee68f80a701f6059c01f852d09e2074c2b9853508f6048c28188c5123e186c82b4167814e13c407d812302ce05e40c781c118a62b0c59f83df00f105e601f852d014e13c407d81d30ae6059c23d8535024605e40e0817b062a17ac18e846d148e114c24981950086053c08883df19e6148a0bdc38f0536053c523849302f6148a0bcc18f01f5059e01f852d09e2074c2b9867d13dd03ee01f847b014e03ec361816702f213f45fd4179814e13c407d816720ea255a0b3c0a701f605e4361816708721a6427e8a7282cf029c27880fb0d860c9c303848f0c7641d40b34699864e1a64102842d8d4e1cf4349842c8d3313f4576463b81f60a4c4ac8865014d123e0bc80fb08730c9c65c4179814e05e421c848e82f3029c24781790a35123e053848f01f5059e4ea8c0702ce2a7a23ac4751239123e27890750d860f1207dc03f08f603ec2478cbf0b51146e2818892891f223c07d80a702f210e6281891c82f3140c0bc432d89fa140c489428989fa2f9207dc32d0512029c278803f0a5a190437b80fb19fa14b42f8843881f703ec19680a7113e00fc36585790c0e123c51d8a89149e2a2c58e8497181503ee01f852d0c821bdc05384f101f6146c01f852d0c821bdc365879e8a3717fc21cc44d097903ee01f86cb065a029c07d847501f6181c21c84e589ea22ba07dc0fb17d911d627a892a865b029c19681c114fe029c19681c112ae029c19681c105262562196c4f1065a00fc23a83210a5a0e3c2b981630aa90f161e28920891f13d444a43c589ea24ba196c3210789029e19680a6876f23541b288868247190401f852d0c1e19340e9844d08a619f425e81950936146a047c4eb011e1392053c0a7064e0eda053c123014e23ec31d888e814f123c09186c5014e0edc45c8579007e14b434c849b097a0f4c4ef4699807e14b43b787790e7e1dd41e984bd0be21e522d4c9b91151123e01f80a70a0e1f7c1dbc1230c621b14664418384e216a2091c6c50d32048c2f983270e51048e053860f007e288c1db86990a5a19040c186850936048c25e848f0c5a3582247c6c50c82029c3078a23007e0edc0c186850246) (ReplayFast.packedGroup 6 0xec451140f781ee05dc33c41b7836e0642689c0f1091534462ff849d093e197408c4cdf87c6274437e4b0189ea414458084148a6f15dc3b944cb89f2125c29b84ca97bb337c3bc41ef83de087a5d9c01117b91e860aa84930f422eca4d1c9a3074a2642670d01319c1343e48a81131161340e24d813299c3126c80d813299bf1c443464cc3924221a408988bc981b096c66582ba8d0f1a1c1a045eb8be617ac2fc85ff05a126ce66f8397073e26ca086c10d02d9134624b854109a10b7e30782de8eb318543ac41b58c3a330a03dc1b500f5275632089d4980f14a467045e38a56178a4f1c52f13c52dd617f8b749357126c60641b7836e429a374c6090dd10a76305829c878b14c44d5432d865a0f12140c281180d33f6028907095a717c45694c2987c614046144a758c0a1e3483e86d10bae1dca0eec5050ab61ccc39a873f0ef607743b946a98d523f8a362c57714ea1ddc37e43f387e6089436241858c52061267dc5ad000d11b6236803e99e7189c1fc857704521642236c5af08d933be18183b299db14f41d2913899cb185c83e4ce38d2e1cda670c50d097d336666c8d0693eb05544fa45238b5e001a150c4930d1a148c08882a099bb1b4c1f64c4f8a5a313a3c2c5af0f0930de2bb8c36935b181c2bb89ac99b712446954cd98eee160a66bc3a10f190166281805899ab15641c64cc7840a0dc2661c57b0b1d0a9e1d0808b1ff20a9a65ac577138e1e7435941d183a21702247c48f19da245a50fc52f097907de320832703ee1faa38bc71720991c96286863e8dcf1b7435944038b861d747f58656833f067c201454f8f321b9c392854f070925a64b48399134521961d0839b14d91166032886484eb182413a403b996a116450f4039805e00e401d8e0e99730054012812a83af02e40eb445987b6116265ac3df08b132c6431891b022622da652c1950096064a327c27719c10416082864e8cdb152423184ec8b4b13f41fc8cc721010e0e2d2866d0705056e1cd815a993704040b449e580962792645c04b013931d600284068ec70f742bc87628c0318441958cad0c0131c61028b3e98b3201412482411c29178e2f185ed205530d6014828a88a311443804b7f804a004c10e4a598a5e2962593c5ab1fe52b765928a03147e198459343e787ce20e2551cb7f02ad050618f904d03d2085c0a0802a8e1316bc1614489863e055c83b83af06b6014424446d3804e005c09446cf98b214f463846bb968e31d235bc36b117519461fc859289b31b1c2cd41f78c1a18ac405907519ae0d741d781f709b2041a2ddc25b075d117e61a83ae88bb16b42d78486879715dc384438981e240a21bac3d30eb10c2618c839f040a0e2413b8ca502ee0d02173c3d308360702172c27706360e941cc838285b70e6456e4291842e049c1a4424d8cfa19420f2c8c1074a235a0cdc487061240aa07ccb8504a5037603280cf0046410a039c0e900e9016e73282e71cc6016c23385c70795016e72a85c708ce016c72f80730b7501f623385ba80e7037416282db05ba395c7298e51069e091412691570da60b941488e4f00e637c420984111cb21b3c72d405b8b8e119c2458e5501ba15942b88e611c9a07940d180f91ca2016c12285b705b6395c729834f033601f2184c4870a56122a173ce6308ce171c8114287802e410a0f6c1ed05520a1a168c1f90519079622f845d03ca396a06fc0cb016e122a06ec0dd01b6393406f8df0859f07ac11a419d819208d206fce63033a396c06f8e56833b039c732819d027b005c81640df827a394406f884283cb11a472e40f985ba16ea06fc0e7204a393c11e80df22ae1b4c35d90410d6e44b41328e55069e0b440f28e65059e394c04282db05ce032c0d881b3061203e472542e780be2a8a167c0e7204a393c66a8291235a0b9c1ba867681f303e4724407d80fa0b3c88c43d7853e0f5a09ece6501ce0b7412e813c8613039c02f8309019e39240da8ce4884f109c2774c859a2a31162818c4498f7413483b8c7780a204aa36cc6530c2a1b620fdc399063607ea636c5ad05f631b2639cb53074a2ea260dca4d074a29722f3c2390bce09ba57fc893109e044c4444a219442235a402cf57049e387239dcaff0e751d5e1ee87568fdf04942988c1a89ef124427b84288cb3020404181910fde201432c415b82b632d25f1c14706b91eb630387ac909316bc80346c9847e1b24000417382e62f8a414c3271a2513ae24d850709d508fe0428083047d2016402884904ee20a2637c5ad0ded1d663ac877498db084415e4c6b8742198a633cffd09651d6e21d875b0b11318e32f81c5057d317e2e9859e98bb080451d4c5b8a0622b262bc36b10f931561b5887e8887110c0728461090d1c7e19d833d0e3d313e0e98572988b141448b4c41a166160a61fc8bd040a253261dc8af10b6044c4894389863209dc1c44c398c420e941cd85ca986f18946974c358362357a576c2e115d9001e3078006986708043534c2f8c0e40e2151c399054530a61168cd28df7005437d4c27864641324e6cbc511650aae155802a80bb093c1288d730b1101661ed89cc80af015c02c805d1bfd307632581949833192c15f404d809a09ea609c77d0a061d62606c6850a52141c605c05309793026401849120c9300e304860b11592ff629884c297f7187482b4aa3810a)) (q (ReplayFast.packedGroup 6 0x47c01547e3892e15044fa47e183aa1f6618183b48fa70c848268215071e08643e6c10102551f26275801c8a9f0e6c1d28a990a7605542a7417d8d0a04440be47c58a0e340a0bed19702f91f0e2d5881c8f8309dc6bd466982aa19a487344958a561f0a1b1c4b7068d07e60fc828a86670c9c67d838d071e125419983628cd7181c335404182aa125c02047b999f600fa344c05509d5010602086888f670c0c17980ce8f5f1cf43498d7a8f5706cc0a5405f80be065a3d3c42b1a251e8e135872104d11e7e05b84648f1f049444f42ab826e033c07280428547124415140e381c60282007c00f05551dae0078cfc8e4f003c6884141801e0502082c00f0209180600786008d47003c87c43d7801e0f5a178c00f05e10cae007832a8653003c194465d801e417a317c00f0cb90f1600783c48bb3003c8b340ed801e03b209bc00f026d1686007905c819f003c067402b801e00aa275c00f1fd10e4e3a9874a865f1e1407d42cb8a2241d2151c5770c461c9a0f3c5af0ded03ce1f18c290bae1764079858282f30b2c66940c7818e1a9a097c5af01320b0207fc66515da170a063c2a30e8d030e10882f9069609bc05ad1030769019619783210251018e007839280c31bf43bb86a280bf2a040cc401d87ca287a00dc00f02421e7a00cc0ff028d003e00787b900c2006c00e801906961c5c28681bb0e55006600e80610d96007402f856500be14d400e806120d617c43e28019180e1f0424880610f5e41d43d983170c1641ac3ec8613138e1e643b585770fa5006600e87b90032003c0dd812880bf007403080b50be2003c00c87b900be313c0948c070f821e3c03287c5100213d4766405f80c218ac00d806300be18dc13587fc816b0074030801b00c6017c00c800f20d6143409787af0f8a02d406187a71a8637ec19e8e128187006c3dc806500c6017c13382f910021f4c3d582051ec502d62a087c8803b1ee41d88061003a006c82681e70a6a20b438b834b018602d440885111a62076200ec01d00c1006e030801b018e1b2c3e240c782f2006400d84eb001e01840f3853515ee20b41a3812b00c2168406380b5091629bc53f44eb80c21fcc3e2417980361f1403086cb003b031c05a81790915006e00d84c700c200742868b08803b131c0308b0900c2006c0fe85290f9a2f946a2401b8c5e018427587f9003a1e8c03087e10c1a168406380b5001e006c0cd821c8fc301843dc85b50f7f09841d747a389d61ee400c800f0be60d1c0dd812a89d7131c3d180650032003c57b812f0fc21e3c3df84eb0ae2200476644eb80c20194275863710023b3a3f0c0610f721684007831d0a5a074c89583eb100e0eaa3dfc06120d6003c30685a1018e02d400d8d5b0f7e34ec0cd82208c5f018431781e68f471e8c27887f700c11e8e27887b900c20064007863f20d617cc27581d30f460d1c09585290fc235142cc47e180c213c40fe8be50f9b1ee43ec87d3167e1f823d1c7b909e213ac0e9806120d617c41398019001e04a460387c109ea1f12275c7b900c241ac2f9863f20ea13ac84e87fc89d71ee40308347076a09846a0864b0a5234aa0d6c1ad14663ba2030c0611a9a031c3dc8d39060a344a030c06103761ee2030c7e31a721ee466b88130fea1ecc30d8d4d05f21eac3d183a10b4201840fe87d316561f0427587cd0a0e14a4681881b038513ae2828b5680c3335c40987f50f66186c03280610032003c1a5904d025617cc41684eb0a6a414c3e64cd79a961f8a409c06300c205bc3f187a31aae204c3bd8d4d0f7234e417c87ab0c0a335a6adc0c3016a15c40ec4d399a721e9a6acc52b0385277e2bb89de9aaf13f43e24d4d875e1ee26a5cd4b00c601840b787b29a970d9c3d74d398fc6018c030816f1a71352609281190bfe12fa6a2c5a1001e006c3df8d250439204e40986349a831ee42d0800f003635040e14d43849e09247aa4d41876a0ad410e482d80ca01844164d3f873627d269ec39b0f4134e61b487b2964f16ac0e147bf801e006c10f44cd82560d22103c18b022d05e60f3853502f22bdc5e782070ff900762d0806500c60074007860d0d9634e459383ed0fa61efc1ee8801099a3df21ecc27707b133661ef857719b134ee88787b89a731ee405a8063060a16543754d358bfe08aa699c12517f92b4e09284c48e130264384420780ca018c0308ad3040d34c6092889f17f90576304815c9a5f15dc248862307be3102696c57707f2160c1ac86b29a57168400c800f063a04aa694c2451c1934962d681c29a430d441a78ef492cf259c7bc49858c0e34324b8c97114860e844c246bd8e7a1d1c8a186bd0d7e0c224bbc977073e2922409c6190c36204a3adc3dd0eb525e61cc839b12f1003602a800c9a3f3c741a98edc9a3b0dfc7e34b2987ba2ca268dc3a120751a1e1cf8686848715dc12144c58a62131257dc0e707690a8e35e82a294bf0e5c52f42c9838a0b241da468795f6044c343425584aa45ba531c3511f71105e303860918950aae53182aa81ef14044ca4037806e03da121c6950d2e1a6c259841704861642574cae9073e26da0b9c3f902e5133e2678e449a2b15942414a2384220d2a350c577040612ca0d6c3530d41068e0d181ad1dc9259e1a98f0290cf0e5c4b3467986ce22b214ac867022622ea06bc03701ae0a5407b41778366) (ReplayFast.packedGroup 6 0x1aea547c5fd07a11d5649787551299278e248860902d6218461c88e28727278c44d89470726238a327cbb704ee2a3a1c9c3930c9d2d661ef89d10ef92a5e13b8a9693db27b45e98b991a7a31fa5aacd1301520ed235dcc650a821aea3b3c7670b892a365468c3d07b22ed20f0d04d068e01440f04b53967e25225a1cb1d18992c5e1ef8d4f1a0d2bbe82280a892eb25d41a549918f0e3fac3c48b8f192a26445e54aa18c1219fc34a83df0b06176c2924a9f93a2205252dc2f914462a7c1088c0d0e551f1e27e87c693cb13f449349e38306251a4ddc6170c322fe24c8c3a508651dd604080b3017e0c4415f47598b06176c25645a58936287a262caef073e26ea079c32b068d019647d80651181029e1e98111098901960328ba3014d019607980a709e223dc3ac85a50f8a26ac34283d30eea1cf41b391430d2622a4636878f00ca2f0447c40f3814e2e8c3ac85a9014e13c43de85a50f8a26ac0798ab90be6116456f4759814e141447a46cf89fa240a30dc4fd10b517d64f18346814f230405380f288a3146404743758be6146456f42ef80ea45e48b28d6c83e707cc07e400d815604940068d3081e70da443940a785de234417780f3014e1142079c2ef06ea03ca228c99119ca2d521bac5a905de029c2d6821105f60b0c3088b5516a6185c840877920fa1cfc5a18b1713ca19043be8450814f029c17780f38ede1dfc33285c116b1029e17785a901e617d41ba85a901e617d417780a716a517d630882110bea0bec3848a5a81e70bbc079803f06eb31dc30d40f386ea0bbc2d48a9f118a0a3446688cb01e6230a30dcce5119d0dd617785a90d9e0f4c3ac88cc85df0bbc47d4295852a247a177c37505de186c605437591ee0bbc30d80a7111e235c0f2827719e90bbe47b85a904220bbc30d86050c6a1de442b858b1542235a177c5a905de084430d8ab90b160c8c355817911d90bbe47785a905de186c47b83751817293483e437586ea1b3a177c63104222ae45118323024e302c3d1855904760bbc67c49e58422088c32087790e7e1dd41e986cf05f616b416182df13c9302e605859698f30844605c5ad05f6043a228cb6b143611445ae4b7d85aa08ea367c0ef1a65043e15e82c30ab22df2084c1490296042408745a58d9e23e447d88f10af616925d6c5ad04220bec1618be1215e0022195c5ff06551ee632087b881e71404079432f8a660cba268c61f09a103e617f80f8960b0e6460547278a623522077c7ef0e4d01ee077807a93ab19244ea44178c0a105a38fc60b0e3d2b8e18f8c7a94d3181457140f984c203e21b7c24106dd26c663c8b048307188c662412f825e060c0e0497580a61caa2f5cb73154e0522205c40b07420e644d8440b94d20e6c4ba42c19446049c54f82f9081617ac1608ccb19f120ce09288329747140c4774a7194e20e645d1478f824a1e3c2464a4d90ae0e84447499193220e845264b4396860e6c4c84a7b94f60e645d64ba191ae0e6c42b49b797420e6c4db4097802e025c02989a899fb3ee4716840f1f6130360258045181a099a160c2f91446084405581270bd63034866809c851b16bc1088a2315720c8c355872b012e0b0c14682c08d5704bc384828d85de0a32205c2110816332c2f5cab90422099c8bc902d0d5602e42f54137826e064a67dc3df07ba240267cc21117561aaa628c611052235825ddc4fd11e12b9628288ca85cb0b945b849e38bfe278c1954a6b8fe618bc1a5432b86461fcc1f3832a8e173e843858f8881af035c7d446fd8c0a1e3436886630ef218d42eb861b14d6231437e88c294d7186c466449f8bfe127c52fc49d00c5063e0e9852d031e1752524c397111928de51b8a3b07322b6251bc39d14bd17662ec838c931700fc5358ae5073229224bec03f13150b966288a9505ca2eea189c2b30625258e51b8963073225f25c8cb910a022dc2566cacd0a022b1a334c39b0cd1335e1cf89a09853332c1364a798bce09b253bc3af076207242d046cf8c2e30a2098c6cf0a7604c24dfca77137d27064e083a114f113360148027002e08742664c6d98da2302669ca65042a083400d4adf8bfe0c940474a65a09a0d2c090832a9487299456f83991485006e195801b068d31de5a18399149931b647d888f05ca235a058c3210b1602c41c64c55a09a0d1c5bf8c76946f0e841cd8a36962f31b410882fb162d30a630c861b16f1289e51382bc983b1a1436987fc975f16bc0054b95972a234a584c86f06ce21b253ec32b0fe60d1a53bc3a114ed262e53e8399175d25de4bb8b090742262a605c3a1073a25f25e8c2c3175745e41374ba98bc22f42532c397073a29925c2c50312312d5e13d8c1c966f040c0954b2b89d612f2584c331073a25da533c2f9225525ce1ce8397073e299c01f897295ef140c48f4a6b873a0e5c4bb803f14d52bb61ea8b36951718b45454a27944e0afa54cc8611212022c44d4a8194ee0e645d44a7f94f20e645d54a5d873e33e2519c4fb1251128e82d84a292d325a41cd83a114b927d601480170439041e083816e887f2524499843f1211227e24d84ee905b0c7c40dc157170a0d6a409c1c90761154e05b85529023315445a480789fa21e23f9c1270fe51ff64d587fc9003302c25f47fd87da340a3fcc2c7221d1fde080816c8feb125c2a08d3e867f0c9c19f87ea8fe7))) (q (q (ReplayFast.packedGroup 6 0x17c42fb906b0b36091c3398227080911060f582b90582110423d86c71395110615c82c101860bb409985f109110bb615c81eb0c2211d461e41eb858212ec00080c3057207ac02a82ed0a521104106849f14fa16c41e080090385110629489cb0b32110225dc0c303d60b0415c82ed20ea14a42cb80c5038611342d84441818a11340e142ed8a5212e483b8347000217e45fc859c83d7030c15c82c105da07aa000c23f000107ae099849d0be241ac29485f7038607ac22084071ad620ac72344418b3e16c4364849e83d704cc2f8906b0bee14a44dc8343023e049c308835b03d613ac63b859715261f1c3f242ed98160ae2171c92f0a8224ea15cc0c30c220b8c826834b0bf2110416f82b909760bb215cc2e3209a17e4061844105be0b040ab858b000217fc30886190e2e12f407c864b09b22a4c52384630572197226cc2e30882186438b84d88c33030c1a5904d0bf2145c25b8b5b0e861bda220c0c305c64134191834b024e0b040ab858b000229f42fc844109760f942cec5b10385110617184410e2e03e457682e308821c5c2cb444181860b8c82683230696049c16081570b16000453e85fd0bf217fc30884b70c9a120c5aa844108c60f42171c59d0d8e167406182e30a2e03e428f82df0582272c3ff82e30a2e18623ffc59b05c71674363859d0582030c3ff863f20d617b42f989f514b20d1c09383ed05c618442e98a4705720ed23ffc59d018618443ff85b50bda17cc52c8347096e0bb632685d1076a411417647ff8b3a1cbe2e983ae8b3b030c3978bb70e5e1ffc16083310b3a186402a859d01f22dfc42583b91c823e2412480df028e1c2a3ffc72f168e18fa397c2c10186184428b872f042a08341d782610b6a202c2f885ed0be617bc364834714fa12dc32685b109721fe65f7844107a11f3611f85428e5f0b041b1c71916a90b06061861106620b041b18157209a33342f585f9064608dc39782e90b322d6c62c8673075e0ab4605870a8e5f4134191834b024e055c2c5854314fa1cbc38b859d0c320f94241472f8e5e145a29fc6070cd10d8e66680c306c60b0430885990a7d19ce403888686c7085c10780c3058233342cc8673010e29f41e0861906c616bc24146738ce60eba30cc63f0c310d8e28b909106c519ce06182c10b32085c10782b509c20d8c31f861909060f9429c8a7c8c3303e412343638a2e16d437b85f306c514fe06282e908170ad41d740f98fbe2f02061c0c301f2102c29f910f0bbf440c1a5453f976a102e06186c7075e03e429f8b5b01860cb428a851f0c22089c20582468a7f03e429f8717065a177c63f83af0e2e055c3ee86188a7f177c1d880c30e8614fa029c053166d112e02983ee81f3030c07c87f922dd03e606180f90ba20eba07cc3b101f2177c339863f065a147c30881c305724084523844b0eab0cb41234673818614542da85f30d8e31522efcccd01850ae681082b881f30ebc1d880c3060a0bfc2e780f918fe05bc29f85df065a18661bd88d510a6222c1d086428bbf1d54835453f8a2a14442b68c550bf21bda23ac47b0ba220d468b84e08817112c13f40d581aa207a1e7cf7b06a219ca1bdc37b06a60d3c77f437b86f63dd206bcc5307b63092061c0d70a7e177c23a80c30fa6102c30c892b079e255a30cc5df01ae16d42f986192099177e29f85df0b16296c06b840b06ef11d4495891d06ee25222efc1fd01ae177a30cc1fd0bbf25545a9894e8a7f035c23a85df0f9a18fc4ab892b123a220c248861906d214fc69b88d08f9b167c2ef85990c7d1cbe82685f30e5d1d562f98c548bbf302c28844cd923a252449b8d511219113e2ef83ee83e7094c1d740d78c221d543188515065a035c0f98c7f089e41341a585f90be617f40228b36889f08f4198825504c6083410887d305161c2a0f9cbb501af1d54318832d0a2a0cc464a81f3047a31fc2668c6512ea0834108827f07de1f4c013828b025605b47d0870b089e3b4c79c847101ae3a5a266c631065a1454123cbef152507ce67287550c621454196851f03e609fc2268d5883e732543aa8631065a14540f98a93080e009c00b87fe83e733943aa86310a2a0cb428f81f300aa09fc1f784950bbd07ce67287550c620cb428a8c951c82147c3088fd113c60c843e681f315263e242038463099a12540cd803b01e2091c7d447cda0ee2a8c3e687ea93c71d543188515065a32547e88ce50a3e2b8c54984070052005c10e849519f6278a571c1fd15462b8a681c027002e04aa672c7550c623254196851515db2bb47f04ae38eaa3394571802707de2b8c0138c950eaa18c4196851519f3101c5494ce58c620cb430a852713c7233448c89e3124d32563aa8c398c62165a385cf0d1f120d4c3854569858e15a23aacc390ea931fe2f5831f03c11d56196875498f7118c68947558eaa248263bc005207a355261ccc390c7e302c2874c3998721662636c251049e09247a74c3d8ae20ed261ccc3d1872302c31f4c399872302c61e4c6580a601541a54c3d8a22143c61cc7bf0e2d208e4158822981b0d14816812706950a6e14d81d0981715c41d84bf9897203ce1f280f29783251427c892e976f120c29c849f8a5e127c50f84bf07ca047c031c32b00c52ed68b2916f06952d1e3df85988e33033405d90450e311f76129863d209a1f741a546bb968e) (ReplayFast.packedGroup 6 0x2ea464e4095972e2e745ac8b7080a72b0454a8b59206900ee6488bcd15660f6464c40318be617fc63d8450805b0ebc01685f9209a003404a86cb00621b1c1864031848e0caa016c3af001a00b4316831f012a00c424487c5092a3142018c62d063e055c0f0847106bd00b61d78095005a0bfc00083b1039a11e42d0402d812a0034365802d0062125410881f30b3e03b41da8405039a0ecc029827f00763e0426c8f0681db02540168031056a0ec4308902080630ebc000803101da0d1c2f985ff005a025400683b1039a0ecc205842681db003404a83470fc20bcc01683250c5e17cc2ff83b1039a033c1d98401084d00c6018802d0686025400683b109c63154029c50719c100c600082f3012a1f8400683b109c607340678549035215c4276402d875e025482685f3076217fc006834b09c6109c2c5803102ee125417e8c8b0c2203b409f85fd0d96167c22181c3166e014c01d802d1d223cbc7838e311f623e041a780d302a5070e28387c5077e1ff20bbc3af0696413430880ed0be617fc0e180010bfa025400683b109c6109c0bb87c5050e2cda076c3af05e6025400686cb08b1025600680950bf203b4160863903c207a2160c0ed012a0b0466686c70bda20b2160c095065602542fc904d075e091e13080c481db02542fc8347209a014400684e101da18e416085b9025503b604a800d048e1b1c34e85ed0bee002408a846908ee03b2123c0950bf2413412382110657167c0624247812a1a742fc8347209a01442f685f7001a0d8c1068009022a091c28c853f14f9025604a832b075e003431485d30b6903b607683ae86570b045aa40958656333404a8157001a18b418f8aef09d10cae04a82f7801a18b424440c392f221944da4095875e0cac17b830505fe0254061834a812b0cac17f830505ee0254061c9f500ed025617b800d012a030a195c3af18f60bda061d04d0bfe17cc06142f7875e0254006832b06e903b617b82ff01da1682195c09506561b1c17f83e9068631521bac375068d11060e18d1287d300341ba904c865702541958597209a0d1c028812b0a3232140138fd91c820fbc412432b86ea0032176c441173d02561f4800d0a5e2c9c2a182ed0a720cac04a834702ee20ba04ac00d08d214bc5938611024e047c04a90430b7a083c38c40958a5e0f944fa8401006602540cd432b8a720034826832b08022d52176c54307d214bc593800d09361844364849f17f2137c418811f05da1dac1a1800485db165c176454387d215a43e685f50ad21f341f4852f164e15a42a1811f001a126c57780df028a15345fc901b07120eb22a6caef0a5e0eb48cf8d13038611840194543801a126c2c5834b209a1d3c2a181270be617f41918adf00562fe42a6456987d214bc593800d0d92127c5fc8831023e15a431783af05e60c0c06f9029028a1a8c44f85ef094115a6364849f17f2003424d904d0bfa0cac2a6c3d10a7f1e9c1d744e986b611c41d644d986a621ba231c12b02020e3a1f4c3e90905030e28c872b002e058482180c309d111662cb904d04d60c8c11d4443a09a3164191863c8817070c2054431816602f43f6417798ca1162076c177076203b4277440b93ea410a1f4c3af060e291c37843b389c62a9c0a243579066321428f419187d20642186cc5f0189091e234808f004e2c4208ac115004e10c20e8c94b07be247a09fc2d5027d070e06680bb061906f64118a92823318840e840c3819610f2027c2c70bbd0036027800d0ad20d2a027c00d0186048488191650fb240b2006c0c30376030c08c804f0a2234c412380ab0f7e14c409283470bf2070c055840b0019046602780c30376145a027c1190e2e18fc0278b468233046406181bd037603e428f82de81e71fbc09280f285bf113440e41bd823206f406141cf96fa09ba0dec3ab04fe2ecc37d81250e4e1a2425f418b81be120c0138443085642140de4119818606ec02780c315a60cb408c8a9308c62d5208cc597009f062c06182df009e0d5c1d587ef024a091c0558bf9068e16544e585f918dd013e06185150a2e013c3f78bf8809f074c542804f022e272a027c1250baa013c0e981190bf2045c5f081cf08c90b7e0c580c305be41ac2f685f314de0d1c092827e85bf062c06183b309b2049439382df097d13660c5832d04fe147c59343b38316030c1d5c5310a6609fa0c5c18b018634c41abc1bb0a21073e1d583b28317030c0c5863f1a621d520c5c18b018634c40dd848f0a3e1d0c0e1418b818614c42968511018614b4299864b0316073c0c58ccd06ae030c298852d091e27d467c418b8d8e062c1a385f320d6166a0c5c0c3031615321abc0c30c92192c30883a906950b7e2fb849d00aa0b7c1f641eb9146255c46a891111d60d5c49d40c3818607ac6068bb506062bea25dc869129a346c451447598ca021c1e08a7c85db4134137826b06460bcc11d42c1a08a0ec215cc1cd0769091e2da863f0be612e41a341eb81860b0415c852903d6055c826834b000217e41918127038629f412383e50b621b1c0f5858b02ae0d2c06182c1209a091c25c871706460a2c2f5833105da166c62c86730e15110664f89f117ae14fc64442ed8fba0eba123c0c3057207ac82685ff181604ca0f5c1eb0d8e0b040f582b9048e11ec4e54247857211040f981eb018614a430882ed0266)) (q (ReplayFast.packedGroup 6 0x13c4051852b0ff21bda051cc21021a028c24c8aa110b105d60208001021f0d1c082c3150581010601680410d9613c4018800112d20ddc06e8393124d040e0f28cfc81bb181c550891311b624543f1885881472a64493886111c624cc67587e280c731cc5f88c2f0aee160c29b83df17b101060008031022213c4032895712422d644a64031805a00c455c821114462eb4191812700821c5c0bb4041805a0004286850700ca2e844a6886911d624bc30387e3127500c60168031008234d41a34041806200b42948001023e049c08184bd00c60fb437d83c10146002406e80410dee2f942d840dd83ae0a1427186cb047601940f540a3805a14a4018811f020612f40938063000203740518be50081028e0518175008216c437b41038bfe297a06ec11f005a000436587c507a6018c032894d114621a448886070ec9018e1f28062806300b4294800109e21434018834b137207f41e980dc8083019402040dd92d2190c25d4031805a14340188001005a019443488a312d211ec4a689110c0e1d5a022cbef01b900c601685070a1a00044b4803103fa019417689590536354c6394031805a14340d4402d805a08fc3da87cf0f6e1e942a787ca805b00b40188ab9064231e41468482806300b455c85f9042217fc19085f3048e31e45118127006241ac0c44031805a288c55c83230fe612e455c82110bfe31e42fe8483006216bc087402d805a1f4c016804502060d1c2f9800104a5040e65b800100ca040c5f281e50209040e00080650c22079408281ab1ad61c5c10a812b20b6040c314848f1f89041664288a311d623544ab8dbf03f501160168045069607f400084f112d223dc5508d53123901160168519020a0114103872a820b00b465c85110a3218a412682150256041401381db013602ec82d860083b7184400085190256144431481db02ea416c59b424d842e14641188cb90a2218a4826872b0bfe005c1268389056a40a2118ccb90002078421e8343039f032405b81c2805b073c000802d05762f9403282308577000401682bb068e0c542f98bcf05810b46075800c858301940f288a311d625344ab86070af90aee15d8215005a0b04051847f01350b0625b84b90576083410a8a7d09d600b400081db0c2232dc0ba8701044e0b0428b8a59179e17bc53c8bef07a2033421742c180ca18e4118c1e5114623ac4a6895712a609dc160417583562f6c1be823102ea268a15dc001005a019482685f3179e0aec006917901d21d44451894d12ae254c35882c18c3a33d215dd04d069617e425b86110e02089c137402d805a073e19082190162047c0648168805b00b400081fd039d00b6000904d0be600b4129d06b00ca23fa016d04d0696049c129800d22f217e430885ff0be607e400080e9064602e411d87a30b2e14242a981e5005a18ec3588f9284a74134191874f04a629aa15ac267050f02e411d425386964134191825304ce2ffc11d42538bfe12e42fe8031890631ec0188d12849b01dc27742478c2200348bc80e90172000a10bc5110a3218a45e7420784c6143a0f9c54710ad07b641d894c83d30dec460416982d20e3a0e7c1e511ee2c7447c41c99c56103c7db41c3861e36020d4c127209a062619181778b2e073c3d1404192ae21a4497893b11d625344888041114504fe4978945124225344a986c51221037668b83d0818727b4625404f907e093201dc0c310d20b8c49d88d512421e84475403188560f42016c88b109e223444c854f112d00361a2902d008a0d2a001c2d1057500060018001038a013c1da400380020d2c88183b50002000c1a54001805a06ec0068001005a2d3c01d803110160ebc2e9800102ae00340168b4f007600c45a3880a807700b40009077007604fc1038d248077184409f80dd007503ce2cc880a80770004551831f001a18b40168b4f0c2204fc3418159007600142cc880b01e504fe17b800081e714642cb81bc800300b40dd800d005a00042fc8347024a00c440680f315720456666859881e7003401680010bf20d1c09280310242413432485ed0c8e17dc0798bcf089e27d41d88189001226a408a40f3801a00b400085f9068e0494018880d209a0ebc1308440806314641ab40018002333401840ed85e20eba06ec0b30182066a01dca65041e085c00d4031800200b43088849090500061d7802d001a00c401d80dd060a0c1c00083470242113c076880d0a3218440de87030a66089a000c02d00020374018830513ea29dc06585f30bfe2dfc01d800d028a03b44068519150e1142076c5d301bb00c401d8441001a0cc411e82f304c220341298c850a3207b47c4870b1f42282479c82eb1f85025655d80ed172d014e1ed8c1e807700b429881251a6232fc1a38c6501e60c94189805e80630004016800d0c2202ac1a5904d14ca046c2ff85f3006200ec2008a76807711442da85cf075100c6016904d0be60d2c08d80ab001a00c42da8599005a00340008a6505e60c0c01d84011026037201dc02d209a17cc00680010156162c532834b023600c418182f304e613c42fe85ff02220b8430883b1037e072427180cf075213bc235853507a20f4c01d876700a602545e483a5080502563038095156226441cc8bca812b2d64546405396d22e2c5ac8b8e807716c401d8053012a03b456b83990aba21045ea40ed9892) (q (ReplayFast.packedGroup 6 0xb401a8a19016214b4308832105ea02e4320800d0e0200c201ac017005a11ec000801700061844016803504220854508804100be16543928bcf0be60d1c08d85ed145217bc2f88be5041a0114539809e80bf0194296875100d604941a380e1062a053c4758957114619bc4a94041802e00b423d8001002e1b2c01a800300ca1d440528211142207f413f80771f1a02a402f8347022201dc20b804101861d1435784ad092624ea02fc215042214b4192834301c2025402f406b84fe1454196808e806b000c00b852d005a413430885f906460d2c090870100d500b601683210006000400b8ab90c821844032838f0162058c06688ff0d960c7420485550b620cbc6b5892712661b8c4a3402d8006005c0168cd30d3a0304059800100ca00343f2831d03ca117405f80b30042070c0fe80a2805b005c07786cb004e00a400080030a5a05240828a2306960d1c02f828b03fa17fc2fc83150be616d4603831d04ae16c40a2844908aa037408684090792032c842802d1a3e00d439d851d124624cc49a82a31229041600b80ef0d9600040018cb7020a2ae40f281ab063a16c40b385b50be217bc22687f882cf005c077810500021b2c82681fd03ca009c0a4802d209a095c6b58741079d041600b800301de1b2c2fc831d020a11342fe85ff0ff1051621c8c7317e2043c3048d2e820b005c07780030bfa17fc3658125008b09fc02240ef9ad6000403287510209028e3ed8b1d0fad027e2b88b56812b027c05b908480d7035c3d182870019005e001801706422ae401f406397d21a3460040178006005c669800114ae14cc06080b30909005e0008003012a03bc00b806300ca1d447e34063812a000c308806b0a66018c1e0814480c70254001802918f2000400b828b00ca028c2ca8d3100c63ecc7ca83df015101ae001809518f2000400b80a30b2a184403583c107560516004870080d70194698806300d63eca051c0010b2a028a048c0912101025601480170002000c2418177012a05141e981751f8d051600b809503123f1a055c5770b1a0d642c240958906000c04a83c100120b7a054cc53152e2ef204ac0031a620694241802902ee30d400080dd01522a0433b80948153005c0d28fb30006120c69881a5005205dc61a800101520f7c06e81668153069405580170906000c2008d31005205dc1ef83e1015207f40d486a7168502a60b880010b92009c014823d039e38bc0a280a91e0a067c7a440ab800634c40148483002e05dc0d280270316043482681fd04ae02ac7d981b7012a046401640ab8292144424780aa836f12842ba858503531cfc3af873d22860f7c2e082e48317000c2418533031506960018029090605dc000818907a605d20c4c0010006120c639802902ee34c421c83df02e905de10886aa82eb31cc3038bf11836205434a81750c0e19fc1498a7a82eb25f433f410d8bfe2a3a00bc003002e04340048175002e0694381410d810e0f1c66940178006005c086800902eb1f0c6b5406397a62e6455e8063189505a633f82750a4a1a54253416794e2198c3cc838b0cad043600b80031ad604340b0ca6f0bda2f3a086c0030002005c0438cd300ca0f0469887511ad616ac28c8c851b86207200bc003002e35ac077cbe5179e17cc1a38125042d005e00180170906171c3c7827f05a206f2055c37b0059005e00080030f7a334c00b82110156146200bc017004e000c00085190a2e0494698853101de0d1c08680e10be613bc0d281b908ca077c0cc410d821a05143cf81b681bb181c06e410f969a0e945d241058b2e3f1a03bc06b00ee312a020c0650ea2010206ec6091b1e193c62340d784de2df4135404197a62e6464f831b0081023e7d7808f1f21030e035837107f63282047c0d700d6193c03bc3db07be308a035c3dd07be305a031c5e1193d01065e9857d157900ee2bb895280070b44001402d919e2c74466400380060c8410c858b042a118c0018219023e0c8455c802d02d100c666a826c805b03240584003800600043de4003800200b43088031008200ec55c8211144631e42ff85f90be60c9439589750e2e340c025800303ca018c1968b4b02c2023a031cfaf1c56103c47b8fb719f6101c2d7852b01b9000e38b872b00961844504810d087a032400182e103ca2e840f9841700c609f44ac406384fa2bda01dc04100760d1c2f9906b0002043c01dc0311a060004020802d089600ec31f8be50e2e08c412b86cb02ce07a201dc0010062340c0208063021a01ac03b80650ea200ea031c0010062340c020802d00c611ec23c8a39195a030c0f281050ac61fdc0f9832d00ef01dc27641058c221c0403b81bc81870004018810503c1018e00080311a0601040168231018614ac2b1806302e9030e000804100620794016841712d215cc03289570a6a030c63e892081bb407c273845680c70cb4336904309d9010601880411446044455c85f909e2000401681770d9612540318ba101ba10fc4a3406398e62fc40318577143a337c4db4177957217e4000802d092a13c40bacba102ea1bf44a6417597421bf45508920808300b42b88040821b06cc1d940a380ca1d42020c00112d213c4018802d00820d2c1a381fd041a08542fc8325005605d436581e5014605dc295810d07a61bdc81d8455093221820bbc6cb03ca17f42fc85ff12d2) (ReplayFast.packedGroup 6 0xe744b6417382e6075a050ccd715a901960508064847f14f44e740a180020282118c6bd0d4d028611f80a1046108fe05088aa83b701443798128814316a4050807f03fa076c45c807f03fa1a9c6a9873f0e92081c0a28ccd047d076e1cf9126814321441b3885280ff01fc47b807f0142076c126815715d10936050815700fe076c3b88763084213120edc07f03b623b2108cbdd0edd076e03f89ad11f1043e0aa8bda814301fc530807f0c62000c664407f80fe0284087815710210286050810f02ae01fc126836b03b60e8c13888b90422062a0edc10f03b60284126815706d626cc143839b050a2b82143c1db021e055c126836b014226cc4c382858c2a077e0ef85c084a725fc1cd8ad8849b028408781db00fe09341cf833912c227244af424d82ae256c503839b13fa0e8c13888b90423303c6bd40a1821e055c0ed80a1199a06ac3f5845f0761077e108876083b701fc05081db021e055c6668a6903bd08462bb86d10dba26f41b841df8c0a198c3af81df06d622ca0efc5c11459076e03f8605021e055c3c686d1049a0dac4358cc71101043e03f810f040d075e562839b12f5073e0ed81de839308141524127800622ca03fc12703920284001807f0a0a27841cf8b2e839301fc00181270ede1dfc33281cf0392170459c41c9873e07220e7c07f0006049c6668970824f02840e7807f80e201fc00180a1024e01fc28280a1120e18143c686d10142075c5a8889883af028403f8003024e141400180a10c0a1a043568afd10be29040458afd07ba10ea03fc64301421dbc3bf866503ae0e7c42f86c700fe17044e2407f8ede1e0435c877f0d2e1de4366873f00fd075e3b7877f0cca000c10881d70b822c0a0ebc76f0ef2000c0eb4211999a190c0018144839f20ec32140a184a6028430281cf06d62134442839f0475073e10881570142094c408860511761d243a98663039e077a050c0710422055c0a280a1050e08440ab8285028a28e405082530516190a14dc7f5112d0a464e384c90d650a364a88cc711410a2e318861b0d9e422c04582050b2e3a02142c21102ae0514108815701420a12123c577155902861088157048e04b414587931532016c3f080a0851708440ab81450422055c123828b19f6190c037851a8517316c3214253842233340ab86c704a60a2c02281aa8517094c408863105160dac43a867314e90a2e32186cf135a22da129c24704a50a1e4f28642850b1b0c321426d92120f6c48c4253828a32bc54e424d90da22dc3308888848f141c60e4211842208de00082068423084400182368423084411f8605047508fe0018b948477198c3a4423780e20512118c367118508be33c88c4842b05143214211821e0836363820683f71dbc0fd8778840f33444528b0883f7070c32141f3897e200466e84bc82ef27bc0bb40dd8aee037200ec49d003907b6320833283d7181c62041e98c3e33b209bc52d026d041e08386e083c3262c4bb41df90a20e6c45341db873e0e5c42a41d78e7e286c45c41cf91720e8c1388d7a839317044f5407f8a6e14142ad83dd143614ec29e843700fe10520e1c76902b1070625888371a1e217203bcc8f06d601da0decd0b117106e63208327198201142f78782808b0c9c1d185e5008906de0d9816e8357258c582839f10cd069624d81cb100206920d4c6851356126c28381a58da62a2c094419f99960d6a0c6ca9d0a02315c585418b8d6e22120c4c505116505de16d8a4082eb28fc1d0898082e70e7c1cb898e82cf0e7c1ce896481d303a4161415982b20e7c1ce896a82b328ec1d0897e828b05141cf839d109d051644483a110a1049e282812712de0e744c1412787420e7c5204125997a22e208dc8fb11f22c5447e410f80020382086c7e70381041e00186110df1041649d8421122103e653088fe81eb1ebc35340ef919a0da443f40e19a8e000c43940dd8c4a08a457a8660818715e42bd8a2e8163124c0c640ab800608dc5a28c2681530a44826820f14f90296509887c8147141444c407790fa13ec43c40418a1a41d2001c00300ee010204fc3f901550106000804111fd01de315831f06b62c6403b40958a8208ba020c04102b2000a031c1270f921fca022c107071d01060018063169e0c7c83b8157041a0104001831f00c602540228157041a028c5a7800112d2027a051c023010e15fc0048782813f41dc106811f0c5a0c7c308809f08ea00241eb409f83fa126c278831f0c621f1425e86490f0615d415281ec812b01140008bba805b28cc49f402b823e049c308802b053e00b2031c04500060004091862d1982000c0008045024618b418f904d03fa2e14031806b14fd018e001831f209a07f4031406b96420db2031cd53054a15dc4a7404580d6018c2c581fd00062d3c0008044811f274c2c2407782ae000a031c003063e41340fe90770222000430a86350ef21c44031873f0b0a0dc42ed871108522faa035c00100060c7c82681fd00d62a0483e8617128d01ae03585d70c2e29fc152406b8c6a41f43bc873f15020dc453f4045808a185c4e0864280bf15dc2c740458c6a1de439f907d137e0dc44e04041871e326c0648d08806b033411d403189e203d407c402d824e2caa00bc02d002e0722016cfab1c4a10447d7401788261034713400d9346043c0b98bf08007184400180170a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x18e27e864280b3003c5a79077022223bc4798ba30421015644788730cc223e200dc01b0c5a003c18f8003000a206a015c3b906b5006e0078bf50ede1de439f831f209a07f41b888f8801f0014303888f001e23bc00d88a9073a08143c682a5207641842ee84a90681003e0158005111e003c3e283d300f222a2015cbbb0037001444789af1151003e47a850511e623d429d8446800f1b9c3b04005800e001405f8157000602f418f801f059e0d82002c005000e055c00180590056003c2d7801b00aa356416480c48037055c107907700a20c7c316815b0c22006c65b80c50d06043202ac005001e11ec00380030c2a00ac0ab81fd0246149c08d8882801f001c000802b000e055c10781fd20ee014418f861100b223b430a82d1018a015400785750b0a1a543bf8ba30edd0156318832d165100ae003815720ee083c18f8059000a0b4406280010a5207f402a84f1005618b45dd4005800e0004003815703fa185400285af11da01fc00380050b5e192c3238157041e07f483b831f00c601542788bf50c5a00aa002c00702ae41dc02880030c220014042801f010e06943ba80090122089c29787fa8123001400381570c2a07f4476807f95062ca2002c0070c2a055c0fe9077063e000c3088059000a2d3c031853300fe18b440e8785018a067c631407f8c62044462180fe80c7001c30a815703fa01fc4764005800e18540ab820f03fa41dc00280631a0605043188c4302f9018e0ab820f03fa41dc03184f102f90016003861502ae07f4476800500ff31140bc4005800e055c10781fd20ee014418f861100b229f408f805509e22fd431682d1018a00141eb882280ab18540be4007800e01540dd81c300fe2a740038ccd0316140c143407f80b2001c66681c3031601540de80910b5e01fc0fe874d0d4d024630782e9018a01de1d881d500e901560038ccd026a0b8417c818b02e6185c02a818d07ee18d202ac007026a0be40b98577199a062c17080550c6214c42e1875f0ec21cfc3bd85830ede0f4c018405580aa001c666807f01220b8417c818b02e615dc2e1875f0ec21cfc3bd85830ede0f4c27880770b4a0632048c007199a05fc0c58173012206341fa4091800e33340bf818b00aa01fc0b9852f039602441fa41cb80ee0fd20bfc05500fe16bc16180591755015602a81c303fa038404781730dde13c403b818d0c5a126c298880102fd070e038800680ab001c02a82f9026906960428081057d01560fe86ed02e61bbc27880770c5a063430781cb03c6126c324805503dd05ce440836b116d04d61d78006812313c40d2401d8b2213541128134800f05cc00e863108de23e400388fd038623bc281809083871f141e983ca82ff0ca403541738c6223e447a850521021de439f853711da16bc237805902e623f417d8bd111f223d4282861702fd05ce28283f4803b007447c8577177605cc23d83cd11d905ce5dd88f907ea23f200ecbf500b223e484087790e2200744778d0711e1007631888f917ea42043bc873f0aee1dcc4768517003a101c0b98fd8835f0c7c00f80bd17c503fe293866701fe2fb20bcc52702f224720adc31f209a083c83b8d03028103fe34684f717e5016631880590b35023e0108011043d016604780ff18723334003c47b05f616b44768007057a0b0c8bc826700b246dc5f088ee800f23e430b85ad03fa001c47785031651001e109820b000606a42838007078a002207fc07102b616bc47a850501fe0bec47c876f0c2e1dfc34d817f058645e41338225036a23ea0bfc1fd02fb149c47d40ff82b616bc47a850511fa1dbc3bf80ff11f5056e47a88ed0a0a0f740d7408f811e056c5338bbb02fe16bc3b7877918720bec47c8af111f5056e318815b0fbe023c0bf817d0c62145c28f852311de0f7c61c82fb137623e438486350aee07f4633417f811e05fc53388ed07ba2eec0d7c9df11f105fe0bf8ccd187105fe47688f50c7607720bec26504c61c22047c071011d056e6668596811f18c42cb808f08f6056a0b9c3f911e1056e5dd863b108d023e47c8577177601fc0fe808e82771d2c3cc829082730004032820d03762e5414385051399049614189c3135103de2f6813881c300a409d40a184b20faa032c06501c216a4032c00100ca03dc1b381250311019605080650c86075c0ad86e51729056e4d98ccd035503de07b8ae5024b0004092836700ca0284297860f0c0e22c4428866902b6229a092c065014214bc3078607024a056e3728785172a05140b3412582e6232432286a510a622fc3fa815502fa231a07bc065014214bc307824d0f0a0852050c0a1046d035632286c10d4a198c3cc81551a7e056c1c28ff102fe06bc1d380d481430284001822e814304940e180a106ce03da0e1c76f0ef2000c3218ccd038504963b7877f0006019414281fb0b5e2e5407f8124850b11ec032422f8a0608ba126c61502e641f20ebc76f0cea1dfa0b3c6070ced03de3b7877f0cca170400188b90c2a304c58940a1800602845c88acd02ce075c1cf80f71331059e30a8167049a293c4228a548143000c30a80650c0e1dbc142907d0efe16bc05080ff11720e7c4cf428795d60e42142c0030c2a1dbc83e877902ce25ec6358a3483af01942d786150c0e190c33f8b9101fe075a126c6150526075e5c7884516dd05d60ba839f02ea) (ReplayFast.packedGroup 6 0x28e537827e8127187430f8c2c80d7181c3c4405990161cbc011404f917208144fc404b801e00c201cc1b7031500ce0198c6d1a52382a019c24b0482093c70b4031814621ac10188888047202c2cc800f800a003c3f2800f000618ac0118829006241ac278850d00661a3c104868b16b2048a011c0310046000c315906b0a1a13c436580fe806332ec29c800e804732ec306800f018202fc05e80b3003e0044001823d069a41d481680310d1e1b2c28681290f161a2c13c819b017e03042db808100b6004401183ef0042020c11080391bfa034c7578ea302a637f2018c071001e32ec40580bd00620ebc12d818b0c7217342414031801e00440018cbb01061fac05980bd003e181c09481d90cb200c4022c2e104f900c6218800f800a003c65d86c711fd003e0078003000a00c4022804b17620c9c4ab804b176210b419c8af880970e5c57c4045801e00c40198045000622a2022c00f064e18ac19c806b11f100ce0018a208063003c0018005006201140388032808b003c01880030d9606240dd8071035500ce4d281bb13b62632018c071001e00c43158003198207840bb8d69006628da018c003000a269408f83270fd6053c0188b33168226345258b3d02ca058c1b08b2d044a1c8c1b6875d1aed00c63f5814f000a0e7419c8ab5157e0dc455587230e79003e049803100e2003c002860700b233043168044801f003c01881bb006201c400790750a1a000c0028607009632c4561861d0f1a1d2c2e586d1009d012e83a850d09e21b2c0018aa10c0e1e3436e80af00fe2a441238a88801f00c4363800f00e200c2007c04b000a181c01f800f00b31e1c349895711d61f04451404f86e2013c02f400fa0ea13c400780030c0e01643c686d1154202bc19e8d5306e23132057c8b916260a4c51d405980060162049c6c7006101660498aa10c0e198c3af86030c0e198c3af80590b02170408d40938c0e09d46c28d0d1899013e19e836e8097003c002804b0006330c642892107be09d2025c0311016012c0c683af0286096c0b7404b801e0b2c62180050c0e012c33e804f027e14cc34086af0d6a2484150893a809f06fc1658c430cfa181c0cf404b8596144c6218003025a330c2a5867d1da1003e0078031006718e4019880b076241140b481b302fd00ce409880b0b76062a007c031000a003c1d186c704e219540b38ca2801f00c436380050126013c00184830a5e165c316860f069a35ac6f784a302da3cec4ab8d850f5a0f4c20d882f0252012c01986070cc61e643c686dd0b2e35ac6f7849b0c1e000c0fc800f015e3e8c417804b00a2347474c8f69053229b2027c0050c0e198c3cc804e8127001430780310c0e0d343c686630dba1e642418d6b009e18b424d81510b2e37bc251809310264212049c5971ad6024c79d902d015e0be46148670815f35ac6f78003047a07e408386d91f463da41bf80af107a06d45eb419f8cc641cc3cc89c7192d003e1e9800e831b0ebc1d890450f65062e1448cf08263000c098418980e201120bfc5bb02dd05a63d983ae826306ec0d44095840a027a018c031012a32ec31c8167123e32a44aa4095806218ac001809520d613c428680fe812b00c42a5862b0c7602542fc85510b6a09741ad40ff8c0e23bc47d88f1115215e430f80fe821b124c086409181222052086c6e9106e0cd438a86950965025604a854b0c7623d42bb8cbb0006181c0868167117624b4315860d07f2132c18a833518ea0d6c7b182571fb9043630383811245025649f81310c0e24a427c907a80630014001803102d22482018c031012a1f141e98507000a254c2bb861d102a1cf47f58691138e1acc02f853507e50256002892f12a6188c3038095127500c6002803112a604344904031800a254c4a289ad11da14bc49d853b0c0e34341e9803120f505f61ee86a90a6d05e61ee8d8482e7081411841698c0e05a459e83df1a1905a61ef8134828315dc0f5409181221d1209ac60720761e3419e86d10e261d62091c9a704a5047e08f8a4b07322b9a08fc39d072e29b208dc1c9152904361ef898481ff12441bc815c814f1a4412340918d5e12ba03cd1371029006e3038275067a05a2007c607001e343455f400f8c0e01e46868b3c800b003c00080a70122316c00d800f014e06ec0488005028a18cc30386810f1a1abc07f889715fe224c2498059095a0cd42c086de81ff181c33f8695040a01e402c83710952246a048c00f0036001405384f1037606a40dc81ab0a52181c0488087111a225414d884e814f006c00780050c8606ec0a240a3840a35e2048c8a7115e21443fa88b0805b181c1aa401b801e00040168c45012222cc0168091000a22b445880a30ede124c29d801a8147222445383990c8502460168005135e224c44b864306760842043c20500f20a5c02c402d812206240488087000a051405184f1040a01e402c83d302221c7c0f1802c8123021c0028214810f021c048800501450246043818909e20e741028079014e0162043c00501221dbc32187790efe1e0439f86650d7203fc5208087147d03fe0028a490b821ee41464091800a00fc00289af0ede190c3c0817707321ae456d80878a76156a03fc20500b3181c691401b864e2622007c00f0006016400d831f000a223c4398a4d040201fc62a8bf70f8901fe00288f1149a)) (q (ReplayFast.packedGroup 6 0x2431f85710e4a18340208479019602ec066800314f20c3c05086f701ae09ac15682b701661ec2020c0bb0a5a45e41a2902d0dea01d420e804100261754040860d0c7e1c9407f808482470ac4425408f800a179c53c83f08103023c04040e7a2f20212021c52d05de45e429680050086065c0d880e7058e33542ec8268823f2a8445a40ef800603ba08dcc111151024e2bd8092822b226c45a81ff10fd024e13b831b01250436229845d04f50146096812b00a2162a07fc57101fe037c2418533032e11b484240ff842e2f3c2f88bfc80f715e403d40c7840a2bac06340ef800a03ba07cc61f15e502fe00288c7017e000447840d981b24322079c9271252244c076c92d01ab0f7c1e5408f8006023a060c0050b4d02fe43c8365115d02ce0fa838c816315642d68a26802b00545ef40af9a42259a054c05f0e7a205202fc6211fd61a44219834f00bd024e1d28382811f001407c4085833206540808b888103001466440798c0e36146a9867f07a607f434f812e80c701e44e340558c160e7c33f404f914609dc47540458b5a197c03a83010585010600191650cbe01d41118349016e039c0c8403b923e13d4496402d8812101c05d813c802330fc451400f873e0102002c0110002001447b802d001e001401d81151015010629d823e807720444a6402d802201c4007c00511ee00140168811008200b400781bb000a185425286050aae25c43c9803b124e18b445a87d10faa2184499833f0926238c18c80d4808300b40078005123206ec002803b0262249a01dc00512e2018a016c00f000a00b4365894c805b0044002894d001e06ec0078005008224640fb8a4320ea13c43c9815d124d008e8b180e3184209ba007c00f005a00443638023000a252a01cc61f138e1e74662400f801e00144a640238046001449e402d800a2042011c00f000a008c59d850507ea2cd2011c00f05a6001401185051299008e011839d0ced008e55b83f51579008627f853d0fe1007e29e880e801f001400788f68023001447b400f801e1cbc405400f81e6004483a850903ee13c400283b1037e003c52187891279004640583af04b600e41d8400f8c12182c5864005801e004400288fe801f000400740198c0e1e1a007c00f0022001445e400f801e00442378019199a003c0088005110e080c451839d00760a9200dc39d00fd00660088005003225640088005008a254a00cc011001e00144434011803202f400f862b001e006c18f80110d962f8a008c023003e00440108157043a41dc0958001017a02040428a57183211c43cb40238c7218ac0d7401b8032004400d800f011e02cc86980bf0042202c01182350057174c019401b8032003c3d440198c56006c835850d0d96183400780230032013c015802d018213c41ef816b09561c5438786950e3601544798093115e1ca445b40938d4223e202ac5ad05fe045c89588430ada1934096919904f100b6365800f0c5641ac286801909e2030401683df09561c5434a84db15ba1a84552402d87be12ac38a870f0d2a1c6c26d802d096615dc44e402d840601543948a3c8057003c315801b0d9641ac28680230032013c278860d11de24540fb802b0b5a0bfc08b912b0572210c2b3856d0c9a430c07684610b0d00ae054802d0056125c489402d94762c1c5878661102e1ca2015c91b11b60c64049802c80330c7c01590770032083c0ab404f80361b2c007862b004603fc058906b09e2013c479888107be15dc05784ab021a1c3c500871b0e51013e31585b520d6333436580b10a1a13c410d816b023614b489580ad0b9e1bdc027841e82370f7c0e087150d2a2054502881913ed03fe315906b0a1a003c43b40c18926124449140a98406317203dc2af05ce168a02ec3e3026901663bb8d06803b080c58b401b8152006c83b801d122e0444315906b09e22d644a0401d803a02a400d907702ae00040fe862b0596008c2d6906b02b613c447782d102222d641ef8937099a14ec40e80990aa211cc03d89d4808b18740ef401b803602a402288a90c5641ac27888ef11f20f7c35087450d5e20dc4794045801e21b4315906b09e2003c43b83df15420cec19c89d10b11006e00e8ccd0152003c00d88f511fa21cc060805d11dd006e054907509e207dc02288b300b2245c1ef801a808b003c83a84f103ee03fc02288bb20ea13c402e88ac820f14942ed866a808b080c022891f11d20f7c1cb903a808b01141cb88db00bb0f7c3b686ff00ba106207fc87d01fe27fc6b48a0681ff21dc4388397154102a600e800f01fe0c7c83b80a900520c7c3158639003103fe00e862b001e008c0f68ccd0c7222a447a860711e223e446b85770632132c47940af8c3a187c512406b8ebe2efc2b04059872e2382022c60700d606fc02283b480ab3464522404b9a0e090c38a402b863e00ac057834916fe0d6c167835d0192051a015c31f00550076025862b20d613c400e8055122e24fc1ef83710e8a1abc41b893080ab18e4492893f0c46027a00ec055001e007418f8c55063e18ac015c15720ee0484015401d80b218e4315801d20d5015602c862b20d613c402a888f115223bc1ce8aa080ab18ac835863911ea0076278800f11e2015447c861f0a7a1cf42bb83f90e361a4400e40c189fe23ba025c1fd02ae012a057ccb900330d741ad819d0031) (q (ReplayFast.packedGroup 6 0x5ac4714033800201e483a88bf0c42011405081cf073a313c29a9057006623a2022c8e7008a236c65488e2808b029c05080bb0a5601e428688e3010e01e4019804511d102ee46c88e702f2238a053c00111ad02161b2803081071a9c619803100060814050407991d6001445f836706d20166050800300610116022803300b214ac16c85af0dee16640624059808a01c4306852b0f0a00140f288f920aa10ca022c0450d962252022c045112601641ef881511390116286889d008a029c39e881507a60b3450f4045913a22441ee8d2c806700cc0048595006200141b2888a806718342ab8331000a014436585950062020c05f80bb06ca0bfc08b88cf008a0fe401980e1080e13742b78820806321fc0188079010a21dc43a80e300ba028203cc0e3008221fc440803110ea14dc39e86910c7221e40c188828063038c042887f0c0e01e4018878d0da20dc4440407980f22134042887f0c0e21ec44185790f1a0394002886e81cb038c050887f0c0e19a414e8871092619045d7887680f3038c050887f110601e44f9886a80f321fc4418579010a01e2040c0050101021604280e3800221ca042c0a1073e0e5c426887101ca021443e887f0c1a0cbc43a888301c61ee407340e381c621fa073c87b02f621da072c0a1073e2134296839710e219041ce886b10fe02140f38c6f10ea220c071c8850af21cb206cc001014103461ed81a6810318c404040cf800a3042066c0050501024e1cc8092818338b41248f78808b45bc02240bb968a15645ba40b98c160342059c341000a0c5c46a408182720202058c6310081028645b80a1016218e405988b3115e32ac00f40b3814202c428688b5116e02cc2f88629026622bc1e98d2c816702845d380b1816222bc45684e5116a0f7c05987450d5e200a059c8b5115a1df445c40b1814222b445a80b113d20682052c8b3115600f445e88b702fa0292030c3e30aee2054030873f027502c636588b2807b18c401e40a58c7222ba051cc3706b22052050c8bd007b00f4040408f99620fe461d408b820a255a042c0810002010203ac9c70f3a06d2018c0310229016e00288d480af2dcc085810880a300240288005128a02945e2812680a300e400480050b6a17cc02883a511c20e341c78559141202ba028c0090b6a18a4492893f0c7e0fe427884330f361b5c2688930807b001409c85a6807300e4040800511aa04e44664039800a2344002803d030a231c00488cb0a7a00e4467403d800a2334004850f00470014040813911a900260028057001223542d98725118e231446783f916020f7c466400980ae002401188690b6618fc39285b510b613c442c861310c60fe443083df1812150442e4023804600f42d9872500a2242c481890119b22422028c03d0b6a17b429581e7007a0144004814500b61c942da86130c7e13c42d9808500ea246c658815c810b244c550892680eb01d44498095123101d61fc81130922010c214405b8c7e13c4392811f1159014601e85b50be61c940048005000211ec02881e500b5014610c838f0202014202dcd6b1f8d00f60408001010201040388057117a228c4a689f312ad008e011803d00ae02046668959129a0f741578956807b008c21a803d0b6a33342f6863f001200142b584811a4a020c17d80b10dd500f62da86130c7e1c942d9843501e6345421a8bef04fe00f42a0805b07f2415c0e88fc880b7246c1ed8fd4807b248c49a891519b224ca011c0570046228c2d98725112a224c44e8d270e2a1a5429b889a804700f400180570046004404580570eb62532011c009086a00f4011800301160e843928c03025a016c04288ad067a23bc33b8074810b00240018725025a022c02d863f09e216cc1d0811319b622ba03ac5b50c2618fc27887250b6600f400180750d8e247a03ac075115e22dc1ed83f90d32302203ac31707b61a1a01ec3a100ae00f4042888700ea1c9435788770c121a02042c1fd06ca023c2d9863f0e4a16d404284f11662336c456408f80ae020400088bc807b022c21a808f00ae0024304803d110e1c9443b403d807a02840718cf68143339c6108d6e807b094467b803d199d023e04583a1086a015c00482a70d020b84357807504a2091404780a1007a308470a40a19d0209546fa408f880a197c7424075910e16cc39288791a4e21da02bc63101020004004800500ca0302021c70f1fd61c5434d8653069e164a004c55702e206ec04085b3001218fc2b88565081201d416280050192052c05c8043068a015a042c0bf000622ba02bc05711e21eec47c83f9099e3f747a681a30a8a0362041c0050235010e0dd8081000a16d42f9904d023606ec04085b50be6413431f85710e4a14b402180e704dd010e0dd80810b6a17cc03a80b900120bd481182d504d61bd4021800503ca3f1a03ac005001206ec040863f0b6a17cc2b8852d01ee021404180a1016e03c407582ab14f2023c0808121209a01d484240a1800a14b400481bb010218fc2b885b501ee021404185b30e4a17b420485f3019e058c0508199196e028c5dc844d0205028e04080050ba2028c53c85e7080a1e5467e40a1a2f2061c2298347090e17440474085832a3294072810c8083001410383b7117900260dd804108f2033405d800500120c4411c840510e501d6091838c801314b42308081000a) (ReplayFast.packedGroup 6 0x6c139803b002e006c0168331001e00840dd812d0055008600b801b005a09cc010402b83a23b22010c6bb0a9607447e7401b805a0cc483585f10c7e09cc83a8595006a006c010848f0982012c3f486ed00c200aa010c01b008600d4101863f0b2a00b4198800f20d617b42f881bb0266018c02e812d04363ae42098df68037010c01a82030c7e165401683310036003c83585ed0be209cc83a8021037604cc031812d04363af2010c365017e232c0be80211186287c4624035806a18fa021c06d0c7d00b631f8043005a01b683a8595119a0d9443f4043805a005c4a5402d802e00b483a88d3075e174c31f402d8c7e0d9401680358b2a00c2016c365062e006c2bb83d3002e003c442802d09661d1c35f834100e20e7400b88a0805b006c2bb83d3067219aa00bc01b002e0f4c01680a904e6249c01a8541126500d601a8273124d00d600d89c70f361b7436b802d20d6184c32883f900da1aca016c01707a6006c1e590751199007e2268482802f00b483a906b001e005c00d801f006a17c45c581bb0266266c5b5839f09ea057201ac01b07f2005c2df906b0c2618fc83a8095196a16642a0807114a500b600b85bf003618fc13990750b322ddc0388c7114a1005e2df860b0662006c31f906b0be209cc0168035002e007c02580811ad219dc1ce8071153500d6383863e805b0cc400d800f0c7e41ac30985f104e600d4016804b122e010c630805f96460ce400c404387f2010c03a404b815a012a00cc05f003101d627a8c04805b0cc483a863f20d6006c1b28035001e17c413981bb026600b2036c3530bb6135a016c5bf066204b4018865b005a097403683f901e501b675f83531d3d00d62df801784e600d4007906b0be209cc83a842507aa01f423382d705ba122c1d68017037604cc1a8834f025a1eac74e403597de00d47ed8fd3081e390a01ac0351f9a10447194035881a104c71c4029880e10240148034809702d4260401b84e603640258075001e006c03b860b00da13cc494406d80e201b203bc071155d006e1ce801b00fe323200dc39d0c16006c2798c6880eb012c06c860b04e641d403a8a2b144a283c03b839703d101de03a906b009628ac1398a250a7a41d450785f3142a28c406183c30e3901d602580d920d6184c139907500ea2de45c98b8d0a7a080c2af8b9a80eb0d9406c406d809625cc06c404b809641ac2f885290376036419881f3026617b4226800a80c71834410856f022d017631f859500ed012e48d81bb01b2003c835805d0376218c1cf804b00fe242c2f1889c80bb03641398c6913ce124427a8a5c80970e7c02e400fa0d617cc08883470142182c03680630096003c83585f302220d1c2f6860d196206ec03a846d109225cc49f81e911c901d6025890b00da012c83585f302220d1c65881bb00c6246c068893e80db044483585f10096301c3828935127e242c1de894e80c709cc494804b8c7e012c2ca806c809709cc03a804b20d617cc08883470c7e17c40428c0709820f4c031833b067a40ec4934085960e02066188599185601c46388a8880c72c6c119806280eb044403a906b0be6020203ac04b022241ac2f88075010a1c1400f8916810b01d40368be5090501d619e811120d617c411581bb0096184c42c809f0f2101b6018811120d6003c2f9834706ca0282025c08700ea124402581bb0c121294007906b0be604441a3861304e60c5c0898861011e15dc0364075809606ec13980870226216a025c00f20d617cc088834704e6012c04288b3014a28041148c9300ea22e2052c27317ca2c7c06a8b1a810b012c139808517ca03b44934085810a003a043d06b0be60444040c347014101865a483ae8097336400f893c801f09cc83a8087009602940078113132e018400f899880c341d40528087001e044c1398997009641ac2f98111068e020430980611326178c04a8964801f003c83a88c4814b06ec025827320ea231c00f88ca809741d4467400fa0d617c408890750e0a301c24680870096184c13988cb0c16003c5bd89a116ca1aec5c3839f092e40145ce400f8c1619dc0079056810f012c83585f302220d1c30985f104e641d456a8087180e08cc82b4087a0ea41ac2f98111068e2b1c83a906b0be60d1c568827315923364567404ba0d617cc08883470c2618fc13990750b2a021c5648ad113f62b3c1fc80a500962b1a052d06b0be60d1c2f88c070e0a0292043c11120d617c41399075010e301c38288cb119e231c466817d1185021e83585ed20ea029c05d8a6f010d02ee83a80a716d62db41398b6716ba05f448b81bb010f021c4ca40a78c7e165483585f302220d1c30985ed04e641d405388c7022618fc2ca906b0c2641d405d899d16c206ec06888ca8177044c05d899b16be06ec0688b8a817713d41fc84910c1615dc03083df1416090c19b867a814f044c537895d133a265c04083f9009713d41ef804a810f41ac2f98111068e028483a81131189020656781131335011604080ef0079007e27c801e8067239430e804509e200cc47088df0a761cc2022c8e300f200cc47080450a7a09cc46e4045808a236c01981a111c1011605380a100f201141e9808711b214bc50f8be70bee04440f3801b1119021e1ee80458066238446f853b00c62392019c8d700f200cc278850d0a16236c46e849111ce)))) (q (q (ReplayFast.packedGroup 6 0xf9c2414015806e00d418285b50be200b400a88390905005601b8035101601c400e8001002a076c06b4049806e00d400e802d075e357c18280de80631b1c01a401d8a620124018801d075d00c601b80570012003c024880b000200b42788483007600c41d88011037e0144050803300aa013c1cb8ad680af00d40088037000a14c40168001001201542a580a100ae00dc0078637179e0ebc03885fb04c21cec02d8058809300dc0248531005a00242fb8011006a130c2a58cef0dea0182024c0370a6200b4004805d0dee00442a5803519de0124030c0550aa1017601b802d006a1b1c00f405b911608144664059835a23344698b3f119d01562a0853b124900661ed84ff106d002631c8036800700dc0dd8003005a300c004801900e2051402a83fd000a246c59188c48033000c050802d1806002403883390032015611d894a80330014102888b00322272027c9471136252404988cc809b33ec13640098b2a0022025c595006d01165e78036802f14ac00b4041867a2c8a01ec8951136227444584970c4e050201dc03b08d900c601d8848803b00ec113401780761932008c8f3126600c400b8011003a00d410b800e8063004400785090061007600e83dd12720f2c49a40319246007400b8931126a05f4499401d803a005e0dd8016803b00c400e8005119200cc49c83a502310076008801d0c522f3c01a4031807600c400b401d80220074288800e803b00ec00b801d006311b4482401d8022005c2988905006a33bc0b0803103ce0014499801d170e2f1c6438c8301262aa200ec6070002001400e803d17f62e0c5528c8117860c5c386403d8022003c284863a8063005c2fb81511ad640b4034401d800a2b2c51f88b9088a2b6a00dc01d00b1004600880050062006c09c8b808037006c001800502721ce200dc01d003600045014031803a0104066401791e6001401e803100ca005a018c031002100f601f8031165a01945924031801e00c428684f1122a00f455089328063003c0228509122a00740188217126a24e406a8932808b248c498853d001e13c440789348087181c11d403f80060074071403d807e007401e80418006285a01fc001007b00f41cf80a0807b05d44c084c513ae276466689dd06722cfa01dc6110c1a00f40084037808a004201ac01d0061008e29d8bfa803b001400e80ab0069007600e803b047a166200ec023006e0d4c120801d047a001401f8c591dda209c1a580a0807f008c01b834f048a03040e28fa6806f008c00e80050082019c4028405015e010c7a084e31d8600fc14782b31d0a034c01b8a091e4500fe0208067047a201410d8001007d010e0df83b1007f01040338805080a08f401d830b003a030401f80a08083007405080411c3a08f40028043104e08640f28f78808702bc0114041800200d201fc2a9000a03f40f2403b806a000401183690022008c47b88f9045200d400280ab05a2108c01d863911de0f7c051403b91f223c46748cf301ba1d2c447873f0e22349429b8d0711da14bc477401d86d6007201ac23d0069008e01180051181008e0118631003a0362011c23d00b6008c00080b0806b02c400e80a08047008c47b401d807600740028365007e003c27888cf101e14ec01a403f847a033a00ec23d019e0d9400288cb001e0d9400286cb0a1a231c462801d119900ee1b2805a806b0014464402d8a1a003a00dc00506d60d9c506401786ce2e02008c017128a00444888957077a24ea008c94d005a028400d88ff00221b940198397063216ac29789570c1615e401a85e90f1a134c29088a303fa0bfc384403592ae00b4050801b11fe00443728033072e182c43480550c8a0e5435f86c1061233344514011805a02843058959002221a4015c39f0ced00464a68959002e255c016807b007e004402780f48037006c4908017128a25340158d6912b100ae66688fe803700b4008802d0142006c4ab88ff0c162bac015401b914600b4050839d002e182c01f8cc30095005e00b808b1222255c3b1894c802f00d447f8957005a028400b801b1146253407d803a8037074c29587090b5e02641c382ff05f201cc0c7832b0a46049200bc52b006a23fc4ab802d0142182c434839f0082005c03c8641129a15e400d85af0f0a2ebc490812d1a0a080c4438809000a022446a8317194e24ec0df8621092611f40c0401b92ae2534020802d014221a41cf88a30022010a00bc041002e228c434894d005a02841cf860b040a012a00bc0410a5600b42d78017025a23fc1b98869006a00b4050893b02aa006c326894d1a0a33fc10190c3110e0734653401b9966340200bc5af008221a401a8baf196624ec0aa8d01038e006c00b404190d200d44ab802d01420444661894d008200cc0b988a30b5e3fdc5d783e71276005c087404192ae04440168cc3129a15e4342892f0c1e14ac3c280110b0a1cf47f580f9127500d601a88ff005a01c4020404b83e202ca01ac02d0142228c1ce8957129a07f401a804381661b6c34a8082806b00b4451894d11fe255c0508111006a330c342892f000a2354313811d092e24ea01ac1110baa00d401dc0c7006500d607d804c805b000447f402b914600cc02783991ff500861dd845b07fd006e2978096802f45e4074902c801f0004050801b005a41ac2f8800f0266287c241400f802e) (ReplayFast.packedGroup 4 0x23da007c6cb006d000e4778001806e007401a80030002003c10b894b006e000401a800f0006085c00e891f006e00fc0008015006a003c0018217003a0a5400d84f107be12c438a8695103201c4450401d806e00d400180150036003c278801f00420f7c00e8107073e217a010c01510c2006c305802a803f00d40008015007e007c0388158803f006c305867680330f7c54f4015806e00041d881d3037e05c400d800f09e2007c01d80190a22131c008802d04be14ec39987350e6e1ae440786cd0e221b5433280b9009a00dc00784f1000220dc00a8415182a171421d843701b600bc0468047004100b601683b103a6000448b801f00760f7c029402d806e0ec40e98001122e0064007801109e220dc33a871480330004018891f0762074c00f803b037e00c44a18011006e003c278825f0e661c4400c890e803f00141d881d3037e006c0198397003e00c446980431199007e00d8397003e24fc02f893c803f00dc00d860b001e13c43c4401d806e003c27883df045a1ccc03540158ab6338c20c4001800201c401a4001806e003c00a84b507a60074000802d0012001401a86c70142051400f8b6300660c64008803d006601bc0274015806e005400e802d076200d42ca8aee802b01241da8037006a16d42f8802d06060c1400a87210dea)) (q (ReplayFast.packedGroup 3 0x424c802c8013001c0018149004e052c0658cad002602dc04d809d0b5e002c00b8510800700240018035001a00c4022801f002a035401540098012003601a800d0096007c01c802f07f2003c01480ae801f298c785400d801a00ac00880210046007a006c015003a007c01f80a10082001c00d800f09e200bc001801509220f7c048801e800f00d4019802f001a007c00a83f90aee001c2e0400d806e00aa000c001001900de5f28036806709cc01b40318c5200da017c00111e100b600088568057000447e4021800223d200fc00111f1007600088c08037143401b40198002002447783df00320cec08340158002) (q (ReplayFast.packedGroup 1 0x13c400c801e8003001c001814b0192032c05e87ab16e605340008193026e14c4288400180060524013814b0196057c0048013004a26c43d58b73029a) (ReplayFast.packedGroup 0 0x5007e001c00080a1002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32740 : (runProg 6 (evenMask 217) (s32740,get4 s32740 0) p32740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h46 h52 h54 h55 h63 h64 h76 h94 h95 h100 h104 h109 h114 h115 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4224 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,Z5079,Z877,Z877⟩,⟨Z1802,(R (R (R Z5626 u32 32) u109 109) u114 114),Z1802,Z1802⟩,⟨(R u121 Z2964 121),Z6758,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4763 u12 12) u76 76) u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,Z5258,Z1051,Z1051⟩,⟨(R u104 Z2076 104),(R (R (R Z5828 u109 109) u115 115) u117 117),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3384,(R Z6957 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4849 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R Z5369 u117 117),Z1224,Z1224⟩,⟨Z2254,Z6108,Z2254,Z2254⟩,⟨Z3654,(R Z7262 u95 95),Z3654,Z3654⟩⟩,⟨⟨(R Z678 u46 46),(R Z4944 u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1464,(R (R Z5482 u109 109) u114 114),Z1464,Z1464⟩,⟨Z2570,(R Z6416 u95 95),Z2570,Z2570⟩,⟨Z3863,(R Z7610 u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4390 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u114 114),(R Z5151 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1879,(R (R Z5739 u114 114) u117 117),Z1879,Z1879⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6833,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z297,(R (R Z4781 u12 12) u76 76),Z297,Z297⟩,⟨Z1093,(R Z5285 u109 109),Z1093,Z1093⟩,⟨(R u121 Z2123 121),(R (R Z5864 u115 115) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3447,Z7047,Z3447,Z3447⟩⟩,⟨⟨Z483,(R (R Z4866 u12 12) u76 76),Z483,Z483⟩,⟨(R u121 Z1268 121),Z5388,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6168 u55 55),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3722,Z7329,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z713 7),Z4963,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1520 62),(R Z5510 u32 32),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2738,(R Z6488 u52 52),Z2738,Z2738⟩,⟨Z3886,(R Z7683 u52 52),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4644 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z972 28),Z5201,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u104 Z1953 104),Z5771,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6879 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4800 u12 12) u32 32) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1127 u94 94),(R Z5307 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2186,(R Z5996 u95 95),Z2186,Z2186⟩,⟨Z3519,Z7101,Z3519,Z3519⟩⟩,⟨⟨Z535,(R (R (R Z4885 u12 12) u76 76) u117 117),Z535,Z535⟩,⟨Z1313,Z5415,Z1313,Z1313⟩,⟨(R u63 Z2413 63),Z6248,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3778,(R Z7421 u52 52),Z3778,Z3778⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z4986 u32 32) u115 115),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1692 65),(R Z5559 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u55 55) u64 64),(R Z6586 u95 95),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u55 55) u64 64),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u55 55) u64 64)⟩,⟨(R (R Z4010 u12 12) u76 76),(R (R Z7786 u55 55) u95 95),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1009,(R Z5227 u109 109),Z1009,Z1009⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5796 u114 114),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4819 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5335 u115 115),Z1182,Z1182⟩,⟨Z2224,Z6048,Z2224,Z2224⟩,⟨Z3583,Z7185,Z3583,Z3583⟩⟩,⟨⟨Z626,Z4918,Z626,Z626⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5459 u115 115),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6328,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3828,Z7546,Z3828,Z3828⟩⟩,⟨⟨(R Z810 u76 76),(R Z5036 u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1728 36),(R (R Z5604 u32 32) u117 117),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6668 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R (R Z4038 u12 12) u76 76),(R (R Z7851 u52 52) u55 55),(R (R Z4038 u12 12) u76 76),(R (R Z4038 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4274,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z888,(R Z5089 u32 32),Z888,Z888⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5632 u32 32) u114 114),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6787,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z247,(R (R Z4768 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1073 u117 117),Z5268,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z2080 104),(R (R Z5833 u109 109) u117 117),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3412,(R Z6983 u95 95),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1229,(R Z5374 u109 109),Z1229,Z1229⟩,⟨Z2271,Z6118,Z2271,Z2271⟩,⟨Z3672,Z7275,Z3672,Z3672⟩⟩,⟨⟨Z689,(R Z4948 u117 117),Z689,Z689⟩,⟨(R Z1472 u61 61),(R Z5486 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6440,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3874,(R Z7628 u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,(R Z5170 u109 109),Z926,Z926⟩,⟨Z1897,Z5754,Z1897,Z1897⟩,⟨(R u121 Z3047 121),(R Z6850 u95 95),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4786 u12 12) u32 32) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R Z5289 u109 109),Z1103,Z1103⟩,⟨Z2151,Z5910,Z2151,Z2151⟩,⟨Z3470,(R Z7059 u95 95),Z3470,Z3470⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4871 u12 12) u76 76) u115 115),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1276 121),(R (R Z5393 u109 109) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),Z6184,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3738,Z7347,Z3738,Z3738⟩⟩,⟨⟨(R u7 Z720 7),Z4970,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1569 63),(R (R Z5515 u32 32) u114 114),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6508,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z3980 u12 12) u76 76),(R Z7728 u52 52),(R (R Z3980 u12 12) u76 76),(R (R Z3980 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4712 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z978 28),Z5205,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1960,(R Z5776 u114 114),Z1960,Z1960⟩,⟨(R u126 Z3198 126),Z6884,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),Z5318,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z6008,Z2194,Z2194⟩,⟨Z3527,Z7148,Z3527,Z3527⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R (R Z4890 u12 12) u76 76) u114 114) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1339 u94 94),(R Z5432 u32 32),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2432,Z6268,Z2432,Z2432⟩,⟨Z3784,(R (R Z7460 u55 55) u95 95),Z3784,Z3784⟩⟩,⟨⟨Z787,Z5014,Z787,Z787⟩,⟨(R u65 Z1700 65),(R Z5566 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2911,(R (R Z6600 u55 55) u95 95),Z2911,Z2911⟩,⟨(R (R (R Z4018 u12 12) u76 76) u109 109),Z7800,(R (R (R Z4018 u12 12) u76 76) u109 109),(R (R (R Z4018 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4749 u12 12) u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1018 u92 92),(R Z5231 u117 117),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2016 71),(R (R Z5802 u114 114) u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3341,Z6911,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4823 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1205,(R Z5341 u32 32),Z1205,Z1205⟩,⟨Z2238,Z6060,Z2238,Z2238⟩,⟨Z3594,(R Z7206 u95 95),Z3594,Z3594⟩⟩,⟨⟨(R Z647 u109 109),(R Z4924 u32 32),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1403 28),Z5466,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u104 Z2489 104),(R Z6348 u55 55),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3833,(R (R Z7566 u52 52) u55 55),Z3833,Z3833⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5043 u114 114) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5611 u32 32) u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2952 121),(R Z6704 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4328,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z901,(R Z5102 u32 32),Z901,Z901⟩,⟨(R u36 Z1827 36),(R (R Z5641 u32 32) u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6800,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z270,(R (R Z4773 u12 12) u76 76),Z270,Z270⟩,⟨Z1077,(R Z5272 u115 115),Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R Z5840 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3422,(R Z7014 u52 52),Z3422,Z3422⟩⟩,⟨⟨Z440,(R (R Z4857 u12 12) u76 76),Z440,Z440⟩,⟨Z1233,(R Z5378 u117 117),Z1233,Z1233⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6134 u95 95),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3708,Z7295,Z3708,Z3708⟩⟩,⟨⟨(R Z699 u94 94),(R Z4953 u32 32),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5491,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2637 u52 52),(R Z6460 u95 95),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3878,(R Z7656 u95 95),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4560 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z948,(R (R Z5183 u115 115) u117 117),Z948,Z948⟩,⟨(R (R Z1922 u109 109) u117 117),Z5758,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3071,(R Z6861 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4791 u12 12) u76 76) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1109,(R Z5294 u117 117),Z1109,Z1109⟩,⟨(R Z2161 u46 46),Z5960,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3491,Z7070,Z3491,Z3491⟩⟩,⟨⟨Z491,(R (R (R Z4876 u12 12) u76 76) u109 109),Z491,Z491⟩,⟨Z1288,(R Z5399 u117 117),Z1288,Z1288⟩,⟨(R u126 Z2393 126),Z6208,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3758,Z7377,Z3758,Z3758⟩⟩,⟨⟨(R u71 Z733 71),(R Z4975 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z5519 u32 32),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6524,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨(R (R Z3988 u12 12) u76 76),(R (R Z7774 u52 52) u95 95),(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4735 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z987 28),Z5213,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u104 Z1965 104),(R Z5783 u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6888,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4809 u12 12) u76 76) u117 117),Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5322 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,(R Z6024 u52 52),Z2210,Z2210⟩,⟨Z3546,Z7167,Z3546,Z3546⟩⟩,⟨⟨Z602,(R (R (R Z4895 u12 12) u76 76) u115 115),Z602,Z602⟩,⟨(R u28 Z1347 28),(R Z5436 u32 32),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6288 u52 52),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3801,(R Z7492 u95 95),Z3801,Z3801⟩⟩,⟨⟨Z799,(R Z5025 u117 117),Z799,Z799⟩,⟨Z1706,(R Z5574 u114 114),Z1706,Z1706⟩,⟨(R u104 Z2920 104),(R Z6624 u52 52),(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R (R (R Z4025 u12 12) u76 76) u114 114),(R Z7813 u52 52),(R (R (R Z4025 u12 12) u76 76) u114 114),(R (R (R Z4025 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4754 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1023,(R Z5237 u32 32),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R (R Z5818 u109 109) u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3355,Z6925,Z3355,Z3355⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4829 u12 12) u32 32) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1210,(R Z5345 u32 32),Z1210,Z1210⟩,⟨Z2242,Z6080,Z2242,Z2242⟩,⟨Z3608,Z7223,Z3608,Z3608⟩⟩,⟨⟨Z652,(R Z4931 u114 114),Z652,Z652⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z5470,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R u104 Z2498 104),Z6360,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3840,(R Z7586 u52 52),Z3840,Z3840⟩⟩,⟨⟨(R u65 Z847 65),(R Z5052 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5615 u32 32),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4352 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,(R Z5120 u32 32),Z911,Z911⟩,⟨(R (R (R u36 Z1844 36) u40 40) u52 52),(R Z5717 u109 109),(R (R (R u36 Z1844 36) u40 40) u52 52),(R (R (R u36 Z1844 36) u40 40) u52 52)⟩,⟨(R u57 Z3021 57),Z6812,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z293,(R (R Z4777 u12 12) u76 76),Z293,Z293⟩,⟨Z1082,(R Z5277 u109 109),Z1082,Z1082⟩,⟨(R u57 Z2100 57),(R Z5847 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3441,(R (R Z7036 u52 52) u55 55),Z3441,Z3441⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4862 u12 12) u76 76) u114 114),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1242 57),Z5383,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6146,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3715,Z7314,Z3715,Z3715⟩⟩,⟨⟨(R Z704 u94 94),Z4959,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 Z1509 62),(R Z5497 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6470,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,⟨Z3882,Z7667,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4632 u109 109) u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z968 u115 115),(R Z5195 u32 32),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5765 u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6868 u55 55),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1121,(R (R Z5299 u114 114) u117 117),Z1121,Z1121⟩,⟨Z2177,Z5976,Z2177,Z2177⟩,⟨Z3501,Z7087,Z3501,Z3501⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4880 u12 12) u76 76) u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1299 28),(R Z5405 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2403,Z6236,Z2403,Z2403⟩,⟨Z3762,(R Z7393 u52 52),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z746 71),(R Z4981 u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),(R Z5547 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6577 u95 95),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R (R (R Z3998 u12 12) u32 32) u76 76),(R (R Z7780 u52 52) u95 95),(R (R (R Z3998 u12 12) u32 32) u76 76),(R (R (R Z3998 u12 12) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4741 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1002,(R Z5218 u117 117),Z1002,Z1002⟩,⟨Z1977,(R (R Z5791 u109 109) u115 115),Z1977,Z1977⟩,⟨Z3317,Z6893,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4815 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z5330,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2219,Z6032,Z2219,Z2219⟩,⟨Z3566,Z7174,Z3566,Z3566⟩⟩,⟨⟨Z620,(R (R Z4901 u12 12) u76 76),Z620,Z620⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5440 u32 32),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2461,Z6304,Z2461,Z2461⟩,⟨Z3808,Z7506,Z3808,Z3808⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5031 u109 109) u115 115),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1720,(R Z5598 u32 32),Z1720,Z1720⟩,⟨(R u57 Z2940 57),(R Z6648 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R (R Z4030 u12 12) u76 76) u115 115),(R Z7828 u52 52),(R (R (R Z4030 u12 12) u76 76) u115 115),(R (R (R Z4030 u12 12) u76 76) u115 115)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4759 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R Z5242 u32 32) u115 115),Z1044,Z1044⟩,⟨(R u104 Z2064 104),(R (R (R Z5823 u109 109) u114 114) u115 115),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3375,Z6939,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4833 u12 12) u32 32) u76 76) u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1219,(R Z5350 u32 32),Z1219,Z1219⟩,⟨(R u36 Z2247 36),(R Z6100 u55 55),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3620,Z7232,Z3620,Z3620⟩⟩,⟨⟨Z658,Z4935,Z658,Z658⟩,⟨Z1453,(R Z5476 u115 115),Z1453,Z1453⟩,⟨(R u57 Z2512 57),(R Z6396 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3859,(R (R Z7603 u52 52) u95 95),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z854 65),(R Z5069 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1773 36),(R (R Z5620 u32 32) u115 115),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2960 121),Z6742,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4170 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4240 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,(R Z5080 u109 109),Z879,Z879⟩,⟨(R Z1813 u100 100),(R (R (R Z5628 u32 32) u109 109) u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2965,Z6761,Z2965,Z2965⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4764 u12 12) u76 76) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R Z5260 u109 109),Z1054,Z1054⟩,⟨(R u104 (R Z2077 u100 100) 104),(R (R Z5829 u109 109) u115 115),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3385,Z6965,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4850 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1225,Z5370,Z1225,Z1225⟩,⟨(R u36 Z2256 36),Z6112,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3656,(R (R Z7263 u52 52) u95 95),Z3656,Z3656⟩⟩,⟨⟨Z679,Z4945,Z679,Z679⟩,⟨(R Z1469 u61 61),(R (R Z5483 u109 109) u115 115),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6424,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3866,Z7615,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4392 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z916 u114 114),(R Z5157 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1885,(R Z5741 u114 114),Z1885,Z1885⟩,⟨(R u57 Z3032 57),(R Z6837 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z298,(R (R Z4782 u12 12) u76 76),Z298,Z298⟩,⟨(R Z1098 u54 54),(R (R Z5286 u109 109) u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2125 121),(R Z5869 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3456,(R Z7052 u55 55),Z3456,Z3456⟩⟩,⟨⟨Z484,(R (R (R Z4868 u12 12) u76 76) u109 109),Z484,Z484⟩,⟨(R u121 Z1270 121),(R Z5390 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6172,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3733,(R Z7330 u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z714 7),(R Z4966 u32 32),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1565,(R Z5511 u32 32),Z1565,Z1565⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6492 u55 55),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨(R (R Z3974 u12 12) u76 76),(R (R Z7687 u52 52) u55 55),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4660 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,(R Z5202 u114 114),Z973,Z973⟩,⟨(R u104 Z1954 104),Z5772,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u62 Z3190 62),(R Z6880 u55 55),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4802 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u94 94),(R Z5308 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2187,Z6000,Z2187,Z2187⟩,⟨Z3521,(R Z7105 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z538,(R (R Z4886 u12 12) u76 76),Z538,Z538⟩,⟨Z1322,(R Z5418 u32 32),Z1322,Z1322⟩,⟨(R u63 Z2415 63),Z6252,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3780,Z7428,Z3780,Z3780⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4987 u32 32) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1694 65),(R (R Z5561 u109 109) u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R Z6588 u95 95),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,⟨(R (R Z4012 u12 12) u76 76),(R (R Z7792 u52 52) u95 95),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4746 u12 12) u76 76) u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1012,Z5228,Z1012,Z1012⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5797 u115 115),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3331,(R Z6899 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4820 u12 12) u76 76) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1195,(R Z5336 u117 117),Z1195,Z1195⟩,⟨Z2233,Z6052,Z2233,Z2233⟩,⟨Z3585,Z7196,Z3585,Z3585⟩⟩,⟨⟨Z628,Z4921,Z628,Z628⟩,⟨(R Z1393 u95 95),(R Z5460 u117 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u104 Z2482 104),Z6334,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3829,Z7549,Z3829,Z3829⟩⟩,⟨⟨Z811,(R Z5038 u117 117),Z811,Z811⟩,⟨Z1729,(R Z5606 u32 32),Z1729,Z1729⟩,⟨(R u121 Z2949 121),(R Z6672 u55 55),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4316,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z891,Z5091,Z891,Z891⟩,⟨(R Z1817 u115 115),(R (R Z5634 u32 32) u117 117),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6793,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z267,(R (R Z4769 u12 12) u76 76),Z267,Z267⟩,⟨(R Z1074 u117 117),(R Z5269 u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5835 u109 109),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3413,(R Z7003 u95 95),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4854 u12 12) u76 76) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1230,Z5375,Z1230,Z1230⟩,⟨Z2274,Z6120,Z2274,Z2274⟩,⟨Z3675,(R Z7276 u52 52),Z3675,Z3675⟩⟩,⟨⟨Z691,Z4949,Z691,Z691⟩,⟨Z1490,(R Z5488 u114 114),Z1490,Z1490⟩,⟨Z2629,(R Z6448 u55 55),Z2629,Z2629⟩,⟨Z3875,Z7637,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4440 u32 32) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,(R Z5173 u115 115),Z938,Z938⟩,⟨Z1898,(R Z5755 u114 114),Z1898,Z1898⟩,⟨(R u121 Z3048 121),(R Z6852 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4788 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,(R Z5290 u109 109),Z1105,Z1105⟩,⟨(R Z2157 u46 46),(R Z5950 u55 55),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3471,Z7061,Z3471,Z3471⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4872 u12 12) u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1277 121),(R Z5394 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),Z6188,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3739,(R Z7364 u95 95),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z722 7),(R Z4971 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1574 u32 32),(R (R Z5516 u32 32) u115 115),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2812 126),Z6512,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z3982 u12 12) u76 76),(R Z7769 u95 95),(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4716 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z981 28),Z5206,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u104 Z1961 104),(R Z5777 u114 114),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z3207 126),Z6885,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4806 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R Z5319 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,Z6016,Z2196,Z2196⟩,⟨Z3531,Z7149,Z3531,Z3531⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4891 u12 12) u76 76) u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5433 u32 32),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6270,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3786,Z7468,Z3786,Z3786⟩⟩,⟨⟨Z788,(R Z5015 u114 114),Z788,Z788⟩,⟨(R u65 Z1701 65),(R Z5568 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2914 104),Z6604,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R (R (R Z4020 u12 12) u76 76) u109 109),(R Z7801 u52 52),(R (R (R Z4020 u12 12) u76 76) u109 109),(R (R (R Z4020 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4751 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1020 u92 92),Z5232,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2018 71),(R Z5809 u115 115),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3351,Z6919,Z3351,Z3351⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4824 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1206 u32 32),(R Z5342 u32 32),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2239,(R Z6065 u95 95),Z2239,Z2239⟩,⟨Z3595,Z7209,Z3595,Z3595⟩⟩,⟨⟨(R Z649 u109 109),Z4927,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1409 28),(R Z5467 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u104 Z2491 104),Z6352,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3835,Z7572,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z840 65),(R Z5044 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u100 100),(R (R Z5612 u32 32) u115 115),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2953 121),(R Z6706 u55 55),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4334,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,(R Z5107 u109 109),Z902,Z902⟩,⟨(R u36 Z1833 36),(R (R Z5648 u32 32) u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z3018,Z6803,Z3018,Z3018⟩⟩,⟨⟨Z288,(R (R Z4774 u12 12) u76 76),Z288,Z288⟩,⟨Z1078,(R Z5273 u117 117),Z1078,Z1078⟩,⟨(R u57 Z2089 57),(R Z5841 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3425,Z7016,Z3425,Z3425⟩⟩,⟨⟨Z459,(R (R Z4859 u12 12) u76 76),Z459,Z459⟩,⟨Z1234,Z5379,Z1234,Z1234⟩,⟨(R Z2291 u76 76),(R Z6136 u95 95),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3710,(R Z7298 u95 95),Z3710,Z3710⟩⟩,⟨⟨(R Z701 u94 94),Z4955,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1498 u94 94),(R (R Z5494 u114 114) u115 115),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2638 u52 52) u55 55),Z6464,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,⟨Z3879,(R Z7657 u95 95),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4592 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,(R Z5188 u117 117),Z964,Z964⟩,⟨(R (R Z1923 u109 109) u117 117),Z5759,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u28 Z3081 28),(R Z6862 u55 55),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4792 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,Z5295,Z1114,Z1114⟩,⟨(R Z2162 u46 46),Z5964,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3495,(R Z7073 u95 95),Z3495,Z3495⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R (R Z4877 u12 12) u76 76) u109 109) u114 114),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1289 28),Z5401,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u126 Z2394 126),Z6212,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3759,Z7384,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z736 71),Z4976,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5538 u117 117),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R (R (R Z2872 u115 115) u117 117) u127 127),(R Z6532 u55 55),(R (R (R Z2872 u115 115) u117 117) u127 127),(R (R (R Z2872 u115 115) u117 117) u127 127)⟩,⟨(R (R Z3990 u12 12) u76 76),(R (R Z7775 u55 55) u95 95),(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4736 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,(R Z5214 u109 109),Z997,Z997⟩,⟨(R u104 Z1966 104),(R Z5784 u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6889,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4810 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z5323 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2212,(R Z6028 u55 55),Z2212,Z2212⟩,⟨Z3547,(R Z7168 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z606,(R (R (R Z4896 u12 12) u76 76) u115 115),Z606,Z606⟩,⟨(R u28 Z1349 28),(R (R Z5437 u32 32) u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2452 u127 127),(R Z6292 u55 55),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3803,Z7495,Z3803,Z3803⟩⟩,⟨⟨Z800,Z5027,Z800,Z800⟩,⟨Z1712,(R Z5575 u114 114),Z1712,Z1712⟩,⟨(R u104 Z2923 104),(R Z6628 u55 55),(R u104 Z2923 104),(R u104 Z2923 104)⟩,⟨(R (R (R Z4026 u12 12) u76 76) u114 114),(R Z7814 u55 55),(R (R (R Z4026 u12 12) u76 76) u114 114),(R (R (R Z4026 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4755 u12 12) u32 32) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1025,(R Z5238 u32 32),Z1025,Z1025⟩,⟨(R u71 Z2023 71),(R (R Z5819 u109 109) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3357,Z6926,Z3357,Z3357⟩⟩,⟨⟨Z387,(R (R (R (R Z4830 u12 12) u32 32) u76 76) u109 109),Z387,Z387⟩,⟨Z1213,(R (R Z5346 u32 32) u114 114),Z1213,Z1213⟩,⟨Z2243,Z6086,Z2243,Z2243⟩,⟨Z3609,Z7224,Z3609,Z3609⟩⟩,⟨⟨Z653,(R Z4932 u115 115),Z653,Z653⟩,⟨Z1447,Z5471,Z1447,Z1447⟩,⟨(R Z2503 u128 128),(R Z6368 u95 95),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3841,(R Z7599 u95 95),Z3841,Z3841⟩⟩,⟨⟨(R u65 Z849 65),Z5063,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R (R Z5617 u32 32) u109 109),Z1765,Z1765⟩,⟨(R u121 Z2957 121),Z6725,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4360,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z912 u114 114),(R Z5125 u32 32),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1871,(R Z5725 u109 109),Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z6815,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z294,(R (R (R Z4778 u12 12) u76 76) u114 114),Z294,Z294⟩,⟨Z1084,(R Z5279 u114 114),Z1084,Z1084⟩,⟨(R u121 Z2112 121),(R Z5848 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3443,Z7037,Z3443,Z3443⟩⟩,⟨⟨Z472,(R (R (R Z4863 u12 12) u76 76) u115 115),Z472,Z472⟩,⟨(R u57 Z1248 57),(R Z5384 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2306,Z6148,Z2306,Z2306⟩,⟨Z3716,Z7320,Z3716,Z3716⟩⟩,⟨⟨Z705,(R Z4960 u114 114),Z705,Z705⟩,⟨(R u62 Z1510 62),(R (R Z5499 u115 115) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z6472,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,⟨Z3883,Z7674,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4634 u109 109) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z969 u115 115),Z5198,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5766 u109 109),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6871,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4796 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1123 u94 94),(R Z5300 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2180,Z5980,Z2180,Z2180⟩,⟨Z3503,Z7089,Z3503,Z3503⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4881 u12 12) u76 76) u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1300 28),(R Z5406 u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u63 Z2404 63),Z6240,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3763,(R (R Z7397 u52 52) u55 55),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4983 u32 32) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z5548,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2876 u115 115) u127 127),(R Z6578 u95 95),(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩,⟨(R (R (R Z3999 u12 12) u32 32) u76 76),(R Z7783 u95 95),(R (R (R Z3999 u12 12) u32 32) u76 76),(R (R (R Z3999 u12 12) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4742 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1003,Z5220,Z1003,Z1003⟩,⟨(R u7 Z1990 7),(R (R Z5792 u109 109) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,Z6894,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4816 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5332 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2220,Z6036,Z2220,Z2220⟩,⟨Z3568,Z7175,Z3568,Z3568⟩⟩,⟨⟨Z621,Z4905,Z621,Z621⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5441 u32 32),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6308,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3823,(R Z7513 u95 95),Z3823,Z3823⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5032 u109 109) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u36 Z1723 36),(R Z5599 u32 32),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2945 57),(R Z6652 u55 55),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R (R Z4032 u12 12) u76 76) u115 115),(R Z7829 u55 55),(R (R (R Z4032 u12 12) u76 76) u115 115),(R (R (R Z4032 u12 12) u76 76) u115 115)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4760 u12 12) u76 76) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R (R Z5243 u32 32) u117 117),Z1046,Z1046⟩,⟨(R u104 Z2070 104),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3376,Z6940,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z4834 u12 12) u32 32) u76 76) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1221,(R Z5365 u109 109),Z1221,Z1221⟩,⟨Z2248,Z6102,Z2248,Z2248⟩,⟨Z3627,Z7242,Z3627,Z3627⟩⟩,⟨⟨Z663,Z4937,Z663,Z663⟩,⟨Z1455,Z5478,Z1455,Z1455⟩,⟨(R u57 Z2518 57),(R Z6400 u55 55),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3860,(R (R Z7604 u55 55) u95 95),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z856 65),Z5073,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1776,(R (R Z5621 u32 32) u117 117),Z1776,Z1776⟩,⟨(R u121 Z2961 121),Z6745,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4244,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,(R Z5083 u115 115),Z882,Z882⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5629 u32 32) u109 109),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6762 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4765 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R Z5264 u117 117),Z1070,Z1070⟩,⟨(R u104 (R Z2078 u100 100) 104),(R (R Z5830 u109 109) u115 115),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3386,(R Z6969 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1226,Z5371,Z1226,Z1226⟩,⟨(R u36 Z2259 36),Z6114,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3658,(R (R Z7264 u55 55) u95 95),Z3658,Z3658⟩⟩,⟨⟨Z680,(R Z4946 u114 114),Z680,Z680⟩,⟨(R Z1470 u61 61),(R (R Z5484 u109 109) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6426,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3868,Z7620,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4406 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z5160 u115 115),Z917,Z917⟩,⟨Z1888,(R Z5748 u117 117),Z1888,Z1888⟩,⟨(R u57 Z3033 57),(R Z6848 u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4784 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1101 u54 54),(R (R Z5287 u109 109) u115 115),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2136,Z5874,Z2136,Z2136⟩,⟨Z3458,Z7055,Z3458,Z3458⟩⟩,⟨⟨Z485,(R (R Z4869 u12 12) u76 76),Z485,Z485⟩,⟨(R u121 Z1271 121),(R (R Z5391 u109 109) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6176,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3735,(R Z7334 u95 95),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z716 7),Z4968,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1566 63),(R Z5512 u32 32),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6500 u95 95),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7699 u95 95),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4684 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z975 28),(R Z5203 u115 115),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1957,(R (R Z5774 u114 114) u115 115),Z1957,Z1957⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z6881 u52 52),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4803 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z5313,Z1129,Z1129⟩,⟨Z2188,Z6004,Z2188,Z2188⟩,⟨Z3522,Z7112,Z3522,Z3522⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4887 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5423 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u63 Z2418 63),(R Z6260 u95 95),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3782,(R Z7455 u95 95),Z3782,Z3782⟩⟩,⟨⟨(R Z782 u32 32),Z5009,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1695 65),(R (R Z5562 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z6592 u95 95),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R (R Z4014 u12 12) u76 76),(R (R Z7793 u55 55) u95 95),(R (R Z4014 u12 12) u76 76),(R (R Z4014 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1015,(R Z5229 u114 114),Z1015,Z1015⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5799,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3335,(R Z6900 u55 55),Z3335,Z3335⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4821 u12 12) u76 76) u115 115),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1203 u32 32),Z5337,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2236,Z6056,Z2236,Z2236⟩,⟨Z3589,(R Z7200 u52 52),Z3589,Z3589⟩⟩,⟨⟨Z631,Z4922,Z631,Z631⟩,⟨(R u28 Z1396 28),Z5461,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u104 Z2485 104),Z6340,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3830,Z7554,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z814 1),Z5040,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R Z5608 u32 32),Z1743,Z1743⟩,⟨(R u121 Z2950 121),(R Z6696 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4319 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z892,(R Z5094 u109 109),Z892,Z892⟩,⟨(R u36 Z1820 36),(R Z5636 u32 32),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6795,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z268,(R (R Z4770 u12 12) u76 76),Z268,Z268⟩,⟨(R Z1075 u117 117),Z5270,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 (R Z2082 u100 100) 104),(R (R Z5838 u114 114) u115 115),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3415,(R Z7005 u95 95),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1231,(R Z5376 u114 114),Z1231,Z1231⟩,⟨Z2280,Z6124,Z2280,Z2280⟩,⟨Z3677,(R Z7288 u52 52),Z3677,Z3677⟩⟩,⟨⟨Z693,Z4950,Z693,Z693⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5489 u115 115),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6452,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3876,(R Z7652 u95 95),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z35,Z4528,Z35,Z35⟩,⟨Z940,Z5175,Z940,Z940⟩,⟨(R Z1919 u109 109),(R Z5756 u115 115),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z3060 121),(R (R Z6854 u52 52) u95 95),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4789 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1106,(R Z5292 u114 114),Z1106,Z1106⟩,⟨(R Z2159 u46 46),Z5956,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3472,Z7062,Z3472,Z3472⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4873 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5395 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2390 126),Z6192,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3754,(R Z7366 u95 95),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z723 7),Z4972,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R Z5517 u32 32) u117 117),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R u126 Z2813 126),Z6518,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z3984 u12 12) u76 76),(R Z7770 u95 95),(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4733 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R Z5209 u32 32),Z982,Z982⟩,⟨(R u104 Z1962 104),(R (R Z5779 u115 115) u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6886,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z5320,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6020,Z2198,Z2198⟩,⟨Z3534,Z7154,Z3534,Z3534⟩⟩,⟨⟨Z545,(R (R (R Z4892 u12 12) u76 76) u114 114),Z545,Z545⟩,⟨Z1341,(R Z5434 u32 32),Z1341,Z1341⟩,⟨(R Z2449 u109 109),Z6272,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3787,(R Z7472 u52 52),Z3787,Z3787⟩⟩,⟨⟨Z794,(R Z5017 u117 117),Z794,Z794⟩,⟨(R u65 Z1703 65),Z5569,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2916 104),Z6614,(R u104 Z2916 104),(R u104 Z2916 104)⟩,⟨(R (R Z4022 u12 12) u76 76),(R Z7802 u55 55),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4752 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1021 u92 92),Z5233,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2019 71),(R Z5811 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3352,Z6920,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4827 u12 12) u32 32) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u32 32),(R Z5343 u32 32),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2240,(R Z6068 u95 95),Z2240,Z2240⟩,⟨Z3596,(R Z7213 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R Z650 u109 109),(R Z4929 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R Z5468 u115 115),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2493,Z6356,Z2493,Z2493⟩,⟨Z3837,Z7582,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z843 65),(R Z5045 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5613 u32 32) u117 117),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2954 121),(R Z6708 u55 55),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4340 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,(R Z5110 u115 115),Z904,Z904⟩,⟨(R (R (R u36 Z1839 36) u40 40) u52 52),(R Z5712 u115 115),(R (R (R u36 Z1839 36) u40 40) u52 52),(R (R (R u36 Z1839 36) u40 40) u52 52)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6804 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z289,(R (R Z4775 u12 12) u76 76),Z289,Z289⟩,⟨Z1079,Z5274,Z1079,Z1079⟩,⟨(R u57 Z2091 57),(R (R Z5843 u115 115) u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3427,(R Z7026 u55 55),Z3427,Z3427⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4860 u12 12) u76 76) u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1235,Z5380,Z1235,Z1235⟩,⟨(R (R Z2292 u76 76) u100 100),Z6138,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3712,Z7300,Z3712,Z3712⟩⟩,⟨⟨(R Z702 u94 94),Z4956,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1499 u95 95),(R (R Z5495 u114 114) u117 117),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2710,Z6468,Z2710,Z2710⟩,⟨Z3880,(R (R Z7659 u55 55) u95 95),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u115 115),Z5193,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1924,(R Z5761 u109 109),Z1924,Z1924⟩,⟨(R (R Z3092 u52 52) u64 64),Z6866,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4793 u12 12) u76 76) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1115,Z5296,Z1115,Z1115⟩,⟨Z2173,Z5968,Z2173,Z2173⟩,⟨Z3498,Z7075,Z3498,Z3498⟩⟩,⟨⟨Z493,(R (R (R (R Z4878 u12 12) u76 76) u109 109) u115 115),Z493,Z493⟩,⟨(R u28 Z1290 28),(R (R Z5403 u114 114) u115 115),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2401,Z6224,Z2401,Z2401⟩,⟨Z3760,Z7385,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z740 71),Z4977,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5544,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2873 u115 115) u117 117) u127 127),(R Z6572 u95 95),(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127)⟩,⟨(R (R Z3992 u12 12) u76 76),(R Z7776 u95 95),(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4737 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,Z5215,Z999,Z999⟩,⟨Z1969,Z5786,Z1969,Z1969⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6890,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4811 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z5324,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2214,Z6029,Z2214,Z2214⟩,⟨Z3548,(R Z7171 u55 55),Z3548,Z3548⟩⟩,⟨⟨Z609,(R (R (R Z4898 u12 12) u76 76) u117 117),Z609,Z609⟩,⟨(R u28 Z1350 28),(R (R Z5438 u32 32) u115 115),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6296,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3805,Z7498,Z3805,Z3805⟩⟩,⟨⟨Z804,(R Z5029 u109 109),Z804,Z804⟩,⟨(R u36 Z1715 36),(R Z5578 u115 115),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2926 u128 128),Z6632,(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨(R (R (R Z4027 u12 12) u76 76) u114 114),(R Z7815 u52 52),(R (R (R Z4027 u12 12) u76 76) u114 114),(R (R (R Z4027 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4757 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1027,(R (R Z5239 u32 32) u109 109),Z1027,Z1027⟩,⟨(R u104 Z2058 104),(R Z5820 u109 109),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3372,Z6934,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4831 u12 12) u32 32) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1215,(R (R Z5347 u32 32) u115 115),Z1215,Z1215⟩,⟨(R u36 Z2244 36),Z6092,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3610,(R Z7225 u52 52),Z3610,Z3610⟩⟩,⟨⟨Z654,(R Z4933 u117 117),Z654,Z654⟩,⟨Z1449,(R Z5473 u109 109),Z1449,Z1449⟩,⟨Z2507,Z6380,Z2507,Z2507⟩,⟨Z3854,(R Z7601 u95 95),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z851 65),(R Z5065 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1768 36),(R Z5618 u32 32),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u121 Z2958 121),(R Z6729 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4369 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u114 114),Z5138,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1873,(R Z5730 u109 109),Z1873,Z1873⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6816 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z295,(R (R (R Z4779 u12 12) u76 76) u115 115),Z295,Z295⟩,⟨Z1087,(R Z5281 u117 117),Z1087,Z1087⟩,⟨(R u121 Z2117 121),(R (R Z5857 u114 114) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3445,Z7040,Z3445,Z3445⟩⟩,⟨⟨Z473,(R (R (R Z4864 u12 12) u76 76) u117 117),Z473,Z473⟩,⟨(R u57 Z1254 57),(R Z5386 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2310,Z6154,Z2310,Z2310⟩,⟨Z3718,(R Z7323 u95 95),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z707 7),(R Z4961 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1518 62),(R Z5503 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2717 u100 100) u115 115),Z6480,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,⟨Z3884,Z7675,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4636 u109 109) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,Z5199,Z970,Z970⟩,⟨(R u104 Z1951 104),(R Z5768 u114 114),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z3121 u92 92),(R Z6873 u55 55),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4797 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1124 u94 94),(R Z5301 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2183,Z5984,Z2183,Z2183⟩,⟨Z3505,Z7091,Z3505,Z3505⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4883 u12 12) u76 76) u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1302 28),(R Z5410 u115 115),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2407 63),Z6244,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3775,Z7405,Z3775,Z3775⟩⟩,⟨⟨(R Z754 u95 95),(R Z4984 u32 32),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1680,Z5549,Z1680,Z1680⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),(R Z6580 u95 95),(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩,⟨(R (R (R Z4000 u12 12) u32 32) u76 76),(R Z7784 u95 95),(R (R (R Z4000 u12 12) u32 32) u76 76),(R (R (R Z4000 u12 12) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1006,(R Z5222 u32 32),Z1006,Z1006⟩,⟨(R u7 Z1992 7),(R Z5793 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3321,Z6895,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4817 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5333,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,Z6040,Z2222,Z2222⟩,⟨Z3570,(R Z7179 u95 95),Z3570,Z3570⟩⟩,⟨⟨Z623,Z4906,Z623,Z623⟩,⟨(R (R Z1390 u92 92) u95 95),Z5454,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6316 u95 95),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3826,(R Z7533 u95 95),Z3826,Z3826⟩⟩,⟨⟨Z808,(R Z5033 u109 109),Z808,Z808⟩,⟨(R u36 Z1724 36),(R (R Z5600 u32 32) u109 109),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2946 57),Z6660,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z4034 u12 12) u76 76) u117 117),(R Z7830 u52 52),(R (R (R Z4034 u12 12) u76 76) u117 117),(R (R (R Z4034 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4761 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R Z5244 u32 32),Z1047,Z1047⟩,⟨(R u104 Z2071 104),(R (R Z5825 u109 109) u114 114),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3378,(R Z6950 u95 95),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4835 u12 12) u32 32) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1222,Z5366,Z1222,Z1222⟩,⟨(R u36 Z2250 36),Z6104,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3644,(R Z7259 u95 95),Z3644,Z3644⟩⟩,⟨⟨(R Z675 u46 46),Z4938,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1458,Z5479,Z1458,Z1458⟩,⟨(R u57 Z2521 57),Z6404,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3861,Z7605,Z3861,Z3861⟩⟩,⟨⟨Z864,Z5074,Z864,Z864⟩,⟨Z1777,(R Z5623 u32 32),Z1777,Z1777⟩,⟨(R u121 Z2962 121),(R Z6747 u55 55),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4248,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z885,Z5085,Z885,Z885⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R Z5630 u32 32) u109 109),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6773,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4766 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1072 u117 117),Z5266,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R (R Z5832 u109 109) u117 117),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3388,Z6976,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4852 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1228,Z5373,Z1228,Z1228⟩,⟨Z2269,Z6116,Z2269,Z2269⟩,⟨Z3663,(R Z7270 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z683,(R Z4947 u115 115),Z683,Z683⟩,⟨(R Z1471 u61 61),(R Z5485 u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2585 u54 54),Z6428,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3873,(R Z7621 u52 52),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4408 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,(R (R Z5168 u109 109) u117 117),Z919,Z919⟩,⟨Z1893,(R Z5753 u109 109),Z1893,Z1893⟩,⟨(R u57 Z3034 57),(R Z6849 u95 95),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4785 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1102 u54 54),(R (R Z5288 u109 109) u117 117),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2145,Z5890,Z2145,Z2145⟩,⟨Z3469,Z7056,Z3469,Z3469⟩⟩,⟨⟨Z486,(R (R (R Z4870 u12 12) u76 76) u114 114),Z486,Z486⟩,⟨(R u121 Z1274 121),(R (R Z5392 u109 109) u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6180,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3737,Z7337,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z719 7),Z4969,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1568 63),(R (R Z5513 u32 32) u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6504,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨(R (R Z3978 u12 12) u76 76),(R (R Z7703 u52 52) u95 95),(R (R Z3978 u12 12) u76 76),(R (R Z3978 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4700 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z976,(R Z5204 u117 117),Z976,Z976⟩,⟨Z1959,(R (R Z5775 u114 114) u117 117),Z1959,Z1959⟩,⟨(R u126 Z3197 126),(R (R Z6883 u52 52) u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4804 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z5317,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,Z6005,Z2189,Z2189⟩,⟨Z3524,(R Z7139 u95 95),Z3524,Z3524⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R (R Z4889 u12 12) u76 76) u114 114) u115 115),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5427 u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2423,Z6264,Z2423,Z2423⟩,⟨Z3783,(R Z7457 u95 95),Z3783,Z3783⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5013 u109 109),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u65 Z1698 65),(R Z5563 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2910 104),(R (R Z6596 u52 52) u95 95),(R u104 Z2910 104),(R u104 Z2910 104)⟩,⟨(R (R Z4016 u12 12) u76 76),(R (R (R Z7796 u52 52) u55 55) u95 95),(R (R Z4016 u12 12) u76 76),(R (R Z4016 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4748 u12 12) u76 76),Z141,Z141⟩,⟨(R Z1017 u92 92),(R Z5230 u115 115),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5800,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3337,Z6901,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1204 u32 32),Z5338,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2237,Z6057,Z2237,Z2237⟩,⟨Z3591,Z7202,Z3591,Z3591⟩⟩,⟨⟨Z646,Z4923,Z646,Z646⟩,⟨(R u28 Z1398 28),Z5464,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2487,(R Z6344 u52 52),Z2487,Z2487⟩,⟨Z3831,(R Z7565 u55 55),Z3831,Z3831⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5042 u114 114) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R (R Z5609 u32 32) u109 109),Z1756,Z1756⟩,⟨(R u121 Z2951 121),(R Z6700 u55 55),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4069 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4320 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,(R Z5097 u115 115),Z895,Z895⟩,⟨(R u36 Z1822 36),(R (R (R Z5639 u32 32) u114 114) u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6798,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z269,(R (R (R Z4771 u12 12) u32 32) u76 76),Z269,Z269⟩,⟨Z1076,(R Z5271 u114 114),Z1076,Z1076⟩,⟨Z2083,(R (R Z5839 u114 114) u117 117),Z2083,Z2083⟩,⟨Z3418,Z7010,Z3418,Z3418⟩⟩,⟨⟨Z436,(R (R Z4856 u12 12) u76 76),Z436,Z436⟩,⟨Z1232,(R Z5377 u115 115),Z1232,Z1232⟩,⟨(R Z2289 u100 100),Z6128,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3707,Z7294,Z3707,Z3707⟩⟩,⟨⟨Z696,Z4952,Z696,Z696⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5490 u117 117),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6457 u95 95),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3877,(R Z7654 u95 95),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4544,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z942,(R (R Z5178 u114 114) u115 115),Z942,Z942⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5757 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z3069 u115 115) u127 127),(R (R Z6855 u55 55) u95 95),(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4790 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R Z5293 u115 115),Z1108,Z1108⟩,⟨Z2160,Z5958,Z2160,Z2160⟩,⟨Z3489,(R Z7067 u55 55),Z3489,Z3489⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4874 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1280 121),(R Z5397 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2391 126),(R Z6200 u95 95),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3756,(R Z7375 u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z725 7),(R Z4973 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z5518 u32 32),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u126 Z2818 126),Z6520,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z3986 u12 12) u76 76),(R Z7772 u95 95),(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4734 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z984 28),Z5212,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u104 Z1963 104),(R Z5780 u115 115),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z3230 63),Z6887,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4808 u12 12) u76 76) u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),(R Z5321 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,(R Z6021 u52 52),Z2207,Z2207⟩,⟨Z3545,(R Z7156 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z599,(R (R (R (R Z4894 u12 12) u76 76) u115 115) u117 117),Z599,Z599⟩,⟨(R u28 Z1346 28),(R (R Z5435 u32 32) u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6284,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3789,Z7490,Z3789,Z3789⟩⟩,⟨⟨Z798,(R Z5021 u109 109),Z798,Z798⟩,⟨(R u65 Z1704 65),(R (R Z5573 u114 114) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2917,Z6616,Z2917,Z2917⟩,⟨(R (R Z4024 u12 12) u76 76),Z7812,(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4753 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1022 u92 92),(R Z5236 u32 32),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2021 71),(R Z5812 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3353,(R Z6923 u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4828 u12 12) u32 32) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1209,(R (R Z5344 u32 32) u109 109),Z1209,Z1209⟩,⟨Z2241,Z6076,Z2241,Z2241⟩,⟨Z3606,Z7221,Z3606,Z3606⟩⟩,⟨⟨(R Z651 u109 109),Z4930,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R u28 Z1416 28) u32 32),(R Z5469 u117 117),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u104 Z2495 104),Z6357,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3839,Z7585,Z3839,Z3839⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5047 u115 115) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5614 u32 32),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2955 121),(R (R Z6712 u52 52) u55 55),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4348 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,(R (R Z5119 u32 32) u109 109),Z907,Z907⟩,⟨(R (R u36 Z1842 36) u52 52),Z5715,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u57 Z3020 57),Z6807,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z292,(R (R (R Z4776 u12 12) u76 76) u109 109),Z292,Z292⟩,⟨Z1081,Z5275,Z1081,Z1081⟩,⟨(R u57 Z2095 57),(R Z5845 u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3428,(R Z7032 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4861 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5382 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6142,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3713,Z7301,Z3713,Z3713⟩⟩,⟨⟨(R Z703 u94 94),Z4957,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1507 62),(R Z5496 u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6469,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,⟨Z3881,Z7661,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4608 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u115 115),Z5194,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5764 u109 109) u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3105,(R Z6867 u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4794 u12 12) u76 76) u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1118,(R (R Z5298 u114 114) u115 115),Z1118,Z1118⟩,⟨Z2175,Z5972,Z2175,Z2175⟩,⟨Z3500,Z7076,Z3500,Z3500⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1291 28),(R (R Z5404 u114 114) u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2402,(R Z6232 u55 55),Z2402,Z2402⟩,⟨Z3761,(R Z7386 u52 52),Z3761,Z3761⟩⟩,⟨⟨(R u71 Z742 71),(R Z4980 u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R Z5545 u114 114),Z1659,Z1659⟩,⟨(R (R Z2874 u115 115) u117 117),(R Z6576 u95 95),(R (R Z2874 u115 115) u117 117),(R (R Z2874 u115 115) u117 117)⟩,⟨(R (R Z3996 u12 12) u76 76),(R Z7778 u95 95),(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4738 u12 12) u32 32) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,(R Z5216 u114 114),Z1000,Z1000⟩,⟨Z1975,(R (R Z5790 u109 109) u114 114),Z1975,Z1975⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z6892 u95 95),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4813 u12 12) u32 32) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5325,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2215,Z6030,Z2215,Z2215⟩,⟨Z3550,Z7173,Z3550,Z3550⟩⟩,⟨⟨Z611,(R (R (R Z4899 u12 12) u76 76) u117 117),Z611,Z611⟩,⟨Z1358,(R (R Z5439 u32 32) u117 117),Z1358,Z1358⟩,⟨Z2454,Z6300,Z2454,Z2454⟩,⟨Z3806,(R Z7499 u52 52),Z3806,Z3806⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5030 u109 109) u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1717,(R Z5582 u117 117),Z1717,Z1717⟩,⟨(R u57 Z2939 57),Z6640,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z4028 u12 12) u76 76) u114 114),(R (R Z7817 u52 52) u55 55),(R (R (R Z4028 u12 12) u76 76) u114 114),(R (R (R Z4028 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4758 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1032,(R (R Z5241 u32 32) u114 114),Z1032,Z1032⟩,⟨(R u104 Z2059 104),(R Z5821 u109 109),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3373,(R Z6937 u95 95),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4832 u12 12) u32 32) u76 76) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1217,(R (R Z5348 u32 32) u117 117),Z1217,Z1217⟩,⟨Z2245,(R Z6093 u52 52),Z2245,Z2245⟩,⟨Z3611,(R Z7226 u55 55),Z3611,Z3611⟩⟩,⟨⟨Z657,Z4934,Z657,Z657⟩,⟨Z1450,(R Z5475 u114 114),Z1450,Z1450⟩,⟨(R u57 Z2509 57),Z6392,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3858,(R Z7602 u95 95),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z853 65),(R Z5068 u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1771 36),(R (R Z5619 u32 32) u114 114),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u121 Z2959 121),Z6734,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4371 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z914 u114 114),(R Z5142 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1877,(R Z5732 u114 114),Z1877,Z1877⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6823,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z296,(R (R (R Z4780 u12 12) u76 76) u117 117),Z296,Z296⟩,⟨Z1088,Z5283,Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R (R Z5858 u114 114) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3446,Z7046,Z3446,Z3446⟩⟩,⟨⟨Z476,(R (R Z4865 u12 12) u76 76),Z476,Z476⟩,⟨(R u121 Z1265 121),Z5387,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2313,Z6158,Z2313,Z2313⟩,⟨Z3719,Z7326,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z710 7),(R Z4962 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1519 62),(R Z5504 u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6484,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3885,(R Z7676 u52 52),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4642 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R Z5200 u109 109),Z971,Z971⟩,⟨(R u104 Z1952 104),(R Z5770 u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6878,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4799 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1126 u94 94),(R Z5305 u115 115),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2185,Z5988,Z2185,Z2185⟩,⟨Z3517,Z7100,Z3517,Z3517⟩⟩,⟨⟨Z519,(R (R (R Z4884 u12 12) u76 76) u115 115),Z519,Z519⟩,⟨Z1305,(R Z5413 u117 117),Z1305,Z1305⟩,⟨(R u63 Z2409 63),Z6245,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3776,Z7417,Z3776,Z3776⟩⟩,⟨⟨Z758,(R (R Z4985 u32 32) u114 114),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5551 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2878,(R Z6585 u95 95),Z2878,Z2878⟩,⟨(R (R Z4006 u12 12) u76 76),(R (R Z7785 u52 52) u95 95),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4744 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1008,Z5225,Z1008,Z1008⟩,⟨(R u7 Z1995 7),(R Z5794 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3325,Z6897,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4818 u12 12) u76 76) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1177 u95 95),(R Z5334 u114 114),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2223,Z6044,Z2223,Z2223⟩,⟨Z3581,Z7182,Z3581,Z3581⟩⟩,⟨⟨Z625,(R Z4917 u117 117),Z625,Z625⟩,⟨(R Z1391 u92 92),(R Z5458 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6324,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3827,Z7540,Z3827,Z3827⟩⟩,⟨⟨(R Z809 u76 76),(R Z5034 u109 109),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 Z1726 36),(R Z5601 u32 32),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2947 57),Z6664,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7831 u55 55),(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4762 u12 12) u76 76) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z5245 u32 32),Z1049,Z1049⟩,⟨(R u104 Z2072 104),(R (R Z5826 u109 109) u114 114),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3382,Z6953,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4836 u12 12) u32 32) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,(R Z5367 u114 114),Z1223,Z1223⟩,⟨(R u36 Z2253 36),Z6106,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3653,(R Z7261 u95 95),Z3653,Z3653⟩⟩,⟨⟨(R Z677 u46 46),Z4942,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1461,(R Z5481 u109 109),Z1461,Z1461⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6408,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,⟨Z3862,Z7606,Z3862,Z3862⟩⟩,⟨⟨Z875,Z5078,Z875,Z875⟩,⟨Z1791,(R (R Z5625 u32 32) u109 109),Z1791,Z1791⟩,⟨(R u121 Z2963 121),Z6757,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4201 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32740 ok32740)
