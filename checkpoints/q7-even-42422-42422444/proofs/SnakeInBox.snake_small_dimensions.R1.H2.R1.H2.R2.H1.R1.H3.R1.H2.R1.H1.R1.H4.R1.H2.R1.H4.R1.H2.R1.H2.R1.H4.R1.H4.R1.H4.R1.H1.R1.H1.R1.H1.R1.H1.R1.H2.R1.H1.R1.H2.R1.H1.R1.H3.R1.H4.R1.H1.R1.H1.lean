import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s28800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94561490010123) (lf 57349) (lf 57349)) (node (lf 6778429477) (lf 1008908578226700346) (lf 6778429477) (lf 6778429477)) (node (lf 44535388921869) (lf 1103509466014089296) (lf 44535388921869) (lf 44535388921869)) (node (lf 958547) (lf 8781695102167609573408) (lf 958547) (lf 958547))) (node (node (lf 112709673787525) (lf 11543085080) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719399) (lf 125358956118106) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 8191120057635816423436) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 8781623053369664536624) (lf 3162371) (lf 3162371))) (node (node (lf 83417800140907063963435012) (lf 105563585773596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1414162721943142426) (lf 1103509461987557396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269275294) (lf 936849887495585812) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391797) (lf 8781695132953935151192) (lf 3391797) (lf 3391797))) (node (node (lf 2214846487) (lf 981879283881033772) (lf 2214846487) (lf 2214846487)) (node (lf 125907571875973) (lf 1130507971215212582) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266394310) (lf 8560226081394077073430) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375457))) (node (node (node (lf 1204363) (lf 918836583665713163) (lf 1204363) (lf 1204363)) (node (lf 15436464295) (lf 125357211287616) (lf 15436464295) (lf 15436464295)) (node (lf 8117504253868195217548) (lf 7010429357724455305228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 7969885242734605287460) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 1026926274868150296) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1035951066443415638) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882121) (lf 8781541968785162420236) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 972886383511928902) (lf 3244301) (lf 3244301))) (node (node (lf 10604437650) (lf 1008892084881113116) (lf 10604437650) (lf 10604437650)) (node (lf 105565935583406) (lf 1130525562327777302) (lf 105565935583406) (lf 105565935583406)) (node (lf 123710025113761) (lf 7969930269934786052116) (lf 123710025113761) (lf 123710025113761)) (lf 3408193)) (node (node (lf 12819095703) (lf 1035937872303685684) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177416278210) (lf 1130517867088445482) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 860261) (lf 828755800259641370) (lf 860261) (lf 860261)) (lf 3391851))) (node (node (node (lf 1613957) (lf 13422362631) (lf 1613957) (lf 1613957)) (node (lf 90068884532267569981440010) (lf 119860189937736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 7674521151578461880332) (lf 14027448523) (lf 14027448523)) (node (lf 136905775325369) (lf 1071957877524906022) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187857) (lf 15301640216) (lf 1187857) (lf 1187857)) (node (lf 105564995961004) (lf 1117019159479009382) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909840411) (lf 7305604288900155785236) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 1071984267011932264) (lf 3211543) (lf 3211543))) (node (node (lf 102814874558611) (lf 1035922479140732972) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288670369) (lf 1130531060154433562) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 8781388851895389683734) (lf 7181492323) (lf 7181492323)) (lf 3162443)) (node (node (lf 123708011454623) (lf 126450683002932) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595147973) (lf 138001461477438) (lf 128106595147973) (lf 128106595147973)) (node (lf 61030076604459) (lf 6493992592248802672672) (lf 61030076604459) (lf 61030076604459)) (lf 3375481))) (node (node (node (lf 13422952580) (lf 123151745466379) (lf 13422952580) (lf 13422952580)) (node (lf 1351106279510458380) (lf 13691076684) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6510223433) (lf 7453205258689818394636) (lf 6510223433) (lf 6510223433)) (node (lf 2105589) (lf 7453340383171314171946) (lf 2105589) (lf 2105589))) (node (node (lf 14027202705) (lf 774704901304713244) (lf 14027202705) (lf 14027202705)) (node (lf 4228276247) (lf 134702523580428) (lf 4228276247) (lf 4228276247)) (node (lf 14832853149) (lf 7969732111551181389844) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 8781695121958818873412) (lf 3178785) (lf 3178785))) (node (node (lf 10477894764999764770828) (lf 7527172396562072010796) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161600707) (lf 1130507971080994852) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 891813891356016662) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490135)) (node (node (lf 6644129827) (lf 8486367067296275890234) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 1103512763341062206) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 882806692772347936) (lf 7449960527) (lf 7449960527)) (lf 3408255)))) (node (node (node (node (lf 548869) (lf 94563771711499) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 7527172407557188288576) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104460) (lf 1130531064717836382) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1666395640378834994) (lf 7969759141945038684196) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 95118293049477) (lf 109955995041816) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 125359358771296) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 7969786150348663422988) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 891817192172601406) (lf 3227907) (lf 3227907))) (node (node (lf 85771907383428) (lf 8486367050803601473564) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004372998078634) (lf 1130488178931875862) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690018337) (lf 7969849205141493235732) (lf 53332690018337) (lf 53332690018337)) (lf 3522869)) (node (node (lf 4228112411) (lf 1035922479409578028) (lf 4228112411) (lf 4228112411)) (node (lf 1026930679425286276) (lf 1130517866820010022) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 8781695096670051434518) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795))) (node (node (node (lf 1597603) (lf 1008908577555300359) (lf 1597603) (lf 1597603)) (node (lf 7046832167) (lf 981890277923536960) (lf 7046832167) (lf 7046832167)) (node (lf 8707854109071898083468) (lf 7674512144379207122956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 991349) (lf 8781623046772594769956) (lf 991349) (lf 991349))) (node (node (lf 81605370723245044590002182) (lf 109956934729752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1117018059967332438) (lf 1450033) (lf 1450033)) (node (lf 53332287234073) (lf 8560199054298754662412) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 936859785516154954) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233365) (lf 8486484144393913319452) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015844126878) (lf 1130491477735243802) (lf 105015844126878) (lf 105015844126878)) (node (lf 141302345441489) (lf 8781623037976501747732) (lf 141302345441489) (lf 141302345441489)) (lf 3522881)) (node (node (lf 1318945) (lf 1026932871938015284) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 101166881873968) (lf 1646665) (lf 1646665)) (node (lf 991337) (lf 7674638252865355120666) (lf 991337) (lf 991337)) (lf 3539307))) (node (node (node (lf 11074183301) (lf 981896878281670732) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 13422641224) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 828747003226963980) (lf 13893198023) (lf 13893198023)) (node (lf 136904835801273) (lf 7969876236634862157862) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288604689) (lf 119852807929880) (lf 3288604689) (lf 3288604689)) (node (lf 105564995944592) (lf 138000118751274) (lf 105564995944592) (lf 105564995944592)) (node (lf 1558297154224209946) (lf 828750302298767380) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408153) (lf 8781541996272953114686) (lf 3408153) (lf 3408153))) (node (node (lf 120409073901723) (lf 7527109346167288709164) (lf 120409073901723) (lf 120409073901723)) (node (lf 1153027620231119024) (lf 1130496975696117792) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789603) (lf 7674593214670058078230) (lf 15369789603) (lf 15369789603)) (lf 3342667)) (node (node (lf 123708011454609) (lf 1026940568519524404) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107668906183) (lf 134704134553680) (lf 128107668906183) (lf 128107668906183)) (node (lf 1630363545428901930) (lf 828753601639006240) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3473785))) (node (node (node (lf 352267) (lf 119853881704459) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 112157300277324) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573321) (lf 7453223273088327909388) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007261) (lf 891813893100847152) (lf 2007261) (lf 2007261))) (node (node (lf 1812127763) (lf 8043555121041219354652) (lf 1812127763) (lf 1812127763)) (node (lf 170427658059798) (lf 1044912087216488460) (lf 170427658059798) (lf 170427658059798)) (node (lf 1008927827197264028) (lf 7231871355800711905300) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3326241) (lf 8560262136579375169606) (lf 3326241) (lf 3326241))) (node (node (lf 88521223397517) (lf 8043699245025388494892) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 1130514568150859812) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 999900282413105174) (lf 61029942616135) (lf 61029942616135)) (lf 3277145)) (node (node (lf 15235063971) (lf 8486421110491804434490) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 1130534361507938372) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040706222) (lf 972878685319921696) (lf 16040706222) (lf 16040706222)) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 1026915279751708683) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 918839882871832640) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082829) (lf 5534689831825006821388) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 882806693040783396) (lf 2007219) (lf 2007219))) (node (node (lf 6346382602072256233604) (lf 125351036878872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 15301689444) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 936849886958714892) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 1071961177267748926) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 918820093004709916) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1130496975025029142) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 7969876226739257507860) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3473719)) (node (node (lf 6375858207) (lf 900825483422728244) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 1071947978631921702) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 7305631313796454940698) (lf 66527500755045) (lf 66527500755045)) (lf 3424613))) (node (node (node (lf 2483134469) (lf 918839882200645639) (lf 2483134469) (lf 2483134469)) (node (lf 162734700625956) (lf 981890278997311552) (lf 162734700625956) (lf 162734700625956)) (node (lf 6376005711) (lf 8781316788803793485836) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 855785095410728998) (lf 2007269) (lf 2007269))) (node (node (lf 1695889) (lf 1117002666804314136) (lf 1695889) (lf 1695889)) (node (lf 4362477613) (lf 8486511200076538052698) (lf 4362477613) (lf 4362477613)) (node (lf 103972048137830297584074776) (lf 6051207677487115059220) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3293455) (lf 999913478834339920) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 1008892085552283676) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 1130500273828397082) (lf 175926223028256) (lf 175926223028256)) (node (lf 8302034753247350751392) (lf 828747003898052630) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227973)) (node (node (lf 53330676293661) (lf 15033172020) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852103) (lf 1130514568956166192) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835915977) (lf 7674701303260138422298) (lf 136904835915977) (lf 136904835915977)) (lf 3441009))) (node (node (node (lf 319495) (lf 14630469643) (lf 319495) (lf 319495)) (node (lf 837765199679471754) (lf 9150611991234194735176) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714439) (lf 7969687071156861091852) (lf 16040714439) (lf 16040714439)) (node (lf 9187586568371679461560) (lf 8191327237512327004198) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805715085) (lf 7114244120) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 1130485979237498892) (lf 3557187619) (lf 3557187619)) (node (lf 122610245001371) (lf 6125057704176870785044) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 8560262132181328658494) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539944263818) (lf 7379562415175108132908) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1597507) (lf 1130512368859136032) (lf 1597507) (lf 1597507)) (node (lf 13134604255219359170628) (lf 6494019608349008805910) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3178833)) (node (node (lf 8265006124671624773776) (lf 1117015860944044084) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14027399365) (lf 134705745166440) (lf 14027399365) (lf 14027399365)) (node (lf 15906480301) (lf 828759099197227040) (lf 15906480301) (lf 15906480301)) (lf 3391869))) (node (node (node (lf 1400971) (lf 136347495776267) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 9150621000632472748108) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085524113) (lf 7453232280287582666764) (lf 123709085524113) (lf 123709085524113)) (node (lf 25636487262) (lf 999900284157935664) (lf 25636487262) (lf 25636487262))) (node (node (lf 14161191059) (lf 900805692213329948) (lf 14161191059) (lf 14161191059)) (node (lf 2031801) (lf 1130493676355878932) (lf 2031801) (lf 2031801)) (node (lf 6510338135) (lf 6494019607249497178132) (lf 6510338135) (lf 6510338135)) (node (lf 3195179) (lf 8781695125257353756746) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682637) (lf 125355869110316) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940559313576148996) (lf 1130525563267301412) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13208364209916567371814) (lf 7969849206241004863510) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3440987)) (node (node (lf 12013887651) (lf 125356808634426) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 1103509465343000646) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449944113) (lf 7969849211738563002400) (lf 7449944113) (lf 7449944113)) (lf 123151744958475)))) (node (node (node (node (lf 1138821) (lf 125351036878859) (lf 1138821) (lf 1138821)) (node (lf 843815) (lf 918839884214009920) (lf 843815) (lf 843815)) (node (lf 130305886871693) (lf 6124985642184786214924) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 999900283352629284) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980775231620) (lf 981886979388424216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 1026940568519524438) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 8781505939988143390732) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 999906881764573252) (lf 3514795) (lf 3514795))) (node (node (lf 10604437650) (lf 125354795368476) (lf 10604437650) (lf 10604437650)) (node (lf 516127) (lf 1130507970141470742) (lf 516127) (lf 516127)) (node (lf 123710025212113) (lf 8191246162823429537812) (lf 123710025212113) (lf 123710025212113)) (lf 3473723)) (node (node (lf 14966595743) (lf 918844280247222324) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768226848774) (lf 1130507971483648042) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 860263) (lf 828753601236353050) (lf 860263) (lf 860263)) (lf 3408231))) (node (node (node (lf 4630814725) (lf 981890277923356683) (lf 4630814725) (lf 4630814725)) (node (lf 58827831894059) (lf 1026926275271098432) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 6493929530858903093260) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988130267224) (lf 936849888703545382) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433759) (lf 1035940071326973976) (lf 1433759) (lf 1433759)) (node (lf 532529) (lf 1117012562409242714) (lf 532529) (lf 532529)) (node (lf 15034163400) (lf 8191029990041315360788) (lf 15034163400) (lf 15034163400)) (node (lf 3227925) (lf 1044953873154637912) (lf 3227925) (lf 3227925))) (node (node (lf 85232590831888008332066826) (lf 11543150636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389089) (lf 1130512368456482842) (lf 106115691389089) (lf 106115691389089)) (node (lf 9445746396616225063072) (lf 6493992586751244533782) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3211591)) (node (node (lf 87046201075363972919820304) (lf 16643981364) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874309) (lf 1044931878425788464) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425608) (lf 8781587012478017601562) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359091))) (node (node (node (lf 13422952580) (lf 15435874315) (lf 13422952580) (lf 13422952580)) (node (lf 24741897609229) (lf 119860458373196) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 6272613637970259607564) (lf 44535523156041) (lf 44535523156041)) (node (lf 3113076) (lf 8781695105466144456742) (lf 3113076) (lf 3113076))) (node (node (lf 1450129) (lf 119853881704472) (lf 1450129) (lf 1450129)) (node (lf 1387172460461703204) (lf 1130493675819008012) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956933029609626) (lf 7010501419716539875348) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440925) (lf 8560181070686570725444) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236565) (lf 8412580083304722071596) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 1130534359092019232) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425541) (lf 7674638250666331865110) (lf 128108474425541) (lf 128108474425541)) (lf 3342673)) (node (node (lf 2617548835) (lf 864793388808405050) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 1130514569895690302) (lf 14564335817) (lf 14564335817)) (node (lf 909419) (lf 7969786161343779700768) (lf 909419) (lf 909419)) (lf 3506557))) (node (node (node (lf 80999653353768227677749252) (lf 1035913683047514136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 15435874390) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229322190992) (lf 7305676342096147333132) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018081) (lf 8191246178216592326704) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 7084387479601361141788) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 134702523645972) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373646) (lf 855785094202769428) (lf 123160269373646) (lf 123160269373646)) (node (lf 3440941) (lf 8560289163674697580624) (lf 3440941) (lf 3440941))) (node (node (lf 990878240020267148) (lf 1008900880974135340) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907571876035) (lf 1130500274633703462) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777063) (lf 8560181045397803286550) (lf 131407277777063) (lf 131407277777063)) (lf 3244383)) (node (node (lf 29140078338083) (lf 981886979388653626) (lf 29140078338083) (lf 29140078338083)) (node (lf 981896882577490058) (lf 1130525565817438282) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 202317522337840) (lf 8781587015776552484896) (lf 202317522337840) (lf 202317522337840)) (lf 85767678558219))))) (node (node (node (node (node (lf 90117) (lf 837764092583575559) (lf 90117) (lf 90117)) (node (lf 29140078338053) (lf 1026922976736215098) (lf 29140078338053) (lf 29140078338053)) (node (lf 42336231399437) (lf 1130534362313244752) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 828753601907441700) (lf 811091) (lf 811091))) (node (node (lf 95118293082253) (lf 94563771711512) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 126458467762266) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 8781415867995595816972) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 8781650074967428808752) (lf 3187075) (lf 3187075))) (node (node (lf 10182728842672787832836) (lf 864776896133988380) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015911276699) (lf 1130531059751780372) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610177917086) (lf 999900282278887444) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424565) (lf 8781695136252470034526) (lf 3424565) (lf 3424565))) (node (node (lf 4228128799) (lf 8412724198492798189612) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 1130511269750145062) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394278) (lf 8191327228716233981974) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408225))) (node (node (node (lf 1335435) (lf 918836587893719098) (lf 1335435) (lf 1335435)) (node (lf 126455515504802) (lf 126456722931776) (lf 126455515504802) (lf 126455515504802)) (node (lf 8707800064226900869260) (lf 7231790286609372577804) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 7969930278730879074340) (lf 1859763) (lf 1859763))) (node (node (lf 385031) (lf 1035933474257109016) (lf 385031) (lf 385031)) (node (lf 16040452263) (lf 123152416637014) (lf 16040452263) (lf 16040452263)) (node (lf 48934106505241) (lf 7674755338759085572108) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260685) (lf 999907981276201030) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768341) (lf 1026906483659030556) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565935583390) (lf 1103509462121775126) (lf 105565935583390) (lf 105565935583390)) (node (lf 141302345490593) (lf 8560226080294565445652) (lf 141302345490593) (lf 141302345490593)) (lf 3440961)) (node (node (lf 14966579351) (lf 1117002666804314164) (lf 14966579351) (lf 14966579351)) (node (lf 126457260597442) (lf 1130522265135022122) (lf 126457260597442) (lf 126457260597442)) (node (lf 8121032805) (lf 7674611231267590848538) (lf 8121032805) (lf 8121032805)) (lf 3441003))) (node (node (node (lf 10000375941) (lf 13422362635) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 123158724870216) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 8781325796003048243212) (lf 14027448519) (lf 14027448519)) (node (lf 141303956185305) (lf 7305766428382346068006) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214731789) (lf 15435874328) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 137998105485324) (lf 97318457409680) (lf 97318457409680)) (node (lf 50033349713947) (lf 7969687075554907602964) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 7969885257028256448574) (lf 3227927) (lf 3227927))) (node (node (lf 120407060603027) (lf 1116987273641361452) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197695649) (lf 1130534358689366042) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181459523) (lf 828753600967917590) (lf 7181459523) (lf 7181459523)) (lf 3195211)) (node (node (lf 106113677893777) (lf 7114244148) (lf 106113677893777) (lf 106113677893777)) (node (lf 13490512069) (lf 134703329247300) (lf 13490512069) (lf 13490512069)) (node (lf 58830516477995) (lf 828752502127362080) (lf 58830516477995) (lf 58830516477995)) (lf 3408249))) (node (node (node (lf 1138699) (lf 7114244107) (lf 1138699) (lf 1138699)) (node (lf 1351104630041640972) (lf 136353133035596) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553310987325458780586000) (lf 7969714092754625363980) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105581) (lf 8191210146121038413866) (lf 2105581) (lf 2105581))) (node (node (lf 1204243) (lf 7527046286976412385308) (lf 1204243) (lf 1204243)) (node (lf 4228177943) (lf 1130507969470382092) (lf 4228177943) (lf 4228177943)) (node (lf 15101305037) (lf 8191093040436098662420) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 8781560015069509140550) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305635340) (lf 109962706092076) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235342531) (lf 1103489671851704356) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 909828289865531414) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178841)) (node (node (lf 11208532131) (lf 864793390150582330) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1130534361105285182) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902862) (lf 891813892027105312) (lf 16040902862) (lf 16040902862)) (lf 3441023)))) (node (node (node (node (lf 155655) (lf 981879282806915079) (lf 155655) (lf 155655)) (node (lf 94569074278532) (lf 109964048269376) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495237412451287052) (lf 1130534363252768862) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023669) (lf 828759099465662500) (lf 2023669) (lf 2023669))) (node (node (lf 112710479093893) (lf 426008) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 126458870415456) (lf 7449468971) (lf 7449468971)) (node (lf 119860928987282) (lf 855785093665898508) (lf 119860928987282) (lf 119860928987282)) (node (lf 3252619) (lf 936853188446388286) (lf 3252619) (lf 3252619))) (node (node (lf 10470203538) (lf 864776897476165660) (lf 10470203538) (lf 10470203538)) (node (lf 1126004372998078618) (lf 1130491477466808342) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332689952801) (lf 7305793440084505690132) (lf 53332689952801) (lf 53332689952801)) (lf 3359031)) (node (node (lf 6375596059) (lf 864793387331960884) (lf 6375596059) (lf 6375596059)) (node (lf 1026932878448541828) (lf 1130522264866586662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 6125039693076896153626) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539297))) (node (node (node (lf 873787397950750852) (lf 102261695397895) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7046832165) (lf 105560230510656) (lf 7046832165) (lf 7046832165)) (node (lf 1695823) (lf 7969660049559096819724) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 8781695104366632828964) (lf 958565) (lf 958565))) (node (node (lf 1187979) (lf 1008916274136809496) (lf 1187979) (lf 1187979)) (node (lf 35737416622125) (lf 126450951569494) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769369) (lf 8781559983183671934988) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 999910180299456586) (lf 3211535) (lf 3211535))) (node (node (lf 10330573015638421454868) (lf 981870487788011548) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1581121) (lf 1130493676758532122) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 8560289130689348747284) (lf 123709622460577) (lf 123709622460577)) (lf 3547567)) (node (node (lf 53328528793625) (lf 1117004865827602484) (lf 53328528793625) (lf 53328528793625)) (node (lf 44535120453701) (lf 134702523875376) (lf 44535120453701) (lf 44535120453701)) (node (lf 860233) (lf 8781442897289941483546) (lf 860233) (lf 860233)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 1008918473160097803) (lf 13221666949) (lf 13221666949)) (node (lf 783720904639398026) (lf 136352864600136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 7010456379322219577356) (lf 14966972619) (lf 14966972619)) (node (lf 9445854497302812360920) (lf 7969885243834116915238) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5436088337) (lf 123151745466392) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 138001460928574) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 7305631310497920057364) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490073) (lf 7969930293024530235454) (lf 3490073) (lf 3490073))) (node (node (lf 120409073868947) (lf 102266124582956) (lf 120409073868947) (lf 120409073868947)) (node (lf 1153027620231119008) (lf 1130500274231050272) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1035953273856082082) (lf 7969741119849947774998) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375437)) (node (node (lf 864779649745649808) (lf 119853881704500) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14564270279) (lf 138002669437008) (lf 14564270279) (lf 14564270279)) (node (lf 1630361895557480490) (lf 7674593220167616217120) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3187075))) (node (node (node (lf 614411) (lf 123152416636939) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 1008918473831350348) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 7969732107153134878732) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941725) (lf 909828291610361904) (lf 1941725) (lf 1941725))) (node (node (lf 10134659219) (lf 8412490002516081475612) (lf 10134659219) (lf 10134659219)) (node (lf 1573049) (lf 1130534357749841932) (lf 1573049) (lf 1573049)) (node (lf 1826911) (lf 7674593213570546450452) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 8781623065464292442182) (lf 3408169) (lf 3408169))) (node (node (lf 121506840682651) (lf 11543429164) (lf 121506840682651) (lf 121506840682651)) (node (lf 55530505183301) (lf 1103496268921569316) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 1044936278686892054) (lf 61029942616103) (lf 61029942616103)) (lf 3342681)) (node (node (lf 11476983971) (lf 918836585679126586) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1130514570432561222) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 999900283084193824) (lf 131407076245678) (lf 131407076245678)) (lf 85771235328007)))) (node (node (node (node (lf 548883) (lf 105557411659787) (lf 548883) (lf 548883)) (node (lf 125355869642884) (lf 8043699256020504772672) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793849541) (lf 5682263784414951669772) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056439) (lf 891813892295540772) (lf 2056439) (lf 2056439))) (node (node (lf 7526974222789667537028) (lf 7113965592) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 136354743648356) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470535) (lf 1044936278015803404) (lf 52232641470535) (lf 52232641470535)) (node (lf 3416479) (lf 891820490707484740) (lf 3416479) (lf 3416479))) (node (node (lf 47830836387863) (lf 10469687324) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362592315) (lf 1130500273559961622) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457250336) (lf 8560172037099036901396) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359035)) (node (node (lf 10805829787) (lf 12885426228) (lf 10805829787) (lf 10805829787)) (node (lf 98530627489893313900199942) (lf 1130534359494672422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274597) (lf 7969714100451206758426) (lf 7047274597) (lf 7047274597)) (lf 3457381))) (node (node (node (lf 4630618117) (lf 918839882200645643) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 8412724209487914467392) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 6051207673089068548108) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 882806693175001126) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302667) (lf 13690830872) (lf 1302667) (lf 1302667)) (node (lf 401453) (lf 1008926170412744794) (lf 401453) (lf 401453)) (node (lf 12691900407449987383320) (lf 6124994653782087483412) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326223) (lf 1044949475108126800) (lf 3326223) (lf 3326223))) (node (node (lf 50031738724379) (lf 1035913683316555804) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187619047604256) (lf 138001058578458) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397716005191840) (lf 6125039690877872898070) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260741)) (node (node (lf 53330676293657) (lf 15301640244) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874311) (lf 1130517867491098672) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 8191246166121964421146) (lf 136904835899593) (lf 136904835899593)) (lf 3457393))) (node (node (node (lf 581639) (lf 15033171975) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1035937872572366920) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8191048000041778364428) (lf 16040845519) (lf 16040845519)) (node (lf 9445854496202495295672) (lf 8781623047872106397734) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11879456909) (lf 136347495612440) (lf 11879456909) (lf 11879456909)) (node (lf 483379) (lf 1130488178260787212) (lf 483379) (lf 483379)) (node (lf 120410684874907) (lf 6272631656766815633428) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 8781695118660283990078) (lf 3277083) (lf 3277083))) (node (node (lf 8043618171440365453450) (lf 105564659515436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294659) (lf 1130514567882424352) (lf 4765294659) (lf 4765294659)) (node (lf 13134604255219359170596) (lf 828759098526138390) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3211601)) (node (node (lf 1008911880453079184) (lf 125351439925300) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107668906181) (lf 138004682702958) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307430383788) (lf 7231916398394055458848) (lf 130307430383788) (lf 130307430383788)) (lf 3416479))) (node (node (node (lf 1663115) (lf 10469212184) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 14630469718) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322191048) (lf 8191102043237306908684) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 25636487230) (lf 1044936280431722544) (lf 25636487230) (lf 25636487230))) (node (node (lf 10403111059) (lf 10469408796) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 1130494775867523092) (lf 16644571321) (lf 16644571321)) (node (lf 6376087639) (lf 7674611227969055965204) (lf 6376087639) (lf 6376087639)) (node (lf 3309867) (lf 8191327260602071187536) (lf 3309867) (lf 3309867))) (node (node (lf 720662262378037388) (lf 11543593004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940561512599404548) (lf 1103509463061299236) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13208364209916567142438) (lf 8191210135125922136086) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3473755)) (node (node (lf 15235113123) (lf 126456320278586) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 1130531063107223622) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449747505) (lf 8191210140623480274976) (lf 7449747505) (lf 7449747505)) (lf 864776894657298443)))) (node (node (node (node (lf 1204357) (lf 7113965579) (lf 1204357) (lf 1204357)) (node (lf 11678310562) (lf 12885606464) (lf 11678310562) (lf 11678310562)) (node (lf 114912724033677) (lf 6272559594774731063308) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056419) (lf 1044936279626416164) (lf 2056419) (lf 2056419))) (node (node (lf 139275) (lf 1035930175722176536) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 1035947767908483158) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348809) (lf 7453367388276404027404) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 1044942878038360132) (lf 3383707) (lf 3383707))) (node (node (lf 10604437650) (lf 126454307012636) (lf 10604437650) (lf 10604437650)) (node (lf 106115691405487) (lf 1130512368188047382) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025179345) (lf 8560181044298291658772) (lf 123710025179345) (lf 123710025179345)) (lf 3522875)) (node (node (lf 10671579287) (lf 13422362676) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 1130511270018580522) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032807) (lf 7674593216869081333786) (lf 8121032807) (lf 8121032807)) (lf 3424615))) (node (node (node (lf 1155205) (lf 1008911876090232843) (lf 1155205) (lf 1155205)) (node (lf 90067113590792198824411146) (lf 1035933474525855808) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 828744804203675660) (lf 6375989319) (lf 6375989319)) (node (lf 206716307144808) (lf 972878685722574886) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1695903) (lf 704536) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 1035951066711900256) (lf 106114751783085) (lf 106114751783085)) (node (lf 16644833497) (lf 8559964871516177481748) (lf 16644833497) (lf 16644833497)) (node (lf 3277077) (lf 1071975470918910040) (lf 3277077) (lf 3277077))) (node (node (lf 85232590957989897477251082) (lf 94563771777068) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197744825) (lf 1130514567479771162) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859683) (lf 828752501456273430) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 87046201075363972919787536) (lf 119852807929908) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333745221) (lf 1103509463866605616) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355080093896) (lf 8191327230915257237530) (lf 136355080093896) (lf 136355080093896)) (lf 3424627))) (node (node (node (lf 13422952580) (lf 868363) (lf 13422952580) (lf 13422952580)) (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223439) (lf 6493974566855176880140) (lf 6510223439) (lf 6510223439)) (node (lf 2105595) (lf 828759099868315690) (lf 2105595) (lf 2105595))) (node (node (lf 1712273) (lf 1026943867054456856) (lf 1712273) (lf 1712273)) (node (lf 1387172460461703188) (lf 1130494775330652172) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224362949183415074970) (lf 7231862348601457147924) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473693) (lf 7969930296323065118788) (lf 3473693) (lf 3473693))) (node (node (lf 18143888236557) (lf 8486367059599694495788) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1130494776941264932) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 7969786155846221561878) (lf 128108474179749) (lf 128108474179749)) (lf 3359063)) (node (node (lf 2885984291) (lf 8043645209526441345082) (lf 2885984291) (lf 2885984291)) (node (lf 15638077641) (lf 1130517868430622782) (lf 15638077641) (lf 15638077641)) (node (lf 909415) (lf 8560081971703559094304) (lf 909415) (lf 909415)) (lf 3539325))) (node (node (node (lf 81000833945388945089052676) (lf 94561490010136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 868438) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1008921229322158224) (lf 7453250294686092181516) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018049) (lf 7969930285327948841008) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 7527109337371195686940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 138001058529300) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008928926708908190) (lf 882806691967041556) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 8781650092559614853200) (lf 3457325) (lf 3457325))) (node (node (lf 990879889489035404) (lf 1026915279752052780) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311491) (lf 101166210785318) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288199) (lf 8781541974282720559126) (lf 135805324288199) (lf 135805324288199)) (lf 3277151)) (node (node (lf 55528894275619) (lf 8265123232001670463546) (lf 55528894275619) (lf 55528894275619)) (node (lf 981897982089117834) (lf 1130531063375659082) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202317522141232) (lf 8191327234213792120864) (lf 202317522141232) (lf 202317522141232)) (lf 981870486713761803))))) (node (node (node (node (node (lf 155653) (lf 837764092583575563) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 1035930175990972474) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 1103509466550960216) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 7969741127546529169444) (lf 811059) (lf 811059))) (node (node (lf 112710479126669) (lf 1026915279751708696) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 14630600794) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 828759097855049740) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 8781695110963702595632) (lf 3195139) (lf 3195139))) (node (node (lf 10182836929063844724740) (lf 8043645193033766928412) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015911211163) (lf 1103512760522489876) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 1044936278552674324) (lf 1843297) (lf 1843297)) (lf 3473717)) (node (node (lf 6375612447) (lf 1008900881645305900) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878649893058) (lf 1130512369261789222) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8781695141208057757862) (lf 8560262110191096102934) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440993))) (node (node (node (lf 1335443) (lf 102260353220619) (lf 1335443) (lf 1335443)) (node (lf 3288653861) (lf 12885770304) (lf 3288653861) (lf 3288653861)) (node (lf 8707854109071898132620) (lf 7305577262904345001996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 8560226089090658467876) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 918844280247222296) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 1035953265466703958) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882073) (lf 7969903243938975268876) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293453) (lf 1044943977549987910) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346069) (lf 1035913683047989276) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144299262110) (lf 1130531059885998102) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709890961617) (lf 8191327227616722354196) (lf 123709890961617) (lf 123709890961617)) (lf 3473729)) (node (node (lf 14966841503) (lf 13690830900) (lf 14966841503) (lf 14966841503)) (node (lf 126457663258823) (lf 1130525563669954602) (lf 126457663258823) (lf 126457663258823)) (node (lf 7047258185) (lf 7969759136447480545306) (lf 7047258185) (lf 7047258185)) (lf 3457387))) (node (node (node (lf 11074117765) (lf 112155958018059) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 125357748158536) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 6125012663782550487052) (lf 14966989007) (lf 14966989007)) (node (lf 141303956185273) (lf 8560145025396877279270) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473613) (lf 868376) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 137999716098084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224275530) (lf 6051252713483388846100) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277079) (lf 8191246185913173721150) (lf 3277079) (lf 3277079))) (node (node (lf 120409073885339) (lf 7084387488397454164012) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197630113) (lf 1130493677161185312) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023779) (lf 7231871356900223533078) (lf 15504023779) (lf 15504023779)) (lf 3244363)) (node (node (lf 123705863938193) (lf 136347495612468) (lf 123705863938193) (lf 123705863938193)) (node (lf 119311039013063) (lf 134703463465030) (lf 119311039013063) (lf 119311039013063)) (node (lf 1630363545429098570) (lf 8560027928508030550048) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424633))) (node (node (node (lf 106507) (lf 1008926169741606923) (lf 106507) (lf 106507)) (node (lf 1351106279510409228) (lf 1026932871938097228) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912858317001) (lf 8781370831999322030092) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105565) (lf 855785096081817648) (lf 2105565) (lf 2105565))) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 170428463464486) (lf 1130514566540247052) (lf 170428463464486) (lf 170428463464486)) (node (lf 15101304989) (lf 8560027921910960783380) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 7969930297422576746566) (lf 3244321) (lf 3244321))) (node (node (lf 1279038238836817932) (lf 900814490588217388) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 1130511269615927332) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041038983332) (lf 936849887629803542) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211609)) (node (node (lf 11476967587) (lf 112162668904506) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 1130514570298343492) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040902830) (lf 909828290536620064) (lf 16040902830) (lf 16040902830)) (lf 3473791)))) (node (node (node (node (lf 155659) (lf 981879286095626284) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 900825485704495168) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082885) (lf 1103512766159634536) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056437) (lf 7969786163542802956324) (lf 2056437) (lf 2056437))) (node (node (lf 112711552835717) (lf 5771788312) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 15033253984) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 882806691430170636) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 972881985465417790) (lf 3260675) (lf 3260675))) (node (node (lf 10000416900) (lf 109961632350236) (lf 10000416900) (lf 10000416900)) (node (lf 1126004372998013082) (lf 1130493676490096662) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287299617) (lf 7453367392674450538516) (lf 53332287299617) (lf 53332287299617)) (lf 3408183)) (node (node (lf 4228112407) (lf 900822184887795764) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878649892996) (lf 1130525563401519142) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 6272613645666841002010) (lf 1908841) (lf 1908841)) (lf 3375461))) (node (node (node (lf 1089541) (lf 102261695397899) (lf 1089541) (lf 1089541)) (node (lf 1333122667527847972) (lf 8265123235300205346880) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 5436465227) (lf 8191020978444014092300) (lf 5436465227) (lf 5436465227)) (node (lf 958517) (lf 828755801064947750) (lf 958517) (lf 958517))) (node (node (lf 1302673) (lf 1035937872303685656) (lf 1302673) (lf 1302673)) (node (lf 401455) (lf 136347495776342) (lf 401455) (lf 401455)) (node (lf 12691792317210438467608) (lf 8781650055176219508748) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244303) (lf 1071967774337515594) (lf 3244303) (lf 3244303))) (node (node (lf 1261056275853262868) (lf 8412724189696705167388) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 35738356162593) (lf 1130494776270176282) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345375905) (lf 8781695095570539806740) (lf 141302345375905) (lf 141302345375905)) (lf 3178821)) (node (node (lf 35736342732825) (lf 704564) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964805) (lf 1130507971886301232) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835916005) (lf 936849887898239002) (lf 136904835916005) (lf 136904835916005)) (lf 3375473))) (node (node (node (lf 13221798021) (lf 112157300195339) (lf 13221798021) (lf 13221798021)) (node (lf 837765199746654346) (lf 109958277021768) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040714443) (lf 7305604284502109274124) (lf 16040714443) (lf 16040714443)) (node (lf 9445854497302812360888) (lf 8191246172719034187814) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5436219409) (lf 125351037157400) (lf 5436219409) (lf 5436219409)) (node (lf 434227) (lf 138003608412254) (lf 434227) (lf 434227)) (node (lf 12765570287405265141786) (lf 7969714097152671875092) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162395) (lf 8191291221909447508030) (lf 3162395) (lf 3162395))) (node (node (lf 6862900449933387776138) (lf 8043618180232095678508) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027620231053472) (lf 134702523744288) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1876069) (lf 8560036930209727168534) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 1008894837821505680) (lf 1026943867054456884) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638012103) (lf 134704671424600) (lf 15638012103) (lf 15638012103)) (node (lf 15906676941) (lf 7969741125347505913888) (lf 15906676941) (lf 15906676941)) (lf 3219847))) (node (node (node (lf 1155211) (lf 1117015860944044043) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 8486529206778466173004) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724066449) (lf 828753600296828940) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058959936815324) (lf 936849889374634032) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10403094675) (lf 774704904928591900) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 1130488178797658132) (lf 16644571321) (lf 16644571321)) (node (lf 53332690034775) (lf 7969741118750436147220) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 8560289158177139441734) (lf 3457321) (lf 3457321))) (node (node (lf 121506572230797) (lf 119858310889516) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953832472922519257092) (lf 1130517866685792292) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 1071957876451164182) (lf 57731273252903) (lf 57731273252903)) (lf 3359067)) (node (node (lf 12013854883) (lf 12482953274) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 1130517868967493702) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 1044936279357980704) (lf 131407076245678) (lf 131407076245678)) (lf 94560952975371)))) (node (node (node (node (lf 548899) (lf 112155286732811) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 8265060184905422045248) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 5903624713299868942348) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 936849888569327652) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 864793387331960856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 15435907174) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 7305766414088694906892) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 909834889216999492) (lf 3449251) (lf 3449251))) (node (node (lf 5838675991) (lf 119857237147676) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 134702523662358) (lf 532543) (lf 532543)) (node (lf 1585320401054597152) (lf 7674737328758622568468) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391803)) (node (node (lf 10805829783) (lf 1026926274868150324) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 1130500274902138922) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 8781388854094412939290) (lf 8121032807) (lf 8121032807)) (lf 3539301))) (node (node (node (lf 2483200005) (lf 12885426187) (lf 2483200005) (lf 2483200005)) (node (lf 25841543503907) (lf 8486511185782886891584) (lf 25841543503907) (lf 25841543503907)) (node (lf 5302214727) (lf 6124994649384040972300) (lf 5302214727) (lf 5302214727)) (node (lf 16645021926) (lf 891813892429758502) (lf 16645021926) (lf 16645021926))) (node (node (lf 1433739) (lf 1008918473160097816) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 1026940568922259546) (lf 35737416605713) (lf 35737416605713)) (node (lf 136904298930377) (lf 6493929535256949604372) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178773) (lf 1071971072872398928) (lf 3178773) (lf 3178773))) (node (node (lf 50031738740763) (lf 864785690750517292) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926222913568) (lf 1130507970409906202) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746397716005126304) (lf 828750302432985110) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342661)) (node (node (lf 87045020344130017658339344) (lf 15435874356) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333745223) (lf 1103500667773452336) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080093924) (lf 7674755346455666966554) (lf 136355080093924) (lf 136355080093924)) (lf 3482023))) (node (node (node (lf 13490069637) (lf 15033171979) (lf 13490069637) (lf 13490069637)) (node (lf 26941055131685) (lf 9150620998433449492552) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 8781343810401557757964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056411) (lf 8560289140584953397286) (lf 2056411) (lf 2056411))) (node (node (lf 14026940557) (lf 1008926169741606936) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 1130491476795719692) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675210) (lf 6493992585651732906004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326235) (lf 7674737355146901635140) (lf 3326235) (lf 3326235))) (node (node (lf 8043618172539877081226) (lf 864785692227010604) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 1130517866417356832) (lf 5033730115) (lf 5033730115)) (node (lf 13134604253569890156580) (lf 7231916392896497319958) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244369)) (node (node (lf 1008911880453062800) (lf 1117018059967332404) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14564270277) (lf 1130511271360757822) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 7305703374689027883040) (lf 1957999) (lf 1957999)) (lf 3441021))) (node (node (node (lf 1155085) (lf 85767678558232) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 15033172054) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8265082710607389065360) (lf 828755799320117260) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 25636356158) (lf 1071957878195994672) (lf 25636356158) (lf 25636356158))) (node (node (lf 12013723795) (lf 1026906483658752028) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1130496974890811412) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 8781415872393642328084) (lf 6376087631) (lf 6376087631)) (node (lf 3326251) (lf 8560262142076933308496) (lf 3326251) (lf 3326251))) (node (node (lf 990879889489084564) (lf 136350985551916) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940561512800755716) (lf 1130534359360454692) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805726957799) (lf 7453367393773962166294) (lf 135805726957799) (lf 135805726957799)) (lf 3490139)) (node (node (lf 8338730055520019054755) (lf 12483117114) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 1130534361642156102) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7047094321) (lf 7969903254934091546656) (lf 7047094321) (lf 7047094321)) (lf 918820090991050763)))) (node (node (node (node (lf 1335429) (lf 136347495333899) (lf 1335429) (lf 1335429)) (node (lf 126455515504802) (lf 119859653066816) (lf 126455515504802) (lf 126455515504802)) (node (lf 130306155323533) (lf 6493920523659648335884) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056403) (lf 1071957877390688292) (lf 2056403) (lf 2056403))) (node (node (lf 139271) (lf 12885426200) (lf 139271) (lf 139271)) (node (lf 12819226795) (lf 119853881704534) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769431) (lf 7453376395475658784780) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 1071964475802632260) (lf 3178765) (lf 3178765))) (node (node (lf 1237138) (lf 10469851164) (lf 1237138) (lf 1237138)) (node (lf 106115691405471) (lf 1130514567211335702) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025179297) (lf 7674755343157132083220) (lf 123710025179297) (lf 123710025179297)) (lf 3350935)) (node (node (lf 12819095707) (lf 109956934729780) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 1130512369530224682) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032805) (lf 8191102050933888303130) (lf 8121032805) (lf 8121032805)) (lf 3457383))) (node (node (node (lf 1220741) (lf 1026926274868150283) (lf 1220741) (lf 1220741)) (node (lf 90068884478223274941366282) (lf 112163608428616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 7231799293808627335180) (lf 7449731143) (lf 7449731143)) (node (lf 206716307144792) (lf 999900283486847014) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1695919) (lf 14630469656) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 1035953265735155812) (lf 106114751766673) (lf 106114751766673)) (node (lf 16644776136) (lf 6125012668180596998164) (lf 16644776136) (lf 16644776136)) (node (lf 3326229) (lf 1044957171689521246) (lf 3326229) (lf 3326229))) (node (node (lf 85232590957989897410068490) (lf 1008900880973856812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691323553) (lf 1130517866014703642) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 7969732112650693017622) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 106113677910173) (lf 123151745466420) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333810761) (lf 1130534360165761072) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355080077512) (lf 8781650062872800903194) (lf 136355080077512) (lf 136355080077512)) (lf 3506547))) (node (node (node (lf 1638532) (lf 1138794) (lf 1638532) (lf 1638532)) (node (lf 11068262641749675245580) (lf 125358016593996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436448841) (lf 828750301761896460) (lf 5436448841) (lf 5436448841)) (node (lf 2056429) (lf 7969786166841337839658) (lf 2056429) (lf 2056429))) (node (node (lf 11879587985) (lf 1035951066443415576) (lf 11879587985) (lf 11879587985)) (node (lf 11363716796102272647188) (lf 1130496974353940492) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305051) (lf 7305649324896429572116) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 8560226106682844512324) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 864785693569187884) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1130496975964553252) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 8191147084731138834454) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408215)) (node (node (lf 2886000675) (lf 8265006138411358617658) (lf 2886000675) (lf 2886000675)) (node (lf 15638143177) (lf 1130525565012131902) (lf 15638143177) (lf 15638143177)) (node (lf 909359) (lf 8781442900588476366880) (lf 909359) (lf 909359)) (lf 3359103))) (node (node (node (lf 81000834017446539126980612) (lf 864785690750451736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 16643981398) (lf 1433647) (lf 1433647)) (node (lf 1008921229187940496) (lf 7674611223571009454092) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248821441) (lf 8191327243009885143088) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 8043618171436002656284) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 1130507970007253012) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269373598) (lf 891813891221798932) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522861) (lf 8560289168072744091736) (lf 3522861) (lf 3522861))) (node (node (lf 1302559) (lf 1035922479141011500) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 134702523793446) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 7674755344256643710998) (lf 128108608413863) (lf 128108608413863)) (lf 3318163)) (node (node (lf 3557138469) (lf 8486484160886587736122) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 1130534361910591562) (lf 1679437) (lf 1679437)) (node (lf 202317119488048) (lf 8560262115688654241824) (lf 202317119488048) (lf 202317119488048)) (lf 85769020735495))))) (node (node (node (node (node (lf 286725) (lf 864785690750451723) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 1116994970223198266) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104516) (lf 1103512765085892696) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 679987) (lf 828755800930730020) (lf 679987) (lf 679987))) (node (node (lf 112711552868493) (lf 1035922479140667416) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 136354072559706) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 7453277316283856453644) (lf 14698569923) (lf 14698569923)) (node (lf 3219847) (lf 882809992917844030) (lf 3219847) (lf 3219847))) (node (node (lf 85771907383428) (lf 8412580074508629049372) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 1130534358286712852) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018385) (lf 1071957876316946452) (lf 53332690018385) (lf 53332690018385)) (lf 3506485)) (node (node (lf 2080595991) (lf 9150611975841031946284) (lf 2080595991) (lf 2080595991)) (node (lf 918844288368394372) (lf 1130514568285077542) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076843046387410583718) (lf 8781623039076013375510) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490145))) (node (node (node (lf 1597587) (lf 981886982677020730) (lf 1597587) (lf 1597587)) (node (lf 7046750245) (lf 136352327729216) (lf 7046750245) (lf 7046750245)) (node (lf 8707854107422429315212) (lf 7453151215494289850380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 8191327236412815376420) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647215) (lf 13422362648) (lf 647215) (lf 647215)) (node (lf 8781505959783715651750) (lf 125351439925334) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769417) (lf 8191264172823892541452) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 1071965575314260038) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233367) (lf 8265123215508996046876) (lf 48930482233367) (lf 48930482233367)) (node (lf 105565935485086) (lf 1130534358420930582) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709890896033) (lf 8560262109091584475156) (lf 123709890896033) (lf 123709890896033)) (lf 3506497)) (node (node (lf 8191210140627843104918) (lf 112155958018100) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 126457663250626) (lf 1130534359763107882) (lf 126457663250626) (lf 126457663250626)) (node (lf 8121032777) (lf 8191120065332397817882) (lf 8121032777) (lf 8121032777)) (lf 3506539))) (node (node (node (lf 13221601413) (lf 981896874993221643) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649251) (lf 126457259802696) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 6272586616372495335436) (lf 16040730831) (lf 16040730831)) (node (lf 141303956054201) (lf 8781505954281794551846) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5435957261) (lf 16643981336) (lf 5435957261) (lf 5435957261)) (node (lf 105564995960976) (lf 137999850315814) (lf 105564995960976) (lf 105564995960976)) (node (lf 1558297154224275482) (lf 6125039689778361270292) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326231) (lf 8560181067388035842110) (lf 3326231) (lf 3326231))) (node (node (lf 102815008776339) (lf 7379535393577343860780) (lf 102815008776339) (lf 102815008776339)) (node (lf 869299194036617376) (lf 1130494776672829472) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789635) (lf 7305658333195195957270) (lf 15369789635) (lf 15369789635)) (lf 3260747)) (node (node (lf 123708011454621) (lf 1008926169741606964) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027399367) (lf 138002266783818) (lf 14027399367) (lf 14027399367)) (node (lf 1630363545429098538) (lf 6494001599448057430048) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3449251))) (node (node (node (lf 221195) (lf 1026940568519524363) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 1035940071327055948) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 828752500785184780) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007277) (lf 882806693846089776) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 774704903586414620) (lf 1812111379) (lf 1812111379)) (node (lf 170428463464470) (lf 1130525561656688652) (lf 170428463464470) (lf 170428463464470)) (node (lf 14832738461) (lf 828753600833699860) (lf 14832738461) (lf 14832738461)) (node (lf 3277089) (lf 8560226107782356140102) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305586188) (lf 112161729380396) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235375299) (lf 1103490771363348516) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 972878684648833046) (lf 1892455) (lf 1892455)) (lf 3227993)) (node (node (lf 12013838499) (lf 8043699252721969889338) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 1103509465208782916) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 936849888300892192) (lf 131407076245678) (lf 131407076245678)) (lf 3506559)))) (node (node (node (node (lf 548875) (lf 1008900880973791243) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 112163071557696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301387) (lf 1130534363923857512) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007267) (lf 855785095276511268) (lf 2007267) (lf 2007267))) (node (node (lf 112711552966797) (lf 123151745187864) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 136354475212896) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 909828289194442764) (lf 52232775720983) (lf 52232775720983)) (node (lf 3285391) (lf 999903583229689918) (lf 3285391) (lf 3285391))) (node (node (lf 10470203524) (lf 112160655638556) (lf 10470203524) (lf 10470203524)) (node (lf 1126002723126591642) (lf 1130494776001740822) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457315920) (lf 7674728321559367811092) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424567)) (node (node (lf 6375596055) (lf 102260353220660) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 1130531060959739942) (lf 1630279) (lf 1630279)) (node (lf 7047274597) (lf 828750302701420570) (lf 7047274597) (lf 7047274597)) (lf 3391845))) (node (node (node (lf 1409392645) (lf 102263910383674) (lf 1409392645) (lf 1409392645)) (node (lf 162734700544036) (lf 8412697187890150195264) (lf 162734700544036) (lf 162734700544036)) (node (lf 5436465223) (lf 8559955859918876213260) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 828759099599880230) (lf 2040053) (lf 2040053))) (node (node (lf 1433745) (lf 109958276907032) (lf 1433745) (lf 1433745)) (node (lf 4362477615) (lf 8412724223781565628506) (lf 4362477615) (lf 4362477615)) (node (lf 12691900403601495359512) (lf 8781695091172493295628) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3260687) (lf 972891881070067792) (lf 3260687) (lf 3260687))) (node (node (lf 1261056276323049492) (lf 8486511165991677591580) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 175926223028272) (lf 1130496975293464602) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005191888) (lf 6125012669280108625942) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3195205)) (node (node (lf 53328528777241) (lf 14630469684) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259987013) (lf 1130512369932877872) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608659657) (lf 7305766421785276301338) (lf 128108608659657) (lf 128108608659657)) (lf 3408241))) (node (node (node (lf 188423) (lf 704523) (lf 188423) (lf 188423)) (node (lf 837764100167843978) (lf 8486529204579442917448) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972615) (lf 7453178237092054122508) (lf 14966972615) (lf 14966972615)) (node (lf 9445854497302812229816) (lf 7969930279830390702118) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187981) (lf 126450683002904) (lf 1187981) (lf 1187981)) (node (lf 3959857203) (lf 1130484879725854732) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350171) (lf 8560009907512451268628) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195163) (lf 8191327250706466537534) (lf 3195163) (lf 3195163))) (node (node (lf 8043492070650799079562) (lf 837764095804915756) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027619828400288) (lf 1130507970812559392) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 57731139018789) (lf 8781397859094644441110) (lf 57731139018789) (lf 57731139018789)) (lf 3490125)) (node (node (lf 1008911880453079196) (lf 123152416636980) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 119311039013061) (lf 138003608961118) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676909) (lf 8560036935707285307424) (lf 15906676909) (lf 15906676909)) (lf 3375485))) (node (node (node (lf 1269899) (lf 125351439925259) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 9150611993433217990732) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 7010510422517748121612) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449862207) (lf 972878686393663536) (lf 7449862207) (lf 7449862207))) (node (node (lf 12013707411) (lf 864776894657495068) (lf 12013707411) (lf 12013707411)) (node (lf 16644571321) (lf 1130491477332590612) (lf 16644571321) (lf 16644571321)) (node (lf 6510338139) (lf 8560036929110215540756) (lf 6510338139) (lf 6510338139)) (node (lf 3522857) (lf 8781650087062056714310) (lf 3522857) (lf 3522857))) (node (node (lf 88521223348365) (lf 123156845821996) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 1103500666968145956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 7305766419586253045782) (lf 61029808136231) (lf 61029808136231)) (lf 3391835)) (node (node (lf 15235080355) (lf 119859250413626) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 1130525565549002822) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449944145) (lf 7674701306558673305632) (lf 7449944145) (lf 7449944145)) (lf 196619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 425995) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 8412634137495366893632) (lf 319523) (lf 319523)) (node (lf 121509793849485) (lf 6051198665889813790732) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023635) (lf 972878685588357156) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980976582794) (lf 12482723864) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 16643981418) (lf 12819243183) (lf 12819243183)) (node (lf 12617996333166656897046) (lf 7453340366678639755276) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3482023) (lf 936856486981271620) (lf 3482023) (lf 3482023))) (node (node (lf 84023517438318590189256710) (lf 123155772080156) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516155) (lf 138001058545686) (lf 516155) (lf 516155)) (node (lf 123710025212121) (lf 7969885233938512265236) (lf 123710025212121) (lf 123710025212121)) (lf 3440955)) (node (node (lf 12819112095) (lf 105560230330420) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821732469624815622) (lf 138001058709546) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274569) (lf 6494001596149522546714) (lf 7047274569) (lf 7047274569)) (lf 3359079))) (node (node (node (lf 4630683653) (lf 105558888153099) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 1008911876761583680) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 6272568601973985820684) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 909828290939273254) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 1026932871938015256) (lf 1695883) (lf 1695883)) (node (lf 4362477613) (lf 1035947768177016922) (lf 4362477613) (lf 4362477613)) (node (lf 136354476007624) (lf 7969669061156398088212) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195157) (lf 999917876880851032) (lf 3195157) (lf 3195157))) (node (node (lf 85231410240267290920763402) (lf 900814488306352172) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 1130511268944838682) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397715736690848) (lf 6272631657866327261206) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3162439)) (node (node (lf 87046200935750735069642768) (lf 868404) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852101) (lf 1130525564072607792) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542600) (lf 8560226083593100328986) (lf 128108541542600) (lf 128108541542600)) (lf 3506545))) (node (node (node (lf 1179780) (lf 15301640203) (lf 1179780) (lf 1179780)) (node (lf 26941055131661) (lf 13690912844) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 6125039685380314759180) (lf 1712209) (lf 1712209)) (node (lf 2056379) (lf 8781650069469870669862) (lf 2056379) (lf 2056379))) (node (node (lf 1319057) (lf 1026940568519524376) (lf 1319057) (lf 1319057)) (node (lf 12550824083) (lf 1103472078054785036) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 828752501322055700) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375389) (lf 7969885260326791331908) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 8043645201829859950636) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 1130525562998865952) (lf 5033746499) (lf 5033746499)) (node (lf 13134604255219358924836) (lf 7305703369191469744150) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3260753)) (node (node (lf 1335331) (lf 105565599039546) (lf 1335331) (lf 1335331)) (node (lf 15638012101) (lf 1130512370872401982) (lf 15638012101) (lf 15638012101)) (node (lf 7449960551) (lf 7674638256163890004000) (lf 7449960551) (lf 7449960551)) (lf 3473789))) (node (node (node (lf 42334217805837) (lf 1026906483658555416) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 15301640278) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 941365585509941392) (lf 7010528436916257636364) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 210014103650366) (lf 7453340386469849055280) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14161207443) (lf 1035913683047710748) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115739) (lf 1103478675661520916) (lf 34638576115739) (lf 34638576115739)) (node (lf 105784551419033653416149022) (lf 7969786154746709934100) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375405) (lf 8781623070961850581072) (lf 3375405) (lf 3375405))) (node (node (lf 990879889489084556) (lf 981879282807259180) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 112713432342723) (lf 1130496976098770982) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777095) (lf 7674728322658879438870) (lf 131407277777095) (lf 131407277777095)) (lf 3211615)) (node (node (lf 1351717) (lf 136351925076026) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 1130517869235929162) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 202317522337872) (lf 8560226086891635212320) (lf 202317522337872) (lf 202317522337872)) (lf 10469212171)))) (node (node (node (node (lf 1597573) (lf 864793387331960843) (lf 1597573) (lf 1597573)) (node (lf 15436406946) (lf 123158187999296) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898132676) (lf 828743704692031500) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056371) (lf 7969849213937586257956) (lf 2056371) (lf 2056371))) (node (node (lf 385041) (lf 105558888153112) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 1026943867054456918) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348761) (lf 8191246158425383026700) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195149) (lf 936857586492899398) (lf 3195149) (lf 3195149))) (node (node (lf 1294487) (lf 136349911810076) (lf 1294487) (lf 1294487)) (node (lf 864796144299262110) (lf 1130517865746268182) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490641) (lf 7969903248337021779988) (lf 141302345490641) (lf 141302345490641)) (lf 3375425)) (node (node (lf 14966579355) (lf 981894675969933364) (lf 14966579355) (lf 14966579355)) (node (lf 113263121064130) (lf 1130514568553513002) (lf 113263121064130) (lf 113263121064130)) (node (lf 7047258185) (lf 8781397861293667696666) (lf 7047258185) (lf 7047258185)) (lf 3359083))) (node (node (node (lf 1351813) (lf 105560230330379) (lf 1351813) (lf 1351813)) (node (lf 90068884532267570048622602) (lf 13422477384) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 7453160222693544607756) (lf 7449862223) (lf 7449862223)) (node (lf 141303956300009) (lf 1044936279760633894) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 927837191354318986) (lf 15033171992) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 864788446912544912) (lf 9150621013826612281444) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 828747003763834900) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 1071978769453793374) (lf 3162391) (lf 3162391))) (node (node (lf 102815008792731) (lf 1026915279751774252) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197744801) (lf 1130525562596212762) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181475939) (lf 8560027923010472411158) (lf 7181475939) (lf 7181475939)) (lf 3342663)) (node (node (lf 123705863954589) (lf 125351037157428) (lf 123705863954589) (lf 123705863954589)) (node (lf 119310502125765) (lf 104465953628222) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076801099) (lf 6125057710773940551712) (lf 61030076801099) (lf 61030076801099)) (lf 3252619))) (node (node (node (lf 1638544) (lf 16643981323) (lf 1638544) (lf 1638544)) (node (lf 1351106279510458404) (lf 126457528238156) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6510223437) (lf 7305631306099873546252) (lf 6510223437) (lf 6510223437)) (node (lf 2056413) (lf 855785095679164458) (lf 2056413) (lf 2056413))) (node (node (lf 14027071633) (lf 1035953265466703896) (lf 14027071633) (lf 14027071633)) (node (lf 1387172460461588500) (lf 1130500272888872972) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832853197) (lf 7674584206371291693076) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 8560262135479863541828) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 9150449846254446313516) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 134702523777060) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 855785094336987158) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424599)) (node (node (lf 3422904355) (lf 8412580091001303466042) (lf 3422904355) (lf 3422904355)) (node (lf 8560262142083443769540) (lf 1130531062570352702) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960551) (lf 855785095008075808) (lf 7449960551) (lf 7449960551)) (lf 3383707))) (node (node (node (lf 81000834017453136398098442) (lf 900814488306286616) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 123159932829786) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 7969759128750899150860) (lf 1728595) (lf 1728595)) (node (lf 141303889002688) (lf 8560262124484747264048) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 29139004497941) (lf 837755299711893532) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414164371814563866) (lf 1103496267847827476) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926708908190) (lf 909828289731313684) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375413) (lf 8781650096957661364312) (lf 3375413) (lf 3375413))) (node (node (lf 2214846491) (lf 94565114232876) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342661) (lf 138001058676774) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143297191) (lf 7969903249436533407766) (lf 131407143297191) (lf 131407143297191)) (lf 3342687)) (node (node (lf 6778363941) (lf 981886980462428218) (lf 6778363941) (lf 6778363941)) (node (lf 44535388921925) (lf 1130525566220091472) (lf 44535388921925) (lf 44535388921925)) (node (lf 958563) (lf 8560289137286418513952) (lf 958563) (lf 958563)) (lf 85769020735499))))))
set_option maxRecDepth 524288 in
private def p28800 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x400e028805317093f0e03686551f8540061ab849507353ffe32a85029ffb1c3414e8ffb804a09427fcc655087210f45d88a71175d1d1e03787469fef00fc7a44ff580ae00f401f8af09fe700f402b4ff180e63fbe22080be9fdb3f1c10d4feb8f7e1b0a7f4c6c30f7e1ab27f3c5f316793f960338069165d3f862ef89408d7f1f2c35f4fb59f6a3f6e150821a9f6b3ed47e6c0ad1f8f007402b46d38f561b4a7dac2a11f992fa632b83370641084e1098faf1f812c1e0b48fd08d0f3ebc02b4213842602cc7e3421395d6084c7ee8fd516b2030c14b80650cba3f845d382791fb63f1c0d281a1033a302c5938b4302b61a1c0918b068d0f013c7da8be90d0e02a4143821b17253f1e1098fdd052e195c7e34b07960e01247ba4fdb84263f7414b86571fb63f1e7e383249fb72bac1098fdd1faa2d640128fb11686056c7f08ba70cba09e40f18b93050e014401480c317d2019432a80bb034a06841fd8c0b164e2ff47da80e909823f6a7f1c7cd0d9d3f8657582131fba3f545ac80c317d20a5c03282530cae1954133825116ea009401480311f622d0c0ad80790d3a1a0c3668fe1064a02ec0d281a107f6302c5938bfd01d2130409c4fe184263f1c7eec65d0cae09dc13d8071053a3f727efc27b1fbb079412847378f961cda7edc13901523f663678fd78f9a1aaa7eac1970cae0a5c19e83248427084c5e94fd38dc206da343c0e9009e1a1a347c0a90d1e1b827e8c6570caa3f3e03781508473196c32b832106520a5c1a742138cae08e41098bbd066e0c9405682be84273f145d3821304aa2dd412b8fcb15d51a1e35486ab0d5a1a0c343868b0dc21b3c36181b7027213b408b4fcd8cae0ca27e5c0451f6f033c02b4fb1833a1c32406c0eb0231202e37186b78f9a1ada109c2130cae08e419442139f6e084a11ccfb105420a5c5c98bbd044a08345ba42138caa203440582131f8a2e9c05681a5034206740cb8c0b164e2d0c074823917fa29c45fa849512ed3f263ef87b89f8f0cdc5e94fc58cae3ef60388fbc9f8710441fb4f5f80e63d7a7dbc65f0cb6195405680b3017606940ce819718162d0c5ac84f309de13047db8bfd07ee239c4bc8177082214d27e0c03b00ad3efe3f087a18fa61e823a3c6570caa1d1a7dec29d0499084e5f48b591f762f4a106c20d003a084a7ddc6571f730ce41904be982fa195c32a817f03022d0c59388e980de1d1e07981548d1f1f2c354423996862d647db8fb500ce197c32b8655098226044a6823911d204e40bb81750d9e1b4c02180950d0e1a3c1fe86ab0e8e0fa4054835501962fa420d8c029f6f055c0ac815b160e2bac02180909f6b195421d84371f672fd45388bfc9f633ebc7d280569f5f195c7d6c0ad015e0ca27d5c2a11f53078c10d47b38bf21a5e34b87b29f4f13ac29a4fa58cba186c306803f0082158a7d1c35907453e8600f802904153e560208f308fbb19cc34dc7dd0d361f3e3e786588e1b195c32a832380de0552190c32301720c8223ec4a708c2169c23e469385fa1c4c38a869b0d261bfc3e0870d05b218ec11382e483df3e5438941ed83da07bc3134f8989ce3e227cfc1150432352a7cec08508513e6e3e187018fa61c027ccc0bd0a011c0e32c85130e061f420f4c1e900551c2e3ef870a9f2f0ae479547038fa61e0a34ac70306621a543914f958fbe1bfa7b1c2db0f7719647b1870285cf0454173476d8f761822365c76d0fbe1b5a34cc6990d953e4e3ef876c9f23071c29c4f8f8d2a1c3c173475b8fbe1d6a7c6c65706160c3416a824a8db31b647c5c7c70e053e260e1808502ed3e1e24f8f85822a125a7c1c61b0c1e3ca27c0c29d04913dfe14d824a8f0b12141b680170e5a1f2c34046398ce217dc3ee87df0f5911f631c850f0f8a1f1c3c2447388e602c423e4f7d862a0b927bdc1e703ca0c3a7bcc30b061e01c40f2829d04953dde2278f569eeb036402b4f7387ba017279bc35f1e6d29c6039844906be0fea536ca6d0b1e16745384a6d94de165453646538cf2194a187c657061d3dc605880bb03993dbe06b80589edb00240028001085e0ec42488393022e3dae39e86c58f561b127b4c1a302413d9e05b802a8aaf18ac2ab8f658cb21e447b1c7c70fa907a60f381e90c4d3d86224839e9ebf112c1fd4f5d8c9618cc1d34f5b81be0f6402c4f5981ae06540e54d1988a602fa65ccd251972124468c4f57833213ea7aac67b0ca53d4e31986509ea3035c0ca81cc9e9f035c02b4f4d81ae0f5402c4f4b81d604220eac4e30851073e0ea80ad039d3d261ed805a9e8f12d43294f458c5e194a7a1c5211e83111423d4f3f81b2016a79ec3d700b53cee06e8341058d3ce614c85ea9e6f01cc22483f28a5b14b4293866c8a3f147c28c866c89fb111423d80ad09fd13e627e80bb09f13cb62218f2c9e6b0664290844509fd3cce22183c707413cc606d83d100b13cbe22183c7073d3cb61e3847a9e57196419787d10fa61c8231ec4ab0c793ca6273866c9e4f0f8c26286590eda3c963ef87ce9e470a7c1264f2183d6092278fc3e30b913c76314863b0aa61f0c3c7c7d30f1d3c6e12f8f198cb21bec3da87d69e2f174478ac4e30cd93c4e1f184ca9e2311a423880be9e1f1f04786c7df0fb93c2e151821a9e1318a431e4f07856e17f2111c1eb0536088a782c4ed0902131231cc6290c71) (q (ReplayFast.packedGroup 6 0x421e0cc81a5169d42161e2847aa107195432b831713b5420627989d8a0ff0d045bf507d86b20e1a83dc0bb20f302e42f44a03817202cc32b81d703ba280a83bcba720aa2dd283ac65f0cb601a4032806b16922b745cf8ffd1f86125429a8ba10a162182839c28904fe2eb2838c57f0bd941be05c82c6a0db10dc0544b13975a0b8c5894fd7862a278a3bec01701523f5c34246b18d6208ec379c77d0de503ae0758f68a0d741ac5a1505583ca4152835c2f9174d1cc63df8730a0d3079413b5067832a046a39fc71d0e7d419619b82c6a0c701b432b82690499418614c85e8a0334064054505f83ca082a82ec7cd20b71aac0544fd985f202a47ec8136a0b32e5417c8bac9fab01c47ea505781a60afa82ac65700e2099c1275053890213b426350478172411a828c06904751c7e38f80a88c7718a431d504f8e1a03b40bd504d8cba195c13d827920970a4c1284fd58cae3f5238ac7e10fa61c52824cfeb0dc9411e05682c6a08b037416350438eb21c74353503d888640de1ac839e8093012408646a58de61df43525021852a0b1a23ec4ef08f93fd603680d304de40827eac1eb053609427d8c9b71667231407f891c960f141427c4ab984de0b0a4cbc2950435236631d86ed8cb21f0c3e987d084731c143da86ec82a3054418b823891a3006c01d817b02a51dbe07687170e191a3e34781b88e3f1eac3574717815a3fca349c0eb02391a0e14c8fb8887f0a547d4415182a208e632b89f482a31c7c32b82d30d2607dc0a88321159640dc4cb41518d2605445e082391666065c7ea8fb1160e009400d8fdd041508e611c819d1665054632b8151066e1c5c19482a515722cc4341843e8e2f05447d783390d2607dc0ce81a1034a2ca45848b3f11a2048c7fa41518d2640f459a876f175a0d0446c806f0caa195c0aa871702a123660fb80ad033e2f7446890431fe91c5e32f8025003603b438b820a8edf01bc32a865b0cae0aa41a6819302aa054400d81c300ad1c5e137817a8e271f843e9876e8d270b4c34990450c5a0bf438987170e361f7c3e3872b0dfe1c3c3f482d905ca080410c904711b219d2823c6750c1a186c32e9049208e195455b84f31555412632a8ab509e62a9a823c5ad0abd41168228675208e1f82822c655139613cc4e146938c521a4c822863b0f86411e3e987151f754116306861b0cba16342d1855f13a51a4e31482d30d25410e01f904295733ec47d78aad8036015a38fc2d30e3d236632a8ab909e62ab2468c65511b213cc468504382463d3c5a7471f85fa1c4c3ef871f05720cba3e2c7c70f8940fe35880a8a07b2cd43a38b18a0773f547ee4c098ec21e243f34a078c5a0b3c16d4a0384a22e62500c6550cae27fc5038a01140628142778591181140ce32b831713c540c62788674a05b0b3c16c502b97b210e45f1502980de195c127824d004a02e43864fc583262c1a3a3c19b0e8d3eee169831705f93ee622385e8968b2cbc2e08b3a95df114c2f44aed888e02fa567c19d0651262606790168d0f1a1c4c48acf02b22b4a4c4c15f02b62bb2343caef1652057456a411983420462341c17d0d0e006c808868b02321a0a345c33901ae072a341d02b161205fc585443f84261a2c0288285168a032421f898900d602a435486830d3a1a1c016803b007e01047ee8fc51f6a089456c8b65080601f27dacfb920522b724c4c213131217cc81649898d16084c32f865d0caa26247da8fbb00e60fec1fb801f06b63edc2144fbb8be62fda7b9c03f1ee53ed632b80bb017a0ca24c4cfb50c26186c2c582130caa036c02b805f0032007c01d803f07b63f7481989891f7611041fd443f8caa10ac2198439087e10f48168bef034a140a816c65514e22fdc06d83c700bd3ff632a8b9f14e22e725a2c68b168a084a7ddd03116d13ee612d825716b92d167dd8b4500ae036c5c1c5f316a92d1601f87fd844a2d12361c1a1023d1a2e10982851f6a195c3618b830d1606847dd832106520cac05a80bd053a2ddc08c8747165a2d1c0bf903f0cbe195401380eb07f62bcc0ba8b8702b217043fe892b015213043548b8d0d0613fc370850503711a2e7da8b830d86084c32a8b0f0d1606040c78b47171a3cd45c54b838cae018c0338069165a2ddc0ce8ffc8d87030481e468b9f6a2c3c0278213207e0a1432b80a90d521ab4341868b0dc21b0c39d8b831f722d1a5c5c5f317112e0e027903f205a048c0938af3171600f402e83cb07aa015c1ee8b85170602b40588b8f06a640ec2b4839aa05b40b402786570caa045c190832b0376141427c84f11719410600e8fb6a07f195421c843d170e29c45c2503d818a3f0456d502d81c603a4816503b8caa12542818b8ca0730334054503785b207bc17e50358fbe1c4a819c56b0ade2fca818c25304aa3f145cf502f81be14ac0e9502d9f622cb27cdc62d05b23e6c31d502b8302061c594502984aa2b6234fc7cd0d3d3c9630486591e4a1ee2813c629204b1a6c33a50239e1a1e327e4c6091f921e32810c0450121407e3e686f0a03b113c7ff49898bb2262280dc17f02b602a403d90198d521f2c34e501780da00ec04850158cae1764502501380b2404632f900f807600f40bc4fc388823f0a806c439087a2faa348c73f01521a44359500b8d5a02a2804c5f31741401e1a980a9072a1ab4802c7bf0e75) (ReplayFast.packedGroup 6 0x4d4038829302422c8485690e520c601c482a82930cae0934129825100ce184c30d858b201a400c0eb8233158a2fd48648b8916b61004063803116fe406c8548b4697eb0b8c58f8ad1164f0c5c4f44ac580ce2c9c6018ac520ee2fd40749088964304848728657026a01c414982512136036405f845502420074884805b1e220c5c59050ad81c242ae22280be8243195c09a807105260484128509b826a4184058865700e20a4c84ccfc704a12dc65ff8bef16e22b9c844c35700621004063807d2033005c4fcd09b0d41212632e865f084a195432b909d163e2b44341c401062e279a090c0250241064680c807c826b186c30986570d0606445a28189219e2f645c08b99042640742e0858b17ae2adc2b78135140906464248b3521760642424d0bb219d1a0e7f28655023e1a0c5a2884913f242245ec821301b217045e090a92156140c495c38f0caa426488283c700b600f401d90110d0e24aa855c44f215542a606c8341215a072a844d0e505f2195432b9089215227fc87385c121c142a632a8503221142261c7844f21562f8e884908b210619bc1a08bd293f321243418b450c26186c32b858b13f22f645c08bd7042603642b785c121fe2ada4fcc11f21ca21243418b45023e43747f288991ffe11144fc4b1b862a23e24fcc2f913f2184c30d858b0cae2c245c985c1062a2dfc1a089e29613195c1718b1b164e439c85449f985f2195432b8b0913fe17044fc8b9296130be4806900313f22e4c5c49103168d27e680181dd05c62c6c5858b1f164e439c2b780cb2111226617c89fd1132130487c8c0a9093047c88348278076016a17bc2f709862f8a341c11f0d062cd4596882385c62c22341c11f220e27e41c78451203a1a0c14c865f0caa197406c80bf00da10944118bd921322f6c4248ae29047195432b82f9104e20bc411909d07c643424fcc68305323f948019061217610ac4fc8bd917022f5c5ee8b1917b60d5c24a84c1178208641cd90c71e7643c24fcd0bb0d060be4886910b1133195432b908313f20d0444c8115162d443632f865b0a6a2c84885d09d221243461718b86964343445905109898242741718b8ca20f437c5cc510597ba2d3c32f86550cb614d45ed850b156544060ad8aeaa1ef302c32f865b21ed43fe5028133126642b6808805693fb0be44fe85c10cde42b24fec6130c36162c06c865f0cb62fd460584c113fa3e9487bc5352202300a855d0f7071e110c87f865b0cbe14d421590dd21562f745c68c0b16ae2ffc84580512207032c82ed05d03bd42ae32a84c1215644045a782130a16170455951018caa195c17c866f13f6142c5ac50f78162186c309858b08aa115c7d290f721ff2f6487ecbf921f719bc5fe50f7a1ee2f7460582f921f3170485650f78c26186c2c584c1215627f455b85c1042527f632a865705f219bc4fe8b930ada303a7d2c3db0b6e3e9402d50f5823643ce00d8f4ea1e32f6c0658b4ea11b42345d3406180820182877c03b1f6d437686e8289050e2e0286ed0dd17312f3e5e384c1179d43b614c82c68d771eac35d50eb885610d411f8bd6a1d30cb40da50e7a1ce2c9a848cbb1172a17045de5073a0e642445ca50e78b822c42872cb1d170d2c865c682e31641438e59390e185c62e4a86fcb7705c62c4286ec28d16ed436e0128996963b0b8c58e4ffb80de3fec0aa4191831a06445908747167d2ade5c082130caa186c309858b17ae15bc55b5083862a420a86bc32d21053fe67fc8bbca1ab0ff423b50a7a14e2e9a855d0ab21aa435c86c866f211543665ed844317ad435e86a8c0308862fd286ac44708a22fb2869c2f717c5422e32a865717de2e946058a7105f2422c5fc484988022122868c6550cae27ec27889f8a19f06240c58bdca19b038486547438f9a1d0a865c071052602fa1fbc07307ed43265bb906315b5431e39c873b0f9a1efc3a186ad07d202a42008287218b2b8c8318b989fd302a47f48116a18719545ed8f35169d43060699070a02b19541fdc07307f527ae2ed901493d3197c32e80750802109432b89eb0bbe27a2855c445089e2fb2838c295017d2b0e5fb8c030b822b0a562cba720c62baa0efc6cf0de21d0c0ef4ac3871e186c309865721562e2211fc2a320e1078605880bd0585077e17c82890312019c32b84c3002a17041f58241105e08fc1fe801103b607840ef8253026e055c03b8f2515862b140228098a17f114c85ec2a30bd142ee2299060a14f429c5d050b9817a140a85bc4450a0542d6141828d16f142ce32a90b188a6140a857c569140942b65c68c0b0c36184c32b8bef2157162c854c56f1409418e149906297c716fc792421384262f8a853c5f31729429605882c6a147095c4a250a18cae01c414f82510052195422683faa13f0a7c2f446b38d6602a284ecb2109822c727d9cc0b09823eca84dc7bf0d113ece32a8fb2a13319545eb8bdd14e213045ec4ffd9ffa13045d25097815a02e41614b4582a22d145a143e7a10e2f740cb8b56802b0a2417c8013002a04f41f3824085c30b84792500da01a2fd421a8bfca12b2f740d18b18a1271aa40544945865a0be44a25091a0e60a0c5cc508fa11e0a3c1488b80a11f2e4c1468be28927124c792508d8cde2e62845c5c113fd422659386550c36184c32b8241140a1bc42c587cd14e21aac58e84390151))) (q (q (ReplayFast.packedGroup 6 0x242c48286e707ca1c7a502c6af0151280e32d8111069a43bc49949fd976e279e26090829267197c32e865704ee05dc49982f913ce27a42608b5721462b9a4f4c6550cae276c4a6832d04ae2b524f3c6550cae2d2c56f8bb702b6130447e49338caa2e5456e8b49174a056c19684c112090486088812116ee0be449983e716f22ddc5c4865f0cba195c13b842515b6100412b8948926704845bb82f902222de432a865b0cae0d345a3832d13b613048588b8c8243044409090b3113124ae2169038913304ec1f3c03b1e9d04ee32f86550cba195c13b842502760be441583e717662ffc12b84c1129920ae32e82770caa195c56f8ae7098225347da8683807e3d3a1f3c6550cae10044a489e704ae13045db413b8caa195c56e8ba5174213043414121822242d432a865b069a048485880cf00a2062403381a705f2077441186ab0f9a1b3c378823b04a6405c1f38157027604dc074909c90471c5c5d98b5517fe03248364717885a02a406680cb16950f9e067865f202e20340ba41a78cb6197c29a8655172a2d245d28ba1065a04ce260850b1459048632d8111069a197c32a865d084a05dc858865d04ee197c32a865b0cae14d409082f907ce130447e89e713f6276c4a6807703622b52090c65b0cbe14d45ca8add16922e945d08401065a142c50a41118cae048405980b902fa044459a8b3b165a01ac028828d20f62d145a1905520c60934128843916562b4c129801d006204cc0c880c31652065441141338806100459b8f311679044609080b90166195c08881331702069c5cc905504a22d8485d822717bd069e09989332056084c84781211702280c5ec811102fa02b42e08717034e421c41583c7104e01440338ae3018602a435587cd0de2016c11e803f04b22d82415c121026604445c08bd91266084c2e087170c26069c84381992056423c501805100ce05f405d80ad0166197c30d865d21e202a435587cd0de208f4129882b00760254854841f0b0621261ac83c3074120ae5ed8bd90cbe1974571842502ee10040ad8910834f069c5e0834105d51c5e0568195034624aa099c133170e2c74499813317fa2b1409041339266044409080b90166186c30986570266094401489fd0cae048405c80b302660944014865f10920664831817720aa08cc309882b1266044405d860d0c36196c32e84252176160c2af83a10796192c38b831711320b8c5c489e921911c5e6018aeb181e10045364133824221240cc882b126604440568133078e209c38b49298b823f5a38bc65f0cae05dc86f82f921c6170447f87170d0d04ce0cc892902652126309882b126604441c78121017202cc30d8657034e2f8c8318251005221244fed0bb0b063cca424d0bb218d20ae4998111071e048405680b90166195c0ca81a310560f1c80989fd003a00ec128884893fb02b402d48498caa195c42482f913fa422c33788fd22022d624fec65709823ecc5ab8ae70b82056c47f4849974e19bc5d2482b8242068c0ca8933211e04441c7817d017202cc32b8b2100ce195c42482f913f2302c8458b5717fe10e42e081df01961f34355882b015127e6260866f21ed24ce83d8120925302b47e041338cbe197432b842502ee437c17c889905c62e245a3813315b5226632b8b0b163e04cc56848498cb6197c29a86550cae2e845a48ffd174a142c18b89fa87cf195c5738b5717fe04ce0ad840111f50446033812102fa02ec8019061201a423c4248bd91702084c5eb8a0306ae15bc0888b1901d204cc2e08b99218a41545b08031002e1a143e686ab0e7202a480080c307cd04ce3098b81017641841098bd70ade186c2c5865f0cae2adc50284c102662f7449981990e2e05d2088cb81017641841098bd70ade184c30d858b0cbe19540888195212a2d3c2608ab70b822e64862906302b605dc4944849824221245c38b1d017641845628bfc9093212409080bb20c2184c30d858b2006019c05680b90166195c4fe88990332438c584823320aa0934128825303ae2c945c28b0f168e43245ad835701d2056c01880c3002e27e403c4b2585c62c347d2822716492c26309861b0b16195c7d28b09170a2ddc5c782f90b8242ba44cc9fd024202ec83080ad017202cc32b8899213204d2424c121017641844248b27970e2ff458e8ac5834619bc5fc4849824202ec830908f0c26186c2c5900d2006019c0be86550cae27f44248199158a01d483190e3161243245c48b4705f21704065905d13fd2c261718b0905f22c42562c6130c36162c8718bf517122c9c56d48498c2627f409080bb20c2186c2c5900300ce02e405986571132069c09a905520c60934128884904a6075c0748ac516e213045fa907f210527f609080bb20c202e40598657032a068c4fe8135164341dc1284135a11a2e92090c135165a2cd40908822826b426c32b813500e20a4c1288b210426036405f8bfb071e42ec86c85ef17bd2fee09a82331642431482a8b6100622e04028909b2056084c5ec8067211e195c038829304a2075c5eb83570ade048458c80e9030e005c34287cd0d561ce40549001018e030c8618bdc9643426c32b813500e20a4c12890631642407484481212176431c5fd8bfd0bde2fda863c84921c20b8c5c485ef171d42ee06c801d21530f3402d508981c2110c05f507781b23f1a590d09b211e) (ReplayFast.packedGroup 6 0x15c32a83e5815a02c428141a7834e27e417c8bb716ae0cb4120401582220a8c7dc8014847f197c32a865d0cae00f401d901100821a1c21388fd11fe0f8c47d4015822204d415181330cb60d340c48fd520e63f9485e80b7016202ec2298933034e08fc1f2803b10461aac35687cd0f7e1b3c378873b002a17947ea8135047e159c2bc868f0752016a347c68f072a2fb42fa8bf28d1f10d42168bec88b3010402b41338266044211fc65b0cbe14d432b8053173a2fbc5f68b5105f2142c414413588a208fa099c43f01b20a547ea865d058604867e08278822304cc0908111165a2cc43418225165504ce0908b2d02222cc4099813508b22d0c7f38b308bdb01c479141338222048459a865b069a2cb45988b29065a04cc22cc0db044a08a45958ff7168104ce59f8b291676054432f86550cb6197459e85350a1628b41f18a1521de1092090c111024204cc5c08bad0d0608945b04133824204445ec8067169e05fc099902b0bda2eb45a780c91702014414080a90d561f34378821305c2036c1ed868f00b62e6400c84588d1f0a040ee85c1047a095412b8b611f962b8a2f6c213175a16fe2f88bde88b3036c32e865707b63fdc02d801d007609ec12742e184262eb42f98bda854f0a7c2f6413b807e016a09ac45320f23ffa099c5d515961f72090c111024204cc09d813483bf195c17c8928827704ec0ef86551e6a0a9c5c586551e6a1a0c48242a7854e066430d86130cae424482c80d7105e02fc4f5844f0b15077e0ef8bbc826b048487e81330276048409a82e1174a0be418a824085c3279c09ac133022204d45c38bb10d06200a09ac111026604d41f380710cba195c11d80af0d0609ec7e3824e83bf1a0c38b413b80e2195c06b868300ae007401d904d049d04d609a8111026619740568195037a04ec3418275202d04d608881210266077c17081210222195432b813505f2170444c86b113fd0b8632a865d0cae2e9c8358c0b0d06130413a8b7504aa25320efcb9513de2262099c12103be2c9c0ef80b90166196c088834d0242195c09981a308b2093411d826b05c22d1c3fe8b4a85c3420c261868f065a40cc38b85bf10562b1c1708b0e905708941718b0c8e2f1c5c5c9468f96262de222cc65b069a20ac22c8b4705c62c2a22cc32d2066439c87085c105c62dda099c65b02220d3409989fc8483195432b89db13c613042e08c0a83bf196c088834d024242d40c4865503be2e1c5d88bfd16a60144196824121f62fe44958bb116a60324033865f0caa2b940bb823b02b602f448584ff0bc21414347424197622d4c1968bfd0cb60d3432b8b9f05f217644f141df822204840ef84590266090432a88f90a062e4c2228b8a91f3195447c892b8a0601c432b80bd088a093413589058be608945b648f98caa23e428140598a0a033c01d81b902ae024c235805891f301c432b80bd049a09ac38bc22516e904ce32d8111069a048438b88f90266279c5c648f98cb60d344f38b568267033c01d865b069a195419688f90266176451841338cb60d344f3832d120a13d4099490589862b3430d86130cae162c5f7856f13c2434c51d48f99816130486b47178cb60d3432f81770e2e2d643378b568e2f195432b832d0e2e279c56682f715cd1c5e32a8c0b15d613040ad89048267196c1a6865f0a6a04cc5c18b5882670cb409989e70be62ffa099c655180604cc60544598cb60d3485a818900ce19545bc8ff9177a279c5db82410076033c2818051088a113c5d98baf0e2e0d5c2b786ad0f7e1cec02d83a90729090632a90b9047701c432e86571fbe09320efc65b02220d3409090b50312019c153882b1406116403680cf017e10ac222844f200623e417c894f12561aac3e686cf0de208ec00881dd027a077c5c9423b819e00ec036865f0cba08ec12082530b82025420f8f3d0bea303a47cd009174d116608881210cb60d34415865f0cba195c13b817711f211645018655216e0444090865b069a20ac32f817711f20be432e827713d2280c32a850303ba014417c90b50312019c215844f12921f343558717129f2b0c5f6494985f2019c37881df0476095c57548f98caa195c5d38ac916922b7419682f782b6241447c82f7121520ae32b909120b23f5a090c65d02220484038829f0cae093412881e5208209ea401c22516d10f9632f86550cb6195c5a58bb7019e130405f84470a6a2ecc2858a2d062627ea090d07b024104ee08890df07ca27bc09d44f5878e016a22ccb4721462b6a090c111216a06240338121170e2e7c02881dd05f2200c1f38b9f1762197c32a865d0cae09dc5728257018a253411d86f10f9a1aac05484f517f23cd45fb8425085e25245f58459080a251c1e18be490072e7c17c8bb10caa196c1a68b53065a42c4295c6550cae276c8408bf88243044432a812114da3cd429589ef07ce0f92358c6551e6a047c88443e585f2044485a818900ce195432e865704ee20ac12b80c5129a200c4a784c107ca2e3405481dd0d6127be17c86551e6a195c5db84c113dd14ae32a8f35216a06245ca8b77174a014421b84c107ce195479a8ba501be019c56e80c501521abc3d5877b156e0734282852b09ee2e8c247848d16222e7408d80271e5d2ade8088f4e94db048422386550a06280a38fc18900ce19545ca8add1692056c062832d0372)) (q (ReplayFast.packedGroup 6 0x17247cc0db1e9123b6221839e8e430b643808721065d238e28681b691a3045c362801691331dd4262482f8e5e0ff41b7482b8a12123c0db9049022d20a63a08fd2904f3dec1054823834a13ea346c68d0dfd200e01f80568ffb15b43efc35307291f6e20e80948fb31ca432c476186fa17347c1855c8c131d8430447d781aa106c04a47d586b20e22352c0790d4a08f23e9c6590e520cc23e8c2a5064d1f3638586fe8f971a6c33847c781ae3fca3dfc7870a1d1ef61e6813a8f7319242dd419180ca06423dac0c320351e1624187848f5713ac83a47a58c5e3d723cfc6571ef11e6e3178f468aab18ac2aa413780ce04da03ec06500f908f6034823c8273019c09c413d80ce04f21cbc053072d0e56029839480f3019403c43eb80d60faa1c9c05307250e6e029839a8733014c1cc4117809e045a1f4c06b07d101ee032807a80ff019403f42dd8c5a0b7216dc62d05b50b7e31682de85b318b416c45518c5615422a9c62b0aa51db63e3876c8f231f1c3cd475f8f8e1d7a387c7c70e1d1e263e387908e931f4c3a446898f7e1a223b3c7bf0ecd1ae63df86b88e831f2c84946818f961a02395c7cb0e811ca639587288e371cac38d47098e561c2237ec72b0df91bbe39586ee8dbf1cac36f47878f121e1a3bac7890ee91d863c487608e9f1e243a746dd8f121b723cec7b50f491e5e3da879c8e9b1ed43a647938f6a1e4a346c7df0d191dfe3ef879e8ef71f7c3cb471d8e3a1dfa3b5c71d0ed51d6638e87588e6b1c7439a47698f561da2373c7ab0dcd1a163e686848e5f1f3439746598fb619623b7c7d90cb11d263e886588e771f5c32c471f8faa1962304c7bd0c111a363dc8608802f1a3400b46898d12005a342c685002d1a0634080168a5705fc29547178c5a40b2345c1970d151bee0388f7e8de301c47c046538c5e194a367c62f1ea51b363178f548d63036c79646af81be3d0a1f9c07307e502660368098812b01b404a455f8c62157a1fac07307e90fe603983f884a301c4128424980e20922125c07104950936038824c8d5b01c4790424f80e2093a185c6570615192e317864a89af195426b44d98caa136226dc65509b5135632a84d4812701b4049409180da024204bc06d012d1576318855c8acb18c42b245618c6215822b1c6310ac51936317864c8ca318bc328464f8c5e193a186c65706190c2632b8308829f01bc0a7414d80de05320a9c06f02a5069e03881a68d570d7c7b046a9807e3cfa347c0db1fed18360208f4c8b870a9457645bf8b9a19b2295c06701ce056409b44f58f6a1bea249c5d104e90bee0ca90f485ef19f478b42e18ba2107a120c043020d08fe0cc851d039905560cc850082a33dc4280413589e225da090c71d0e91044601f8f7481531f2c366401582422f1c00a81211781005600a81210222064c098815101523f5432a865700de0554012821b054604d2054c0150e8e0484054411182220052090c01500de195432b8121032643cc0aa4133804a086a090c65b02660d3417541118ede048432f80571f6e02b40884213804a3f34386420f815a015a0d3c657209504ce32a8657002a01bc099819302aa006c0d340a981522c5a0d3c0dd00ad04d65cb85c117a504ce00a8f75024300f4037865f0caa195c468411182f63f42054c2e316fd01661008f1c802b04447ea8015168a04cc1518fa916620a8c59585e5045615e45a040158152044400a8059175a035c7ea8b9917b2197c32e868300ae2d8413a803d00764044020825515fa2b8c09a8bd48153069c00a81110242083c10980a917a5084e151908315de2f3a107c0d70cbe1834309865b00be015c80881cf03960bcc25a81990c960f6c2974121802a035c08881210cb60d2402f8057003a083c306861b0c26196c178821f0b62192c1e58580841f044400a80d700ae007478541df83c63c2a0d3c01502223f5409080d7173e2e5432f865d0d06015c13a803d007640440208af515ba3ed45cd8135884e057420188e28243005408880599faa197406e843f02420162054c1df178d016606e8295058500560888fd51fca1974099801517b22eb45cc80590426170405480db026a016c01e803f0076404413a8fb50d0e23b209ac213175a0f6c2df40a9802a2f640888fd51fca04cc170805985463ee48758b4f02fe2eb40648fd520e604d45eb805301521abc3d5877b17322b2c32d865f0caa195c5ed90bd08a614d45ee84c10a1644144fd84f70b860bec24940158cb604cc1a681111faa195c00a8bb116a62e7c19682f913c614ac85f85d917f900560998111002a069c06d805905f208fc27a81110266196c1a68015034e016417c823f041e01b417c823f01b63f5430686550c36184c32e8f3100b60f6c1ec85810aba090417b8275012a11ac27c42f783c60842120c6130cb6183432582f90cbe09042998a01212217041968b58841f3f5432e827705f2036c306861b0c263cc402d83db0b02157410789eb0cba09dc32b8bbd16b23ed44a2420f83c6083a02cc0db0cb60d347ea9073172a2e9c5a4832d00b20f1c4138b491592197c32a865702ee0bdc56e40599faa2e545a4832d0cde2e94064843903123f9432a8b9d00a602a435487cb0dc21a3c036805909f11a3e029866f174a197c32a8177160e1c7a0d3c1110266196c1a68fd5002a429c17c823f034e) (ReplayFast.packedGroup 6 0x1ae4368494f82be253a62fc02f0186317a5fbcbf70bed430e12d807ca17b15142ae50bb89ee1c7436350b9862a19ca85ac73d200a1b14805800d022d42ce2a2855e8f6b019c3da45898e020b7a2c2c5890c2a16126c8c1811b15317e0af892a989b31346c8815d18bd31360af8159189942c62e8808f085142be1ab83e89ddf1c0416c492b80f624ac0814eed8b9e19b2390c2cd0e411a3634682d89caf2e8472acfd305b139367768e551c9a15a472b4eeda15e3bb42b58eeea15f15b42b78f02a15b3a8c2b78ebea14f176c33847bf8f7e1f9a851c3150cea427619787298e521fa2849d0931f0d426e270866ca133173c2b250958a8a161a849c75b0f0142461ee805ea11f007410d508d89c205ea845c353075a0e4a843c03b20d523f602088fca10710b41ff83e906da1cc43a2508188a20e8283fc0bb0162074a83dc0b1015e17aa83cc41520ef0d6c1f9507583da086a839c4c1027941be19c8308a0db0d9c313506b819e016a831c44d06ce0fd2830c3e109b1417639d879d0b8941663ce8772a0ab26cc48c80ff1181337666e8ce1092232c2365c6cb02c5413632b866ca09719f43365049807a0172820c53f0aa140fe2728534a073065c5ed502b89de40ac30190338b8a40b67df8670a05713bc5d99016a03b19ac0bb8175008602527f4c5451fd1406e2ec8b8f8a7e2e3c2e2501789de1312809c5d70a821712806c5d1011e09da804c379070200aa198c31506613ede3168fb6a00738b471b85c11c8140063c487b09fff18cc7fec67b0c993fe638f8f8b05b13fde2538b3e9fd316bc2ae4c7584b631d26bbc45d0bed3106039806f09c2136261ecd7718820ffc61e4d778802100c6bb4fe797be14427f2c46b0a713f7e08681789fb3139c2124cbf999232fc0ad8c1e9faf01b4038827704e6173c7b04fd38f261c127e8c2cd01fe0b6a7e5c2cd05b53ece036806f1f653f0607e81789f6f1eec38b4fb58a7e154a376c6290dda16a431d4fb389ca071c0bb4fa58156006402b4f8f8b42154a7c1c06d00420064037810d02e53e0600c802304153dfe39d86970bed2c4e58982788f671ecc39d4f79816a02ac1634f618032008c1084f5d8e761a5c2fd4f558b3a154a7a9cf8f0fc53d3623d84249e93176475f4f478eda1f8a7a1c0b501560b0a79ec6970e75318e0ae8c629e6b011c04a4f318bbe1f720f8c1f103e6189a796c06904fe40fa791c5011e4302b423c4f178ade0e626bdc0431af3034c13480949a330674182814c981f03740cb80be98170374601c199017d2ffe22883a497fb0a4c13381e504912fee649802f1a09155629f855497f310041ff8c2297ef1a5c3e44bf58e26131a5f9c2eb0c9d2fbe6bc8d7b0ad6351a5f6c4c107d12fae2bf821c97cb17041f54be3830e03a409b4bdf8f0e1dba5eec03702052f6e038829d017d2f6607280e918252f5e07c832297ab013c7f44bd3816202bc2f440998ac617342e78098979f09fc0ed825504792f1e21e856907292f060cd80f302352ef60ce830516a91bc618286f0976f171c188823306112ece3ba87e717631764338427184e20b26069809485830b2405782c08e473e2c3914baf89ce023c0bd4bad8b5216844ea4ba397460d3a5d3c4531e712cd61888b34974727ac29c4ba18a7a154a5cec5710ef61e325cdc51117331e1c3f3410f8cf619b2085c10f0036042a5cbc5d90ce52e5614e83269727035423c4b8f8aa21e243d1438d8c5a1cea1c2c385003e0e322fec73b0d2e17f25c6c0d501292e2e023841517130d6c1c34b878c9618542af4b85859a1c2416c44cd89e613325c1c31305fd2e060a281788b931f3c3bf85c896c32d845b84b798cfa14ba5bbc4eb0ce12dd639d879d0b950d76310855f0aba01341ae83868def1dfc37b4b718bb217225b6c1c706952d6e2708b5a96c31dfc3a54b5b828a135a5acc54900552d5e27784c896ab0a741924b538e5e1d4a5a8c5490a8e00aa5a7c2b704c12d2e3ce873a86031f3c167903506012d261678300968f07941254b4580d6019459e4b4180d601a459845e788a6179a59fc6ed1e112cf622f8408966f019c03281b102c52cd60d4834a966314fc2e54acf853a0c145674b298e9a1b6a593c06b08721d02592c06d01a202fa590c01b04152c7e26f84da929b0d641df839e80f306d44a68078963b011c04941d587ee0fec1ad81d496331a7c39c4b1782be01e2589c63104212c3e272817a961b00ec0494b0b85322c2622385e6960f03cc83345378ba2109a298c5370cca14c257ec079129a06da57ac6cd0ca60742575c0d90d4b010479e41dd850e07743524ae7818e00cc202807c95c70b0c05e847695bf010c0864adb8cde17ea56ac3d900bd2b4e25f84fa95a311142804acd866e0c9a565c297064d2b268778172958f41bc0e5436186c60d843134ac580d20a247ec4345868a19b23edc2710fb52b0e01d8ff504de02542738174956f03841634a6d88621d02501c52103a5280606c8ff293ff2ab408c49fd8d7e3f4a15fc299057d27ee14b904493f3069418f49ef863a02fa4f5c297034a42b24f4c1a51289279e286846293c70d4c1c945c38342170a4edc11b004e0e7a4a7c1b700f6253634f86e29293113c1d34945854a3462499c44f074924ae35c86a092530d64485c44f073d2416012810c91ff101403d48fd87aa)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc0d68694a39313bc59c51c7840a46ea8e2c1311f19470e18a9024a3830c3c185829d049546fe188830c9dab0ef41dd83b51da9442616680ff221205928dec629167d46ee3168b849e570c5479551b98c5a1d228dbc20116bd1c8618a8720a36b3c144d651018f2644028d9c2010e413e762738f9c82db05b413c51b18cae3ca28d7c5df0ce146b62798a9ea35707fc78e51a9803e015a8d3c60b0c1e16027f6c0d91fd946961128c18a34700744cb51a189e219c28cfc4f114f52d662b2855f07062d628c8d16b151140e684e90b89fbf137c8c883ed028a41b426b86210c4a1e7c1858563082a0e0c0bb8fdf20714676311879e9fbf02147ef519b8c5a1d243e1918d0c7612642c683dea333081488ac2cd05b141b6270911486cb0d94836511da1921cea88dd11b223a44440a28fde970b2e1432c511b804a009c88d519780ee1dbc3a7840aa32b01140495193893a244a34ac3150d29152e154827686cf0d9c2a551918912052c26b518f88820fd28c6c62d167d462e2788fe6a31301041ef4f658a7e3d942a9505d8a7e41728c3c44108f5236e0d881ad11b546161fd84410851460e0d78bdea22f445c483518181760c9a8bfc02707f52a662788a98a2fb0a4c128517b804a009c12880bd07f5459e05c80bb22cd45e614e9177833a0c928bac027003e04328b9ca27143a45b48158a1ea2e311842d585f6a2df11b405f516d8c5e19e4336516b893a29da88cc44d053e459a82cd1190bfe18042e59059099544663e78b751f2644628b4c1f303ca157a8b3c25100520fea8acc9af22b226da896d12d0fc53fa61be8fe8a2cb066c079814ea2c7037c23d46958d2a3f2a8b0c5ad0a8a454a85ec5ad2179457e3d0915d8f5e17da8adc4610bed45562d69154a2b340ac4d85157968617e41128570a2ab086c2c251538c6616028a8c5db1475453e2ed8a94a29b0c544c8514b89de13c4539514989de118477d514789e62a82391cfcb0e460cd28a2cf0d167101662d18058a287007c1084b498c1619b23ecc2bd04f5043e317810e86671f6419947178172074a0f7cb4903de1c5a8a0c58b0b0616c41cf513f88d612d4297513d8b62160a89dc04d085144e6236913786fe10a2892c62d224944d681889c2a2672dc42ec879d22631f94339512f870608242b1512d8f8a18ea3d1c76d0f4544ae31489b8a253176c3395127832602fa892c71f1f163f2a891c3830851448614982c6a22f06bc4504e578c56395a886c49d1175439e0f28210a1931e7480950c7999a34842858d249caf14fc5ba4afd8b1e395a562c0c315f920ae0c2882a831306245624ac381a62b0a5cec58f17391a4621d8690929f030c4a74b138cce2c4a841c35521053c8e2228f22928b01b44a250c381ce431a858c03121853fb614a8feca05717648155073831641ca78bc43d1e2d23fe06388fe981f0a5c6074b17805e2c5a266c481099942a62709116a14310b487348e1833e23827eac19f0a513cee01790c897d7139c8584ba185323cea5a1c58f17412cee1518bea96730c5433a47db81aa1f6a4ffc0d913fd2cbe06c90a88f3719e43cd4b2d80ce19540358b3b14e22ce40348b2f1faa2cb48508b430c36184c88641538caa195c0a980271f9e02ec1fd819d002918f6314863c8d5b0a6c356511f883209b4888d111012a447600e801f2237092c05e83f4a233180c2655117828a136288ac14509ae1894187511380ce01a45a45111815e02c4125802907e9443e229829f017d44362b7858b10b1442e227894ca2131b6416d4b4196820982883c45f0a1d440e03588631e0a21a27c7c61906112d2e154834c9683216c035806916e218b45a54843896a210a3a6c73b0e9a102240dcb4b16e120565a591048b9308047c7426184c2172440a85d1220517262e49107103201ac03284090e961dfc5a045c9a20e206413085f30c5601ac03485c91035441e13085cf22070acc4004b419682206a130c81b0bb2440c400806500d244143d486fd04c14416035806916e1440e2e7881910362d042d087a10f5e17e2880c59303fe2e8287fc295044143f62c981ff173943ee012801b042143e60f1821e872f0d4c1cb4d9381aa025a631c44d054d208e229882298a331446318d92a1ef167c2cb85a7157d43d62ed85d914a543ce06c82c6a1e30c3c133879e94a316ac2d48a5094ab163c2cf859d14a9293e5288595149d25160678944a0d700ec1ed906aa1d70f648434b0d819e2c327a5c03d1e95439e1aa83ff07d143961878328a10315dc84046fb83d61bea47ac0d7212123ae01c83b90a9e0dba470c44b09a213fa2f2c5e511c2080447545e583fa07fc47a45e38bc602f42f242e58bb619cc3f1870f0f220b943028570973b14f45d085db1739438e1db8405006610bc1a990e321161ce4397836ca1c70edc2028033018e127c5a9c36d16a6118a870c49f094a2a3a348c06700a612340c586912115044e1a9842f080a00cc57381910d42044c8028392a1bf036484850dd80be017405890d9803e0e7a792c2cd1e49435e273817a9e1f05a40494f099e1e3c224a7c02f129d2f7e5ef85148a5313440a745258a4a14a2796c20b0ac514a6294866c8de741443798f2c80f3057c061807898a3057c0ac8c50a1a7063c868c495022d433e2068386a193057c061807aa18f00bc0ae8102a18b) (ReplayFast.packedGroup 6 0x46d22a1c5d90f95101e7868670826f04dc20344a78cc61592203c62d05b625b209bc085026e101a242c5450ac1120e79885df0a822eda09bc483026e129c1f18484894f18b416d8972890b18b43a644838c5a259c16dc71f1f164522101c4ef176104de31683a902ae153417a885510a625bc5468a5b07c61dbc38f874f0eea3e2c16682db05b2080c0fc81370c06120c2428b750d0209643968371081504de793876d1e26062c2a180e7026d101e20389b9080e15648958b3e880f02142034137826e1b4c00b44078c5a101c2538a411fee2a1a253c62d094e2a5c8888a62880f18b452d8a8f148629fc54683e3167e1dbc46c874f0776101a891c9a5219326bc4db83e322b13f7e0ba817901a202527c7c01d00520e1a253cb3f094e28f4520911114913d362a485471be53cb631a85cd0aba157c1bd8f7b1be539464d8915b133537f627385cd0116448a4e1c4e70b9a007c04583832309268e159825e9153417c105879f85aa0c22199c8e1066518d631185492381091e185824705aa37ca2ddc10d23890cbe158832e8ab315644d189c313a115664d884a713350216042814508aa169c27385cd0a0202dc1f6844f08a6156458f837b06fa0e0c30b86210c4a1224015830f0df645a42c585ba8b4f02cc2d34559888a122e1f6841e88ab17347ef90a8868701b403980ab016e3d320face7d044a3942042c79f03ea0212123c06f237d07d61c181f5048e47040a0810c848f0b5c08641f587062412042cf2d0f3e0e0c1bd87c909ce17348ce80850686091c19f8f8f03e9091e123879e868745a46f9433b9dea37f42858efc83eb139c8ce848a810b139c8ce8f2d09f21e7c1c1837d06f61f242ac855b11520d0c19d817502f6475409f80851716106c24586190c6a15d42bd845503ea37ca454c79f09ce4674796837d07060dec3e488a9048e0cfc8ea848b0c320c2c0a091d0891737cc012848b2191475637d91cfa33e0c22123c37d09ce421c0bd41f583ea091c05f48a9a39e22a446391d3a1c229f28e8c79f06fa12dc08e89c4a39f29d454784a114853cb633f87c89acf01bc01191c0938b359c71d82e31d191e7e2e68f2d15b6271431a84e70b9a46143cf806d011643246f94f2d8b9a271427385cd210e46123cfc6210c4a122c2b181410f3d2716014801f0a8e3cb24e1c49b1389224e4e18893239e12047c351cf939613b44e1499d88961402444d1cf1112127c4ce51cf8952126c4464efb8bb23bec4ddc4f109de26ea447d1cd111e12944de51cd8956127444651cba38205d40bc801d038602528e2d1970616065c0ba51bf86160c34038919e9d9b01bc038830c915312ac24e84a711513b2e05580b303a63e0a6f9d19f005605048e04def9bde3b342868df29bdf14242838dee9be337c4765850b1d9d467e16a82d700554676037806d02f13d8e3168f62a33711847834a118f9e3e4c82984cb14220f8c515519782ea05e406881d2a30b461421351738206202c0db515586b60fd2888c3e30e994326318865705aa1524313509d87c640aa80bc4f117613fa62d686509f83070c1a64a2989e228a278fc5d907c63c7c5cb85c504660c44301830d02623c4a5fbd0b9142929ae2ae919d0ac922660fe82d88f873c348d745af8b0e160c228839e880f0ef420345a7817206947c6433386660f8452685a712da40ac4b745a786661f0c2d38a710c5a0f843a685d91262287433d87c911320fdc01480bd089a455439d90c91505169e19987c30c5a0f843a68a870bb229ac2a285a7148216bc56d88990052007c1ad820b0ac12b6e2e68fe88b4f11842d38bf70c7529ae541859511b11f2631885cd23611f0e316865707c217643e485cd09ce1f0c087863722e624c615b891da1720c5484e47c98bb229fc03983e107ee296c05e873b0f9e1e747868f930b8a2e5c3018311238a3c4a3e1ca8f0bb218b42e682cd223a2a2c7f48a430b4e18ec3e187c90e021e8434b82d916e209542fc474d8f9e3e4c39d879d09de2d5c80b81310c06172c8128233237d0cce199874c8ee31c143c985c88e9b18b44b991cb15210b76270817902ea44441f68b2484c718b438f873b1f1613d416e826300ea3f0223ec0fd035205d2209c2051f164452199c47d0ee20da431683e106661d344c28931232e29aa199c47d0ee21734209837d151a18b432b8973123a2924230876f0e921e1c3d78ff7152e466c31681b1056e0ccc56d8512a29307f488a447d8ee20d6c44c85cd1fbe2a341ad83fb089a29c41be847c956728c45069151229111f65248ab308fa2a1244cc3f909c2446c83647718ee218b41f08a8d11321d364b98a61123a117c03b874c91332a3444c85cd0c5a2a5c85e87cf152a3c348cf90a6a337043c51247718ee22936270906d223617347ef47718ee229348cd83f7089a29c4559c62d0f9e3c3454b91611565466e3b886310cae1734273866d233619ec54b519b8cfe42f431687cf1e1a2ace542919b152929363b8889914e218b452683f6913318b42e688d90b2a22647f48a94949b11045268b3e8ee318b41f0877115652a8e2ce8eee913316342d385950aba1514529477191322a8a3afc7710ebe3e1a8cdc4ef214d3c763af8770913312043b784f3113129368cd8a4c9ddf18ec78e87c30c0a3bba8e5c2051709293624e84a714992a662778a988d2b)) (q (ReplayFast.packedGroup 6 0x5be042816f0b4e16ec27385e9127d05be0b785bb09ce17a67658bf701fa0b2c7b145e189de13c446442c589de28a20b7c5bb1d960b5c2738d1f0b4e16ec4dd862b09ce3b2c5fb82d7023a186427c815705ea2c7c0b785e911120b146c18ecf1b761db40278be3030e0a9403380af017a09f43698eff03a611ec2f08dfb1de6032c50245e989ce043400f808b06fe46143318bf282df169c2dd862b163e0b5c765816f1afe0b1658f84f9017202b405d82c508f617a46fa8dfd1be624da6fec9bb0bb20adc7414df5932237ce2308efa9aff26ec27c876d1afe0bac7474d7f854a0bac7a44d1f86223e3405780b903a604da5fbc17517ee465a0b7cecb09ce05bc09b8bf78172065c7c645bb89ce16ea2e3c53f0b8d24fe4ca893f1376214a58fc69b226922a61008bf68b4f22a40a2899d0c4a0c3c58f85a715652c7e2708145223613624cec4e1028a2d6c26d85a7133922a64548145163e2d6c1f685a70a012fde88a8fd31f692ede1028e551f692e5610c90fc96ef115c2104b7581ae05ea57ec1a91fcd1b2638086c895bf15042eb8abb843215c20b7c4e7026e465c0e9902f021a05bc058801f06fe0fec21045bb8b764702541cf1d092d29ae22584fa946f11948b74855840a3fe23e1c0d700bd1d7e10082cd15f915662408558825b0454096455989da1d7c82944838c563d9223ecd1f1afe048c6fa413782ea2b7c0bb4085826e0514042847d136e156424184eb10aa17642c685ad0b6639444da87c30f590cce1998a3f093e229a50cc45f1431120e0a284e10ab2169c241855908fa138432b810f0cf605142d38501016e02f4058844b1f1a407426d83390c2e193432785b3097128b62548a4a942703dc08e4977a126143a31acf1d1e09091e5d88c091f0d04de123863506fa270c2e681370b6629ac2ae806f1e9925b622583f6848f091c09b4957856617e2203c6b70e71091e04289b1048e021449c89b7133626bc4c984610bb20adc27784070bf5241615b8f5c8c6b18d404289a48c6b02148644333893612a445d4247810a19ec3e49122810b0214199867b0f92091c0a284e10ab218d48e091cb0eb70074482463589c2051431282d709b6112c1fa801f021a3f7a123c2470c6a18b43e7875b0fa22a1231ac6350c5a1f3c32c8f0d1f261dfc3848f1f12ad25a680b914912ed255e8a4896c8c6b02141998635048d209e2308a3c8c6b18b433d87c90cb21c243e7875b104e18d23dbc7870f6d22a60a284e1146d209e52b874d11651f4653d88c50e9b12042768f868c6b45244b4433386661d3427081450ab218d42d388551566189416b84db08960fd400f835b145a3f7a3a6c333048e209c3a687d10c5a1d243f087af1152176485c89571426117c15985fa9263176449848a98c5a080e3a487e104051d36413824711521d324b0d0090ab925762ec90b891530ccc42a806f11520dec0a085cd16b207dc8dd48a9938617344ae474d8c5a1d243f0874d1506287418a8f308e9b1d3427783e31672283a413c2470c5a1d243f088268fa311f431985450b9a139c4e18adb10aa157c2ae8343027e0dec6f988a903c61f442c1495d9e9a1572413ca8523922892241cab30c4a11564ce84da866711f4199895d0b5a16cc2c682470c5a1d243d785d90bee117c2308a0909062582199c47d0b66173427383430666051422a86350b4e2aec413856306f6467c5594abb89ce022c6fe86af02ed2ace1878b9506150cce273847d0b6617341a189c30b1a16b44ae83330c460b54105856306f6467a4b9c5d722e1120e15b8f070bf2118487a43338c5a1d243d7833312a6176415c85f886671f3c3bf87490f5e120c2ec83331445257623e85ad0c5a25742ac84eb16e9257623e85b312e611cc2d6858d048e18b43a4895c8b77007401285ba92bb1f844ae85e3157613ac18a8ab296eb1d243f08abb96724544338497388fa16b43e4864512e525763f08abb130247244ae4abb8fc21ebc3399151233643d24b9c5e3058228944b98a95056e29362ed8e7485b718b416d4a378c4a12248e0801d0b7528b60248560848f11f4123867b0f9228dc31687490fc217645168b770ab128b631687cf0efe1dbc3ba87490fc228b251bc62d05b626123e2c77b0f59091e123862d151a1d243b787cf0fc21dd43bf87c5146e15623e2c5d917ee3c7c3e242b5856a0aac5024a2d94b63c7c53f4333856217e2123c47d0c5a0ccc51687490fc2091c22a8a3789d62ec2123c9c308fa0ccc3168a2d0b9a1d243f08635104e17642b1837b048e0c443394a2d930a28dc15b88550b1a16b43a48abb0f5e176c2fc485589ce1734535837d07060d0c79648538562428a199c47d02620514199867b0f922a34316876f0eea214a199c145026218b4199876f0eea2a34429ca7f14b63c4c2408a748f8b42e451643338c5a25bc5468a1f06660adc2ec8f3d09ce17343e24407880e1eb23e2c5fb0bf2115c20f837d0b56290a23ec137010a44ac2ac84eb08f918f6058850088fb150c4db4085826e156427580850c5a150c54b4085826e1564275808510a60514270863d0c5a117c166847d0e0518f65308bb10fc61f1431e88b290a704dc3168a8d0ab213ac2a1447d88fa3d8a3b6c3271f19180e22583f48ab305142708a4d09b104de09b89af010a04dc89589b1136e26941f1876f0eea) (ReplayFast.packedGroup 6 0x1f943c787910d2e455a63fc4e3227d30260918c0890ab023c42a420589c6081263ac5d1225d25160d2894498d703148584b1781862c5a3b8c4e10ee12c7e2e78b1e8227013c0894423809e42d2210c4230cd61082605c035076a0d4c2a78370981306044e541e9807e07a25fbc2bd057602fa5fac03d00b52fce14c8c0a97c709ec13c82bb04a12f7e27786748fb3020c3ec4b9b808201725bbc06d00e6109a59fc6170c3203ea04ac0cf01292cc60e38b0e96432d540cb819d02ed2c7e2a482070abd1c5e0578716956b064c1914aa382f605dc54ec0ed00912a0e0cb8172947700ac0a091be84bf08dc12f4a398cde383a518c06f00e20c3a517ce5b18ea381a4e9c07313a528b60d2830a945728ac72e8c8904b23832515ca2b04aa096c63f4a2b98d6095c7044a2995a213623b8c1430ee12866149824c942f19b4827817691ff00cc47f4a1183ca093a4fbc19d064527be0128b2093a70d6c01549d184322a2a4e7c5090cde141c6fc49cb81ca045a4e4c29d04a108f62e0823c9353405400a47d189c21f424cece8d1d6e19bc75d47d18912050c3e8860309b51f4627087d109ae0fd40a18f6683df07f40f7422d83fa08b24c5ca27062627da07bc0f70c4d261605780ad064925a64b48eb08faf011c3eb49819e023b443378efc92ff111423a48d5a29623524bcc8c7145a2a3a4bac3130cea1c5417f49699d6a19bc74544a5894a289a49fc08f1fb10c06316830091ab29d42798a7e8bc3178446a84f311952416025810c91930c5c4eb489389ca45b2444c2eb0c99215627385368fa3138426a47cb8572428a3c4c08302ed1dc624484d68b1316243d7476f862e262a3b6d12d0ce11d7618d89ee8df7121c1fa46f38bb218e2252ca1b094a22722a1ca7b094a2312262c48107c613cc2a18f1d09891a368c480568c0f39bc75785f31d75168e05780ad064d150e27984811f09131e3c7915c892f07fc49c4263822a098c338446f8c6611ba0b7c48102dd11be33c84b5059716c432542058cf212d47f24203862a04d634d9128810b11bc23380be80b301640428a89010a0164346916b2379016609a8059040a273a02cc0590d1a04d42a1893c826b080c34681350596125c37d918c892f18ac42a42038d1a47348de4135826a080c24b8205930a0814551868c892f04d402cc0590d1904d610189cf040624f42a18203026a2742131cc09092d080e34685a304c6080c27786fb0c560814812871f0ede0c447c5877506160b640988607098d168e131918d0d19150e29f85a284c71a348e685430d19080e34682030eba46f2101c68d0c5605144ce830b061e11fc3798263093a1bec53d82050a7e080a131c31104c601644bf8f092061016629f805884c708cc13146f3828a08cc18884e10de51d7624e8a728df712744b54263840a13840a2862b04c61c7c30287891ea91bce31587490e76409c3f0879d09d644d48308b308b47168c8d5468d826a02143468a928ba717642d085d28d1b04d44dc91c712e919de82184628ba718ac3a487cf1eca1ebc3bf85f904aa171a2ddc27f0de5169e3158f248a8718ac59f416f822a2a0c263413582de04d40428a88858b0c542ec903882df04d40b789cf238e2612123c311048d080e166868c82df05bc29f862b026a29fc162820312790b1609a853f058a26f416682050ee20b62162c13502de29fc27982c5040a126a162c13502de29fc0ff82c48407080c4bc42c5937a13cc24d4247890213cc5fa86748407120427982c482df13840a2862f010a169c33d904d133a174c3128f891ace0c2c1878311063a0c6c11980bf07da42a427585d902dd04de3c48b42826b021409a8137040618b412386fb1569091e0428135026e16ec101ca99048e272209ac543026a080c315871f1f1619dc37dc7490eba1f4233bd1991301080e31587490fc21c7c1018f8b12d1150e09a89bb0c561d243ae87e10ce2176444989ca826b04d40428145133a1894185830f063a0c44317867b09c241340a2862b0ba63e245ed83ed215213ac81242dd826205d2162c2cd0a85091e4df89d3112212041234137826a267430b8625091205148e0801d06160c6c18e8311061e138433d8137058a04340d4864f05ba126485484eb0bd32e6c33a45439e8e2ec224dc5d90b4219c48118fb4858b0c2c8e08339004a04da0b7c5c71f7e19da09ac5a7010a05bc09a82c50a862a6424d91c30c5a42744e9449b893626a22a1ca991392126e31691c2858b28e450b909d145d04d60b785a7058a04d4277862b238504d62d3816f058a18ac24d81350a85126e315849b0bb2471c4e5449b8e921f8485c42c58c560b142f4862b040628ac50c84810e92284481287830fc204c4188850f214e19c4185830d093628ec2ea86190c461bec89e8a0c8aab117c5ef42038c56080a0b7c5550b4e05bc098876d010a2a643e58aa70b7626fa3e5d0530eea1f9c3b786710c5a17644e9476d810a2a6455a89c90bb218b43e5455582de04c42d3876d0c56155409a91c28a87150c4c045558c56155427787490f9e1f847c990530ce2176453d45558c56139c3a487e1167218ac39d84f50f260adc27889bb153a08142ec82650aaa4174482807506d20f845bb476d8c560b142f487cf1f26414c50d45e98d362ec451845bb8c5a2a642a1413589de04d2131c20504c5))) (q (q (ReplayFast.packedGroup 6 0x1d442be80cb085a30ac4f38bf915a70f5c5cd457d87ba3dcc60b857d184a467428288fd00be308c05680b115a642822bec9330afa46928cec42d0ea223f46118bf90756118a0f5c27d04fe0a041428c1b183207ac618519b8756308c02083a900b9466621784630d4a2fe28cbc3950ada30ba8c6cc17045630728b9c39f0162016a8b4d169183245c6341916f844a305a8b4c9fb18620a8c2bc821d003a3d3a4fdc5d522d230444fd916f183927ee4fd829522d527ee60c8c1f05c60d044fd8c20a2df035c02f83db22b945a606b916918520f6c02f51699862035c0ca915f183a3d3c00c9169017a45ae8228341183d45a683890cb183227fc60d515f8be630c28aec5f31851456e2fa8c1ca2b3468c02d406187860182855c18102fe42ac60851578d1e45462f88c2ea29708a41128c2f182e17cc3478c28a27f1344538513d8bea30a2855cbc1182527fe4ff8c2f1a73089c0888c1693ff330c1e68c2515d6308c06c8069051e01442b7843d06a60bec60a89ff1842017c1d483db072a42ac6144cbf87824202041c08302f531266248cbe93bf0c5418b89de93c30c544f049dd862e2772619cc3304b2095461c4c339866095c69c51359102239407f8938a2632fe46874d1da26234742018c28a26310141ff8c26978f0d4c5e34b15892222321c5c04d0715260e31782f315c112763178983162a12744dc4983962a18c4317849d130544be22883a6a25b2f54211912b80260e4a894c0f902992fd606d8bf4a247153c522472381fe1c8a794c0d900c13b961dc8ee49987036402f4c51803a00a41c4451588be145259ccc5119851ca63948b3899ab096412b8cd4998317447944b778c32188c2c043438b9a0d0c1be8b7698af057462b4c4d989a33025c2c1f71709446e18b9024a19340141ca50ab8e7e3fe2059c0b701661402851c2c704e52d662e68b58a03717342ae4f5784f2432c13d4f05885210941b483e120351ece3d98eef848a473a3d9c02b029646fa314c59f1e09165631485950f652dae134898896cf04441a74b4d89a23d5a4ead0710b05273624b89b293070804549494393aa07fc4a1493d939a07fc49e4605840207f44c142d98c0a0b6256bc6310c5e16f24bcc7370ec52236317888d025225e41788b4c92f322348518979095604a407e8ad7162a432406b805f21de18bc0e38eef05e62f4457083db079a2d8e5e490e317892c563188a89040226c256bc0d700be2b5c5b149798252049407e86310c5e42ac88d897913722a4c1008b1516d6070c5b38b6380ae1a0c0208b6296d719a4877817a96cf18bc4dc86311526080456bd0ef0d062b5c5b983db079a2dac8718b66962b18bc1798b151eaa2d3288dc0fd0c6218bc46982f3169a26e45498683236d3bbe31788d305e62f445e18b4d038a1a92469d0ef1661223631788d3111a446c10090a31ddd446e31888cca223071c29950fd9f921542864c8bb122603fc4d650b98d3e3cea85ac7370e5942c60c689ca8fab01043ea42ef8c5e0bbc5e150ab8c5e42a64dc88c701fe247a851c6310c5e16a42d08aa89a3f00dc68f422d847208b284ec77b0dfd08ce1548232a12707fc7da50618b9e157a82ec0d703992fce2298bf2945b067c51650538a1606e2827c66b02ed40e6072818122e540be26e84e5029d40763358276812b00ec04a4d8f93520d6c00a4c49a03a363c62450278b9a1592810c58f0bb618e280ec15f189140260af81591889278618b89e0a00312446044ff98306032c359429f853e09422e2d1310f3a17145cb85ff0d353fde22183a49fdf3fbc70d8e73044a38fa7f7cfef0456089c7174fef9c1608a470147298e520cc2660ccc1184932f665e8c18999b23b4665c01f00b5330e6158cc302b63332660cccb02b6330265eccbd02b6331a624cc5d02b231227f3c0270235363e0ae8d8e957f16a455f4fe583fa07fc4ea4abf8b42166455f4fdf81d2045a7e9c1f104913efe225907683d707ac2bc821c9a5734ac24a8d1a9f1312fc0a74f87851a1d027c2c0ad017611da7b3c19f02993d960d1811e9ec701a40338c469ebb048c60f4ad59f2a14e2353c7350d4d24be06d8ad4841700fc108820b0b9e157243cc92f10f206cc4844f5581ae06540e94f5381b60f6c23d908708e611042134df18cf214e2471c0cb11c537be6f78df09e9b15142d6855e9e9307ac14d821a9e8f3ea401f80af00ad3ce611080b9023d3cc606c90209e5b00f40864f2781ae074a792c44906be0e9a44fc4f110eb227c0d981b110e9227e44f81af12053c7e14c90a51e71279e1d889e69e3b0d6c3014f1385460882784c44b07e51dde27b81391fc61dda783c5d9098e3ed2782c45d06d617dc80085509dff1e5c3f24b43a252408c5a148d98c522362119c53f0f261e7411985529dfb457c2e24efb809a274a5c9c41117253bce2b7856b1d493b461858611061a01c48d885d11f193b2e12180589d07064c03780df1fdd05c60b8866c9cbb0d5401c801683db07b410f48eb87fe23aa72dc3a70052087a72ac18f091e272a728c43b2115382621784912115381e36086b7020937f60d290aa9beb035c29c4df3886a0d5c1c94dbb81ce05fc09c4d7f81e63f526b3c093003e0fd268fc353075a0db22e3cf5320610bf6748856f1d110b3e16782fc8467171c0fb823304e9322629e87e10fc6) (ReplayFast.packedGroup 6 0x309424a804f014e038c00d91cb13f630548a58c31051e1ff65ea86b3024e1cfc61587fd00b90a3e012806918360a7c07d8c13050e304418291c0827b1134128814b07f503ee07d8c2100420a3c60e8d3902fa472c872813d186204c4013801b213e41ca5eccf73185d03ee07d8c19050e2f62147c13d186200840be8299051e4694872c13d18620a1c608818700ce2e84612804f014e10ac2268453088e1acc6138c2d18521cfc1ab849523360e4a839c329233e439269cc13d186203ec5bbcc19050e304415291c0827b03ec60c8fcd027a0a1c8e18c10827b03ec60c8fcd050e304407d8c19183e0b8c8038c2081f703ec012821e81f700947ed8c2101f630bc2bc8ba1184a30c421e82871822061c033804f014e038c013802502fa436c60e91cb04363d2482d80bd18363f8c17c813d097e0fec61390730a0630b207dc287174204c42c680fb054604ca07dcb3f16ee160431080fa97430a1c6088025174230841718c19238a086c1e3915f18512e868e28d39004205f41ce83cd236a30bc05f82a5052e2e828e2c027003645ca8cbc0b1073d43361438c11004205f48664d39804e34e41d350cd93d60384610907123a134e61438c11014e038c013842b089e11242218c2d184e30a40c7806b215643345ea83a31a723042866c2871822113c6168027091e0e8c1e58c2a9a7327ec1e591df18290a3e010817d018242ac05f844718510a1e0be811e814f09f4012821b04fa00840be8c19050230748d28c19051a308413e817d06520a3c618844d184e1144612835708a630b469c8c29050e306c1408c1d051a308405380e305ea0c1460984c120e61b4436a9005024242846118aeb2336465a69cc28f186205f422390cc8bbb176c28581a909d6309421784570bde30bc1ee8c2b0a6212342ee88611a7143266118c2506a610bc0298073075242ac0be844b238a30c44fd8c1501b2469483890cb052e306460d8c210ade060c86491a2a38b05f422591ab8532469286cc5771e494196228817d05323e948d247b98ace15b461783dd0f71401e06c906495db0a645764fcda296307269cd0ab00a627ec5758c15184606141d59006847b0a2c11e4bd985c63042211c4230725165606d805e82fb05f41d48595184a02ec05690d882fb34e46148fcd183205f42188c2d03460694868469187961aaa0becd39185205f48eb8c150d2230840d0819d034a30445ec8c2d0a1646ac8e28c2b091e045c363876b095947162ca91c7184946ae2ca8c251f9a3064056812718560f2c8d546919a7230a485591d923ae30542ca8c251f9a3064028817d017602b41468a050dce475460881a3185a142c8f081bb238a1a428f0c0ad01720cac19682c718391a460d186911859477e0938c2aa3b33f3460c80671826066c0ce90d0a3af3f3460c8195032e43468e08c10a157032c8e445958b2a475a78bc3ab13c5165669c8c29085e1654608819b1826019c0be8fcd183201440ca8c1501960684610828d201640140d18c2d017602e41d487fd185612341cc8f170ace42aa2cacfcd1832165424a8c2d034a47023fec3a907ba0f5461787fd1845165669c8c2921a23054065842f1f9a3064028817d015a4754610819d1826019c2ca91d9201640141cc91dd8752017a8eccfcd183202ec14782871862427c60d45958b2a30ac7e68c19015a15b48488c2ea1a33f348688c188b2b3f3460c8595182a43460cb91c08b2b124469c8c29076210bc7e68c1900a205f4065850d024e43443638feb0e7e1dac1c983991e2e12c4007900b0502165269ccfcd1832476461791dd1a7143460938fcd183243448e051dda3b230bc7e691db8452306217bc3db017602b405c82c3156e11ec17b8f84a3b30f6c8ebc0ad00bd47567e691d185c630628e6c1f104a1472e06491c993f63052868c17d034206740d28c1117b2434461651c7817602b48e2c3cb21b3436402d51718d8e1cfc1cc4fcd81723f3410d4691815a02e402b801d0d22086c60c4691985627ec60a81271822066c60980ad00ae00fc60b828d0d22089c61746918d4a308c02f83cd07b6309461480cb0d210f161e286aaa2a3099c1614ba1a2a230c24fdcba113f630bc3418c1704563fb460e4f33878e332c799516b8bde30a28a8c5f118392e8660c89fb185e2e8461891511a7334e460e5169844e305a8a8c9fb22a12e8660c8ba122e230725d0c29922d527ee4fd8c3122d22e82475c35511d52e8660f8ba118390a6e8af8c290536306c0348295183a0a8c618804f04fa1d0437080bd017219bc61685010a0a148428d8c1518560cb409381baa2bf0a5460e82a322bd470e14a8297183247061718c20a2b7456c61440f781ea03da8dbc5ef185d46d606d8c2901b230741e69198a357016c01f8c17044a330c60e51a581b202fa8d1c0690512402a866c281050e30748668c1aa33b0d7c79751998bea30ba2bed19b0196014c216806b233230740f5857d2016060c0c2817f184230b4609806f0be630c45e989e8a33346646168aeb17f2308c06c80cb085a437c02b8c2b0036279c3aa90051c123da4608519995d62fe4065842d0a16118c3aa90051be6123486f8c2a8afb10b41ab9005072a159c065805300d607ac2be8c2d030a142c3a08751233217cc05780b1215717ac618457da15607ac029806b085a032c82d87430e82)) (q (ReplayFast.packedGroup 6 0x15c6223847a898f15042ef857084cb01dc78c826489471764263904086670ccc52188bf094629d2609cc13186630da0e9c0dd03a504ae08a812a98533d2411082a10611309e2cc8ade85f338b417c8e30957703fc892479384020b6239dc7b10d4f1e4455d455380660db4353807a85b318b439d86590f261c2416c8552984b17648164c23862640c2610ce031c1e0b8c69d4823904605dc0d282a508a6307e2818145065130760c081b6904713842728822983704a45ee4c1981fe240260bc5791e2517761be90268b2316447cd44398872177260acc3d1ae9304e03a8c331a6e096c6a84c1180ea095c517436186c20e7a601c02500523e3c5ac838897f3246c46180ff13692fb606880968afb2ec4811904084cf099c2be40a1895a1d8c3b387370dca0e4c05280a1036d25e621d8509091a0e4c4bc84ac97cb11041f9480b8252238c4058bdc97b310dc5f646c981763c82021c177008605d20a7c0ed029d04ae07f812b0d923f2a28ed0f70a390a3e3058613051d2ef601f805c9767117c2fb4ba1922a03fc4d744aba1c2474c2558a7496ef110420883f6956301cc2258c0295372a6c2788ab096db064c82e4aed918e443445f4573872215ca566c67d16d92a0e2e8847689930f8c5d984c894db173c2b14a5586d20f8442a432f862a0cba527c1a50a0127fe2e88058927f174449f442b819210aa4fdcd3102b630ea44ac315062e225236ac431018e100426081390daa1b4c09086a307d2002403d47fd8cca05ea3efc19d15051ee62088b8d003e463a378c0cb14d917761aa8be48a3b295452744fb882a3cd2041c3051a321bc419184e1010510fe057821a884714745a6439587521aaa18fc51b1e810a3e2e8904a82fb0a6405f413d9e9210fc13c40a7863e159c3dc80a7051e3072053c7b9014e30c409e8c2f1f4a05f41ca8c29088e108a1cac13d23310c7e09e8c2f0bba13ec612813d185e0c7c60c856d051e08a460e428f89f630940538c31027a30bc7d289fb182a05f407d8299051e30a405f8c27215610bc1d9845306ae30b41ca850b200a1d54231845917f11ee609e8c2f0bbb036406d915a89f704f461780a71862419460e84fb01b644f22bec03f20bd13ee0538c3120ca3074228813d185e3e940be8423817e0a8c8ed40a7827a30bc05385670ad230948b5836381b63cca053c13d185e029c60c916906c630a40538c1901b6455c60e8423183627fc60f8c1105c6308414b900688470a4c8a840a7814e0c7e09e8c2f21fe43e48c640a7863e309421e813d185e0d8c6148f9518460ebc1a98395200a014c2ea89fb182a029c0be85850846046c608843f1e923eac0c08c1d183630848e591a28847175409e831f0b0a3d24211442b850a402a211c13d185e0d8c6148f95182e0c7c612843d18460ebc1a983950e72407c06d8fa502fa306c8c681db20e20a542208c270586094c11e431f863e110c6148363827a46da18fc13d185e3e94053831f183a08a41158c19182e00fc0f1802b06b20d8c105431f9f4a05f406c90cb234a41c460d8297183227fc868413d885630c409e8c25050f0f340f5d081003e017209ec42b18620c7c60e81eb053630a485589fb182a0a1c6088181009e10bc10b8c2b07ba108c7ae8b9b1ee6308c60b84fb2016401409e818d0f72306227dc0691836089460c85790445108e2158c31053630a44fd8c150afa309c22682871822029c0be8423092a30b42ee806718263f542688b0f09f517764fd8c15050e304414d8c2921560c7c60e81eb042e30ac1ee842f0302013c8059005027a3dcc8b78c18884727ec60a828718220a6c61490ab063e30740f5821718560f742178181084617748964423863e30740f5828718220a6c614842f13f630540c090ab042e30ac1ee800f084617761d58b9b1845085e2178181024e0ec42488217001e44b2215c31f183a0a6c8ae4217824e0ec410b431f9f4a10ac18f8c3088570a6c61489fb182a05f4832828f184a15f4613431f99862bac14d8c2913f630541e68c250bba15f461690c9184d0a6e1ed8594851f11348d5421783021244211418d885e0eac3ef413d885e017c47e805d015e308c00e83ab06a608742b3839482670d6465f40fb81c22bb2053c0271742309407d8c13014e10ac21d8435053630b2053d1c9042e0c7c618813d051e30b4566818d026630645d08c25050e304402780a701c6006c0c087fc863f006c18f8f7518390c7e099914b1831085e0998c19050e304410b8c3105c6308414b8fcc842f04cc5bb418d851e30b40c690ab23962b346148c1d017a43320c6c287182206340c091c8831b04cc60c8d391842063414b82a5183a452c618418d831a0a1c60881331832307c69c8c21174230942488c2b01f6304c02780a702fa416c80f821717b2307419b8bbd063e306c17a905104a60b025ecc22504522f6460b4d39850e304409991d0831b0a3c61680fb1826009c0358c270896063214dcc27031b13441fd413382660a5460e91cb050e30441508c21031a0a6a5a6c44b16992b36010817d018242ac05f844518510a3e012828f18323f6c610828f1832436c60e91cb050e30440c780250536086a147c28718220b8c610828f183a34e40be8acd183d34e61438c11052e470209ec0fb1826009c012806900d6306c09e8c26851f0a1c608818f1742) (ReplayFast.packedGroup 6 0x2272620c21f1467007402e493597d6274c49f48db840207fc49a48778bb63aea0a3c87711b6445c51940218042051a5adcc4116b5279e01189e6925b032c49649078196241a5accecd16b130ce33e8c329f9f06747e74b8189c22e02501c0df14051f4601387d09d9b151c80d4c4f80ce313a72ecc892021069e32e827b034e09e2644c01b02a6197c32b8655007600f455a4083833a020a444c67911111dde0c587768227031c08941df8b5a077a608c5a11911300e1548c1093cf007460146f1830a1bc2496c42f13cd241e0c2905291b301ac72e459b8b3623623d9cecd0f6521de4838877036624b28b5ce9b1d4a0eac7595147a326245a2a1caed1d71129631b854312ba129283ac4990a722bb277bc2291cdd2d9e3418b66938f271c77b505f838e139459880ed02ed3bce3318274859309bc1644de1823e1b0c0ca834a98bb37ac6f38c5d1bc2378c7798d349b17189430c907520bd32f654c8aae828f009c00d91cf237e090c0a380be98af32f48048c571b152a6e54d84ef228d456e8ad8274a2d3042c053510b838e0162859c1cb0a61406e1bd901aa12b151484a83590b5d1a6e34d91a0997f42cc3358663090a14e465f853492c3173c4b04479815e02f423c4cbfa21632fa2b8cbd30ae1457e792868ca2bb21e40d681b111b937e60ce8df8a2b7465413b5159977a2e6c2b241d1816202ec0e8511d87c64472557d1ad155d18f6056863ca2af0fe41bf808d23094546280819f09b5452e13a8d9104ed05f6229817ca073048c81c4e95811e139c0bb42338bb208ca566c1c71f662b346184c8f83e2093a365c6cb099504ae0d7849f0255072e05880bb039532368a58c8f08020ffc6464c8f9d2a1014647514b99223aa42018e96956b2ad40bc458b8c4218942c551418122108204bc0d3012d44f63d087989f9314fc7e48fb49a5734ac65d459d8b3a236289cc5d1021d41b62d088a884bf097c7da4c3b8ba2023c13c42338d2e08cc2fc425f84be1e52083c2d7020d1cee39d8bb28f6f1edc5d94b5ba0da2d6c1228c3a956b2ad40bd4fcf860a3f3a779c4951de5448606e912081ef03dc08d512d9d4238ec2b78ebaa24f08642cc82e49d9303a4764511b885e0e4a769c4bf07e53b2625f81389d8712546a54e479da6391c2b68ec89ae73b0c6b95111811e174413d510da21a384a887c6330c9d44362b78e1c8b4f14f42d34d87892a361a6b8cec31ae11e260e187889fa7189c1838fd2842b085417450f786fa406a253c5b3094e16cc32586150ac11f363e682e8a1cb15240f1855e927b181449e4927924e13cc49049c78bde17d474049bd80de449a4ddc9bb137a271a870ca5117a1436e86d8c91019a321286dc0c5018e39b2868cc9302be37b237ed173003a434212fc6fd04bd29462d08a509bff37fc2868ef8a1a3086c05e839ea19b05cc02c832298cf0f0c7d1425584aa319a864c3590786465a772c3af1dc93b7e76f8ee907563bd2821c40500660eac1a9818d216a0dba627c06500d6313a767d171022d17162ec85c4873310f41cc407d885a1004231904300f92bb62558aec9cf312442478e789d873b3c24a848f1d853b3e76284911d9d43062488ef2987b359461e8d529afb00dc1b84d63891a3582698c6550c4e30ee2448c3a987b17cc6b64c3b890e00aa60acebb0be639ba4fdcc3d182a30fc2028d7c8dab34d46988d63187635a44fd817f0da93b8e2178433085a3b8a85fc5f11cd942ee01f8210a15f14e40cc852e9b2301141084d2f9a5e05fc0c38d329a5f364469750ab889a0fd2779cf1716322b9a760c071221d0c0e0ce8303225126f627989bc99eb33d46fb8507067510fe21f805a99eb142419d4cd597f23352679cec11de638fa66ac0a719aa33cc67885f319e941de66a80a69def3bdc2f88e7aa0e70c847455071858239b263cc06900ca31e211cc239046135be246848f1add41960cf844b0e1a009c80a505f8c32188c2c15051811e17448c2504d889a41da2c5c3610b151e4e2d08792a0830a6c21444a9895204ba81ec2b923653d4e7ca8f52a063385c73782251c7537e6152832492c32c7c4b04b1b862e2c6a5d0cba1117937766ee8dd70be237e26eec5f50bde3772146c62d13250a2614682891c59046607a8118a05b0c5c8184675862e19d27c6cecd1f19085e06582169407066450147d1804a1f42813c435215d408e0708570986319f4618428f89c60a3a78bc42f1e2d401e06c9158857f038415f4fdf80da43025c9c44117253f36226909e9cab049472a4e51891a39426ddc1591b7531fe33c8c7e9ec701947b148e9833623a2089c3ab02253eae31991408fa3006c3e84081810244e27cdd0bb13953e46355903d08493dce106821103ca40727aec0d116393c3e0688f0e9e83061c7ef4f33833a2f6a415c12710552f1e1d78bc69e430f6c1eb8bea9e330a841104eed9aea016268cc4f11a3135d62e891b09aa313c488d4d39822a0b4a0efc63322c242540ef90b2866b17cc19a4d378b623ffa2e3cf41088a02b4280415183320542169c31705a6171a68cc1b10e5132fe2a29095217e16020d5c1ab032132262ed8c89214d0b9e16982e6974745d41fd4acd8cfa13945d18acc986713947c842dd81fa0b72618c4e5222130be2e8904c985b18c47764ac18bb2176c5604c2b89be17341f7837b084d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ebc0768e94a1c324fc42a837d08f528de51b893e82cf03fc7e881af02cd3e1675f91931ad93c6e0708f851c0e11da6b8c6310ac619743134d6fa0aa16748544cf19ade35c23dfc5bd21c10ad627887bf234108d62688f0883f31a8c21b806b01862c5c50281b503f208d415a8f1a93a718ac4e94cd399e2334a411c9451045457625f84f8a28f13043bb4fe581f6114c29a4987841a2dcc4a1c943130d133e26784f8930f3f944c349438402250a85bc657210e016c05880db1f5a15ea7f4c1a517b53ea63198fe8810b090c12289c3010a24d27c2c1c709ca19e46198c3101c211147c290b71c4e1d740a280d502ed268e31991b08f9b0b3410c87cd22910e7e2a285ad0c6616bc7d480bd05460e7c8b0422d8b320acc10c822d22911c8e0d687228df308645ce44138402268c20986f88e430ae43904d85891a12546c2495985720acc4ac512b81ae1a9284ec209040e00aa78ad147123d392e725848f1a8d39f6029806b086a402a73cc5a1028d265673c817a91b7236c4ca81fd12b139e60bb80ed1e59389e33d834c90f321e48ae81af1469375e33182c1208e432c13c4dd58b5a41826e9c97103fa26ca126c059049935ce03680730849284602c8a109abb08945758e689ab319f46abc6311e293556613909d1f9510ee35f8737092a10ec89590d2841f047408f801b041d316e62d8e7c90fb0acc15c887c98b739e46ae848d1aad30e662d8d571ab230e48718d5483eb07d47134c5b824e316a6b7cd6f1ae5316e6eb8c5b1ba6438c6ea487590ea232a4aac2b912a9471602f805d015e423a852c0bd214942ce49983a51fee42ca8e1c05f0536035c6f841d383a602e482251c19e9243fc13948ab803622aa8dec29706114606877918100bd37d602f80db1be93c562e68f1499970e941d180b119953c9e33287fd02f2064c79351b78bea3ad28dace35087638f28d9c5db17f146c62d6864c9bef2adc8064ddd9bba37dc70085f31bb546b624c8acd15d9448613c912104f546ae2e7901aa2ff2c7c015820916b115262e78549040e158a8a1d087084144ee32a84df227118e627586389aef165c6bb503389d640ca89bc5990bb63cf679e89569f2318b44cd4b998a1e2e648534efd89d61dc44dd4a1789ce173450b45bf89ce16fa4e9c62d13651b664e9842482cf1b640b34a55840207fc49b44978402125a251c4a314aa3bf25d9cbb3141d2cd6278918b166a40924a0c20112813b7676e847299e3029c83b825b19e121ee0ff820110f53df61b283f89d8f198c1a74e4595a21082213c6ab1f22109a644c5d9136d2da606d84288f3f09143cf4b658d621082241c483136d022e273808b22752d2604784e7175e2d240bb4b5d89ce022c89b446d88da3e725a5d17f06452d260768904965745d4482918495e3036c7ce448b817e28dc2454a078c262d2216ec02922850b3e50382dd059d2b66763856f1c8917e65a585f8922318ac3a448fb844a3df211bc0571cba43bc01f801d034e00f432f804115e244d432b824f16ba2d9432a801f0cba46141fc8b6915b2100c6448b2b02ba244411b88fa99ab042c66a5157803e455a7e9d0291fa54576195915c99eb13ac67a4ba182ae2e828d1c17b01da27da132c2b304c9381e0578e06945b28b42804e079c0e0d328cdc5bd17a135de2ed8d768b1702c45e9858aa33317cc739407d818e01f273fce7f0a71157e2b183d70abd465e318855f0c3619b21bcc38106f228ea8c3d0ef04f5460606c827a9f4f115c7d34f9b831e3e6a8bbcab709a624fa851d0ef0536108205ac07100da02ac05a90a28f6f1edc8244d93a1de044413b4bed97da364c29c4ad580823d3c56a495f8572257a164c5a11525011602282c8a29f2a3422f8a60a27b0f8c76f495f8566257a898c9130902245276fd013227a309a304c6090e991ede3e38edf00ad14563db8514a0a3139c8284137826e1c7a84dc01d0121229645a88a499a741dc66945438976150a4fcd17713f2135a3bdc77b0f9d277618a89dc9dcb0c24193819d86120674187421d817a087276fc4710a7107460e891629dbb461c2134edb817a460276cc5d9229d390e2b585691c853b5e32a909a9a63007c01480731a620fda4ecc317062a276276aced71daa44c476e83b11db13b5e76f8ee51db60ecc76b5131876e0eb47734a6394c62a4a464c3151191298e1b58a629b1f140c29848a3a2ba228a22ac45509ad2abe5f28f3707bd2a665578a9b0b1e2a62557ca9b0b1e2aba2bdc65f0caa197400a8d8f0af53a2e6b28e8b05c638e2703c0ad0651038629c853301c2111423b4d1d81ca381c4e54d0d9a3a44c468648ab804e0e22452c8a508be22aa45ac46108ba22d2887c67b221d46568ca856b0ada3a9a8cace350ad239027edceb31d3610146494e499c9639241d58e4e932f265c7ed834c8af710a41fb43618af60d820e6c0af0172073273fc4450a652b8e0708ae2938f271c7808e7f0be63bd28c9c4951d4d46362d68ffea2fb19542708c2ca2e7050c01550fda22240345f5893f03ca01c4026835b1df628ec3b8917a9e23090c78847c1a10e2bac13d463b8a7e43f2252c5a9237a18ec3e08f0d094945c61009114a2df237422f88b8a22f156c5f5495585662552829d111224230ea80dc27922fa09ea808ca5d08be2a225bac05f210e41245ba4c199832) (ReplayFast.packedGroup 6 0x60471881191a8502ae0678c6d000a186431280ab16fa2dfc018802f1c06339c07781e8829f035c6e480050c4618640568b7d16fe049c07b8d428013057c0044109800a02bc055825304b6095c7018e2d03ce01348cf824881d3001431186190c4a02bc5be825304ae3f4c71640d3885a38da004c36519cd001606d8e39000a38d406c8e2f0be617d472082871c7d00160678c6d00ca035c6e480d91c5e001471d80d301b638e406081091c6600241fe84011c6e0d6c7df8235097e36640ad817f029e04e407180e91ed2350a0a7c42f00a6143436980a9140a1b8415781b88013036c71c842f01ae37240678c6d000a38ec06983fb015a24b43aa8753200a1d0c34f8f3b19ce053c0048393092220346a1414f819e31b406b8dc91e76339c06080ad00f60d840ab815b097e04ce0a78d988213035c6e480cf18da036c71c80c1080a00cc49687550ea64014398869f1c12347c03d8d4319ce055c7a5400581a604cc71a80cf18da23f471980db1c72101400240eb807a0422002c0d71b92036c71c842f07f60304056863d07ca141425f84630ea63f8c3a1869f06c2409c79d80051c6e339c268836501d63664697813886c303040568f3b00f6409c291429f8bea38ba099c70d01a6036c71c8b7f16fa02c414f83c906c224ca069c13301a50a7e2fa8e3e826738f406d8e390a16156a069ce3d01a638d40678c6d0ab6019402980db1c7210c41fd80c1016204cc378875108c60ff420084050c3a38da099c46701b638e421883fb01b238bc141827f1c6238b42ba87550ea640143a1869f026638dc1ab84011be62f641f484951b3212fc6a1830511d104ce06d8e39018202bc3b08c6b1c0607945a3829f04a60c14099807e8ec30ff420287608aeb0fec06d8e39018202c45be84630bea0ff42008e3f0aea38da3b0ce3306b642aa390c5f31c8119fe8558e408aeb418c8558c630aea34c230ed1551c65034e71e861d01a638dc33f870c8267056c6cc40d381b638e421880d30ea61d0c34f81330e1b0364717413381b638e4141827f1c6238b40678c6d026643247194133a14223fc25f84c102ae3f3c6cc40d387f6036c71c80c108c610041ff8c6d1c66034c71782850265187630e86b3819e31b233fc0db1c7217cc2fa8e4121b238fa30ec0db1c7238f421883fb018202c4032820f1a86013c0c787410d661d4438e846307fa10142008e331c6e3cdc25f84f7091e16fe4a68e3a8ab7035c6e4452d97823662099c5f51c8204cc71f43fb81b638e405883a907f638ec1db83b11c6640dc71a4529809e350a291cce706ca38da1fdc0db1c7202c41fd85291c7e0ee4291452987f60ea40f5846788ce3902291c94d1c65128e0af89fd1811119e06d8e3901b211562f98e2e87f70ea406d8e391c6a0eac5cd8e3286fb036c71c80b107fa10048aa8e3686cb055c0ad8d9901da14a21a2cd9906872f046a1433fa1ca3c2a13bc8bf036221ca135cb03160219b212fc53f011e3c1422b84a2847718c42df4209856607fc2d0825e840f19ec2d9876083ab080439041c58b06161c228909e837f18cc25e410d8c66192a078c8a7121a03fc4cd40df8b9e456205bc8791145026630d8c750b9e02642ae837d210e016c79480af047609da04cc65f0b9e026406f855b04d602da06fc61f0c36184c30e85cf1ae20df43e040998c3631d404285cf01be09e404c8aeb0925037e877855b0cbe173c05bc68f08510216318808f016e037c5d78e9501da02146ba8cc122fa285c4fb8213017202ec2bd82511bed021606f8baf1d2a03b4042804918750216042865b01be2ebc74a80ed00de023c31880f1213a0dec615885506ca0c1c8b38bd681e3037c5d78e9501da01bc05b9111021a270c5a88a6d06f600ac12280f0821b444414980df1d2a021432d80b70c6205148bb91cc810b037c5d78e9501da01bc30a808522222d645758a6c81e3411c191408581e2037c5d78e9501da01bc047909d06f630ac42a808522ce0c8a042c0df175e3a54076806f213a3b3431f808f185603c405b813f010a19fa078c61518ea186406f8baf1d2a03b403780b7011e30ec8068207213a411c49a8c2b156e46f419140df811e139c2e7863101be03c40148027003e30ac49a852d0cae0432078c0df011e173c31880f108ce14b481d89a881e3023c2e78fd901be139c6b980f1089602f40df80b7214a0c9c87e40f1838a06fc2e7863103aa3b5c2918771213a3d5a06fc0b720fe037c273808f0c6203c433f8eed198245f480a89c3004e04360868ab481e302dc83f80df067e3b3407840df927e037c87040f189ce0d0c10480b720fe03c41fd433f816e16cc8b1911720a5082605b909d20a503c605b907f02aa1dc205bc08f09ce02dc19f83450412081c2ad885517d6110438681c3037a2fdc05f900d048624140bc80f1004e0432078c4e7011e02dc1a28209040e0cfc2ad885517d6110438681bd17ee40340e180bf048624140bc81c7005641440788454920b2d2c61591728e1b0d145d78a9d1d29152632b91670e190d16273808f22220d145d78e9501da023c27385cf16922cac2a4814523550d162e78631068a1874309861b0c3e069c1098d71004a24140bc433f816e023c27385cf163e3b348bf916100362f8c2b2919714760cfc5a440b780e602ac05b8fb321c14586766917f0d06)) (q (ReplayFast.packedGroup 6 0x5746cc83031a860aac89f8e3c8557031c218848f05550296052800682b71abc71e40a59c6a38ec0028ce700620ea41a1845704ae0f6c7198e3f014a350c0ad8e3d1ca21ce435b90c30a59056e50186cd02b5029671a8353000a339c02981a9005e0194018800116f6039424883591c7a06641b0908b072e02948ca89cb1a3a234476086c10d8e0b44716872f0ed6076c6be8591095d0d8639e87690e0612b21acce551ed639421a1ce351c76001467380311c72004c0ab815d1b320c0c6a18359169a38f4283834286b3001467380310a0a0d0c71e834589a23f540138f5e86871244072842f031e10ec76787630b3612c2181c1931afe3d647a880f3205e2de2120c00519ce38ec01880c3030a057c2848013036e095c3728e33200a3944120407f8e6e38dc224844d1c6a390424685db0731004e0028ce700fe004a17ac0e70a59004e71c82f500260d6c18183fd00820e1c1eb8e3f0bde19fa181ce39018e0014673802f006224aa17cc3b1072a38d217ace39018e0014673802f006238dc200892a802738e403a80311c66004c1d483ab1c6a1aac21080611169004e71c8e33006200140098ce685c3018425c407f81ca039c1a2401391fe1a8435c80c717ba004c03f42af881a0a92155c065000a339c018800101ca063c5ea89cb04fa1b044de869f1e7637220fcd0d722c9005e0c0800519ce0394027815f018600bc035803100022dec60484a30d823fac36285050d3e1adc3728f3b02020ff42018e3300820f441c3897f06a238f40fc8016854b110400083d908ed0a7e0028ce702b2039c0188bdd04ae38ca143c0011fe211040028ce70da214ac1438e2f21960a5c17c4287800a339c073817f0da204e425f80011fe20a1c720829f14e238d214fc17f00ce014c21e842a850f00c414c82a51c5e08d4718425786b601041e890ce849300146a18ce701ce00c47ca8e3317ba1ad435f90010483467471a4235819243a20f3ce51080e2f720b5c49506850186000806102d606e600083cb00bd06468438c6c82d738cc71c8e3b076e00c445383cd1c7e194c0adc5a9118d053e14f8e3e829b000403040d387fa105406984628267060460e849101ee1b8208cc3c31251045e7ca8e3282133e5471c4107911e26e207cc27d017d03de39b86bf0726004c08b40eb88420b844c440338a1a141c6e48f771c7900c60198e39125e00cc71c80311b9203ac2908e3d1c763e54719800707b60f1c71f8e351ca21ce439787c70d06339c6058e0281d700c46e480eb0f8e339a075ce3b006638e47ca8e330062372400081251a8606547a880eb09ce13840b58d9901ee38dc23c8ff081ef43bc636840314b2130427c8e3c81d703f40188dc91c7604946a18f5101a343bc5e08178806743bc01940ab8bde3902019c0331c66000422c40338002477463680ab003200fc01e8e0319ce03ac71f854f1fde101401980311b92034407b873106e903de20280c700623724350875511fe118c0ab815d0a0a2db46cc40efa0ce350a075c00100be0f741e68e3b21c638d2068c433086239045f98e3c806300040188d4302463fcc67340ab8002015a03fc4050aa500c65e08001000a339c09480311c7501ee0008031955a23f47198d9919ce05647b48e3d000e0ea41ec83cb1c7246d4065850b01d200268778c6c800f000402f40059fe6000635980071c7a035c6e480db1c72142c21883fb0182019405584630ea61d443ab869f0dce0014483807b000200c43788e03022238bc155807e800b002467380d71b920014056815702b604ca055c0db1c7210141be8e328013036c71c80071c7a035c6e4850b08620fec060802f02be03a4719837d0cee01ea002c4bf001202ac6cc800518da056c2ad4005800a12fc0558d990012055c0688dc902b2339c077824081571acc002800902ae03e4056814d01ae37240af8ce7007a041a004c55b019e31b406d8e39000e38f4218800507f603042858185015638c408c8d4301d238cc07584f70ef21c747f586e9181206dc6738127001238ea075c0071c7a02c424a848f0b7e38d2074c4050cee23fa055c0071c7a19bc5e98e40800f02ac06b8dc9000a033c636800702b6057c6cc8ce701f203aa003c0071c66036c71c80cf18da02ac00280d71b92079c47f869d015203a408c830307ca350c7648d9881d3036c71c80cf18da001c71988ff0d461b9c06c8e2f0156001406b8dc903ce188c30c80c1015a2df45bf8e31068e0cb448181b501ee04546a140ab800e38cc00280d71b92079c1fd80db1c7203040ab80ab1b3203640678e2f18da413c019840511fe3e7435186e70be639044118e31068e0cb41418831037228243da850d085e38ec1e58e348157055c0038e33000a035c6e481e70c46186406d8e39018202b45be8b7f01b2033c7178c6d0066101447f80e90d461b9c2f98e41104638c419682830372116c07b8529032100261ea9048800f001c47e8e3a800f033c63680d91c5e001406b8dc903ce0fec06d8e39018202b428680ab02ae056c0048d991c6e03a4894842d00fa0bd41838001000e16ec71640ab829e033c636800501ae37240f380db1c72238c3748759021202ac1ac835b1c6a38dc200892c8213036c71c814f01ae372400281e711c61b8c34f850d019e31b406c8e2f01822b1403d810908020d6c71b41e78306) (ReplayFast.packedGroup 6 0x4c0c840919c7a0024000831e80270014673815f002501fe061819080130f541ec800907ba38cc71c8e351c7e01fc6cc819f1f4a00042fa85ef1c5e05f4720407f9f4a001c71b8e3901960014673803706ae10d4029806b0002039c0ac801318da17d42f7807f1c5e3904701829913d223ac718872d03121a0471681d704d2092a03fc0010bea17bc7178e4105322ae2004c3cb001101868a884f880130004170844f0a364212003c06118da00246e4800519ce057c009892f000d01860308e350d22001a030c0091b9201fc2088e3907fa001467380611c6600c45bd80a51b32019c073817f02b202a40558091014201cc000827d017e06947188289050638bc134909b049502ae0028009014a01fc20b817481530eac217835300a6032c01b874120161df435a872d200a04041b7818d03f604da052c0a10122067c2688502812301fc2088e3900c238cc1d5842f0012372406583fd000a339c0188e3d0122061428581b708c605643aa8d99200a05ac78b40a180fe104471c80611c660eac21780091b92032c1fe800519ce00c422583ed1c7a02440c2850b036e118c0ab81590ea2366421d91651a8501fe0048dc9006201fc71c80cb014a112c05040a5814a00240038005161a02a428b817509a225b2054cb0d014a002400288e102ea13841fb40a58012372403f8e39019600c4050ce3d030a142c04881b702ae2c32048c00701221b84050803100c238cc37290051c7a00246e48007000a3c5c0b5843b00f701ec6a140a180c238cc1d483ab0d5638d203fc2a5000d00260048007000a339c03f8d9902ba0276497801280ff01940308e33000e00146738031160e350c07284231c7a063c03f8e8304fa027471a91b521a612543638bd50e7e03144f18e2f075e437c71f409d878a001a03fc007160e350c2118e3d000a339c07280611c6600c471c807f01231a4471a407f875610bc03ad0d3092a1b1c39f89e280c3001c0028ce700c231b403a801302be18346e44075855e001a030c061000e2e2c1e983cf1c7238fc22680aa80c310548aa400780ea31b401d809d000e38cc20a83c31711001e0308157013a0d7c224807f1b32001c71e818b000a339c073807518da38ec0188bdd0d6a02a409c84bf07e6104471c880b0121018604e807518da00ec0038e3d00fe366471d800519ce00c400080930822105471c8e33076e141c05084ad0966123c31b80611a863c547a881591b9102860028ce701ce00c43b286b717ba0564048409d80ea31b401d80071c7a38ec0028ce7000238d4246809d01260ff420884151c7238cc78b90b51a3d02760038e3d1c7638d424691b5000a339c03f8d9901ce01d4636803102ae079c719841504ae38e417c8507147e1ddc1eb84bf1c7e41348ca8585119d001e04e807518da105471984111c720ff471d800519ce001c71a8d1f0e621d54496809187ce3722003c09d00ea31b4003808d011e00146738e3b082a38cc01b84111c720edc20c83fd00fe3664073803106be024470180a117ba243435e83cd0e6a38fc2a78374814338e40028ce702b237240cc80a1079a2cbc84087211c5d02860028ce702b237247018e33000238fc2b28af50a9e16a45494091813a01d46368007011e104471c80011fea1ef40a74007800a339c71d807518da027420a8e33006e104471c83b707fa01fc6cc80e70062000401d809102ae2f7435e873506ea1534106800500ea31b404e84151c660004673807f1b32039c1fe84111c7200ec0488157006238ec5ee8037076e1af439a8d1f1c6a0dd4701854f1c7e0f34003409d813a007c301409d9e3a38cc225800519ce01fc6cc80e700ea31b401880010126055c5ee86b5015202746e483f70fa212fc09c818701dd02760028ce71c7601fc6cc80e700622f7435c817f101638e414381a3049101fe03f8e3d013a055c1a2409d814a38e471d807518da01fc71e844b09a241e4719800519ce00c404e8d4301ca2f7435a87371c1244fc71a409d80fe38f40798f6881371cc43aa892c80ff029471c807518da38ec1f0800519ce00c4283809b013a05a46e481850142032c0db86e50dc23fac72a8d43033603e4719841505f201fc1fa40f98196141c0188185036e1b9435c86e100e60f840028ce700020edc60d800b001a01fc07c86f0813b026c03a8c6d014a38e401d8e3b0a0e13ac0028ce7161a105420b8e33122e14c45bc852f0cf20c0c480891f1a860ae42d483591c5e38fc5978e34813701d463680a51c7238ec2838431000a339c0188157161a0ff420a8e33006e0edc04d84630eaa1cc43b383750b3a12ca04dc0a51c7238ec03a8c6d02ae0f8458684151c660edc0028ce7006e0ff44c48507086204c4018809d0136032c0668dc91c5e0c0c1348ff51a8638b4701848f03b63e6c3c286ca814b01d463680010882104405281571acd0296000807518da10442208d6700ea31b40528e3d0822110471d81691b920fd4050c50900620d441ad835f1c6638d41d6848d014102962688b7680eb0014673800100ea00bc0528dc90186057c12080131c7a0a7c6cc819f1fe207e46a190390a0a23820fcc4d11afe07e45878478853f02946e482411c7a0014673815f002638ec12481a3050e1ae414f42878dca0a1a052c0a506be3cbc052814d1c66112471d800519ce38e4009840502ae))) (q (q (ReplayFast.packedGroup 6 0x1ce439e87430d8a0fac8698f41216238f46cc8e3100de27a4008cacf2005002e6a180071c6e38d41fe800b1c720044719840318da001467380e5000e38dc21a80091b9200c401d8b0d1e1e3d6c0ab8d991c76061c1d6849117ba03dc35a40119a860424005c3fd000a339c07280071c6e38d41ab8053001237240358031000210041ff8c6d1c66011c7ae8f351e1e055c6cc818700160334717860d04d209bc71d8e2d1c0612447b681db11a1002e0c3800519ce039471a80091b92001c71b800b0d823fac7f18e7d027209f42608e3d03322c942298e41050a0a2c71782691c59002e0c3800519ce38d40048dc90062272c248860d1c750026004800b01410026004800b1c72142c06580071c6e10dc0028ce707520044719803706aa0ffc5a9401180220f0c71a40118752002c0098c6d001238e428580cb030a001c71b803100020d5c0088e3307aa38ec246911b0e7a40143738755014a238a008c0071c6e0d5c004800b1c72142c065843707fe118c3aa8045200a446a005c00b07b2004203ac41d15062e32008c031000a339c0038e37001206147ca8e330022141400b8c6d21d6002a00bc403129d00460058011000e38dc0028ce7001210dc0c2806b000211cc23d83fd088638d4029807f20b61a7c79d90eb18d9002e71d8f951c66001c71b800519ce002400b8d990016001c71b8f951c6600241aa803107520f1c4bc8e3480172f04005401781ce05642608c1b218a36ea008c0090002004400b8045199a38d2022c009000a12340b5849500f638ea00bc3c707b238d42468e3a8023001c71b8f951c660d54004803100220ea41e383d91c6a25e471d40118022350c0028ce705ea00446a180171c5e1aa470180a3013e3e547198009030a001c71b800519ce00c400080451c5a0a2414581db1c62390446c85c320461b9c037806d0a0a40240db40458022350c00b8e2f04fa3e547198009000e38dc0028ce7006201c40228e41052238c40d090891c6a01d40f38e3b21d631b486f84031c7e3cec58c8bc680eb0014673815702be2dac6364045800e38dc0048437000a339c07d9023033614146cc8159228d005e000828304fe0a147188e2d1c8201c42e14011800e38dc7ca8e330012005c6369087000a339c07280071c6e10dc01883a9078e01d471a40099c7a001c71b8009086a38d42168e39078e24a4719800b03463f9c476400b800a339c0038e370062350c0729087015231b2004c0091c7a002c00880911c71004608b80111c82002471d800b07520eb41dd8e3503d638fa005c0111c82026c71880091c7638f40038e37000a339c0008b7d16fe024c005804505060a247178ec104ce067c7018d9901ce056405582f71f2a38fc719854f06aa306c6be80c58e6a1af2055c00519ce38f40088e410002026c7188093001601141448ec1033e36640ac80e70346350c0c180091c7600c471c850d101604cc71981191c69002e71e80071c6e013c00580531a8638d40628e39023238cc1ff80aa818b014c0628e34812738f40d480050062032c06180c91c7231b4717806d007603ec83587db033e38fc5618f951c061594719854f1181011671e80111c82114c04d8e310306002471d80071c6e01ac0028ce700620004805905b0e821cc434f86e101a631b4036803b008a055c0ac80931b320ff40cf80bf053238bc19681bb0a0a143402d8e390d620f4471a8d1f1c6501160c180071c6e01ac82d869f0e821b840698c6d20161cc40188829046a238c2828e2f1c72408c83583d11c7e011471940d383060014673803102be004c58b8235036a094c717832b057d00460088e3301a631b47ca801281a7004471980091c7a00045be8b7f01a60ea40488e39088a1f5c20d80ee81a70044719809b1c620a440048e3b1c7a00045be8b7f023238d402980d31c7211143eb841b07a203be541851f08e9034e0c180071c6e01ac0188001019614347fc88290eb202960ab80d3163900460038e37000a339c0188011009e002c0298d431c6a02a463680a501560ffc71c80c5878e2102055c0071c6e0d540028ce7006e00c41b6872d0e661cac35d83e9020612fc0ab815922ca3662054c40318bd00460038e3700d6026c7188183052200146738011014a31b406184032172416a052c3a9210d004604d8e3106d2004406580c3019238e46368e2f007641ac3ed8e3f008a1cb439b8bc71c6a0f1c3548e030aca448a022c0071c6e0d540028ce7006e35f41b6854f07fa01147014011800e38dc035818305220d540028ce7006e00c4805905b164e1ae4398901f0dc20db41fe840318da00ec586809502ae094c11a8bdd1c5e00446bc823d1c59026e0028ce7014a38cc71e80071c6e00c4000809b1c8225144f48c6d00de100c62f80e71b31026e0028ce7014a38cc01b8e3d034a000404d844517b638b40d480071c6e0a2c05489eb00de01b46cc8173189231b43f584030f6902a60038e371c5a170471980011c5e02a41ed868f1c062f3c37a812121aa10e2054ce2f0be238fa052cf950137004c63680091c7638e471e80071c6e001467380a51c6a02ac71983ff013602a2055ce39000238f40098c6d00da27a472085ef1c7e0f5c05040a987fe347a052c00100da27a472081a5089e02fc14b8454812338ec1d483b7076238cc4948e34801338f400480910143) (ReplayFast.packedGroup 6 0x8b4441405582ae01547f98a0101b6389c61980591f59015633d864b0c2a055c598908d047e036402a8e2700b2075a11fc567100611642b0823e8557166414fcd271976049c66741578ace097c33d862f21de083c14f864b0c2633040ab8b31054a0aac1a080d9022242340bd817308b2015c27c816d003e2abc00485990bb6001a004c009054d0aae2b390ef0316389c34185e30b32176c72c8e2b044a3a12152c339066e05ec0b98acf2039055e107856721de062c0ab8ff30f8e280405880c101b641ec619863d22ea3cb41d380e31c9a16646ee89c70bb620ac6c4429f8ace43bc0c5867b0b660f6c790829f1fe628047e08311224d0a7e4d6858d186608bc4609011043233ac72781250252352417d8dca845f086429e82010b921e54377822e851743bc401827a851309ec01f8f72850f394c74082250d0638a2142c66b16e909de72e90b684bf097c13b428399b633841db8cde84ff16244ab421d87460e94014821c84fb0b3409c427784fa09dc892427da21e26d213bd10f04be26d4316827704be19ec887862f17f22b3413e8eed04fe23746a8889a84ff045402382d313e509f612f910f14be097c8878bf9159a09dc461804708be13c424f8eaf1e463ada13bc25f221e29e2137c3171295099e10c800104af3c6412b425f8cf63d14887858d0cf6086417280010622095e87f8348849344ec27c4241822a32da11fc8d514f2304453b423d83fa25ea11cc559021a130c3044235857222820fdc1a919da048c6a58bc1159107e661c8dd91ab6048c67b41e783ce07e46e3822b1b9d07e611382251bb5079e6e08dbf045237120efc2771139076e24f897682db19ac0b641d79f5a015a0ddc633059506e627181b78ba204ea0dac09d1e99066e457819b036a21fa0cdc88b036e18b40cd814f115a1dec61341b7911641b452241b585b6222a0d2c5450299066e37688b083330c5c33941698e3e1c3c0b48f2a820716cc0818204832f185487b41958cc644843fe41918c5618ea074c67901d102ae51880aa831f19542a4418d982e0cfa0c5d0f92381062656990a2830f15146ea4185807a1eda0c1c3d70f8105fe2cc873a82fb330c7e0805e813b16b41cf8ecd013a3e820b5c2e7147d05a616688fb2375056e18a8a3482b3178c72c414f8b5a037a0a6c6330b5a42542b0413ba10e017c5cd8b6882730acc0fe8239113104ce1b585a50402155a090c70122e103a633d89dc818f031c0744119983223ba08bc5d90569043631a874c821330cc61884570c71040e34185dc82031d243f09017136d03e664482b481ef16b408640f38bee3dfc3d885ff0d4d03be3e28c2681cf0bec361834c81ab03c45fc83911175034e2a3856281a328e470c40cd863a0d32065d19519e503268d78eff098d00c643d803081571d7418440a984f63bcc0468245005502962ec84e70ba2097a051c69301a102860208f6e80eb42a48b4404382ee010c06a8074813f069460f409b84860c6c18640918432000203fc4e322d9011e4d88a8d117e011c53a407b977a4602023c04715160b344e8811505d21c443cb8c26808f2a3403f807b008e25bc048809b151202762e7804da17a3d340ef804d20f9026e4d8807f148616ac454409180fe290c2d5807b136222a454485ad008e25bc2e8915880ff01fc03d89b1059a18b4023896f14ea024456d913b151229fc2d0820109023f245464091951a26c4023896f0122173c8368a888123296c048807f00f622fc2d8867b14ea18cc32584990c5e3b5c2628a7e812b42f4049c3bf03bd024645f89b11576245a03fc07f1512011c4b785cf00f62a344d8862d0e921c7c3cc8f8b184e445454581f71e9901fe50f8315143e40f44d8407b8dda2a3a023c2db136101160cb905c807304543e6403797823d9450984d680670f047d1401783fe24ea009c0130b3a005a018c88503fa224200bc0170b7a0ea42da856712b2083416083d707b60f341768e0b1cce39b47348039208606341a98c850e7220bc04a401792b2005c16082ed1ce5005e2d480138582257c106894305da382a008c2d90905002e67a8dff06750026228844707bd001e6968ef11b123b847818e01195e3c04092818f0a12005a002c0af05322752000c00b029a002471d80011c72002c0038e37000a339c0188e33006e0d541db83ff06da420c39984bf0ed200441e68e3f0b5212cc2828032802338cc0038e37000238e41ff80091c760edc8a18a3c801306e40054001925e3e5400583c7088600246e480011a8606544ed40019c7638cc00583c7000204ec7018191000a339c072804f000e38dc1aa80370012372403580130d0a1b040084013800e38dc1aa8403000a339c01b804506e603940048dc9006207ec08280130d6901160028ce70012372439680138d7e004672a815a801700246e482fb1c6a00246e480011a86002c24a84911c7a38ec11f815721de0274636400b9c6a001c71b8357086a350c0058013073600442b385e2802338d40038e3706ae10d46a1800b00260e6c00886c10e860fac2ef8e40806b0c144e44011800e38dc71a8d430016004c6f983a906ae10d40028ce701ca014c03580310002434c7a090b11c7a3664718813b1c0600d400883eb0e8a1a240ed8acf1c590046000806f13d2001c0084013800a339c07280071c6e0d5c21a80310002)) (q (ReplayFast.packedGroup 6 0x11c24f813b09ce028c08a89bb1b0504ee08580430012222c023849f041e04ec4dd81839a4a360c0918dfa8277010c12f888b008e127c1a081cd0d063d3c4dd908f03e901560fd813b04be060c273810b008600244458055008e127c89d85d10cf643bc03d8189037609ec1a090c704ca46cc4dd826283f70154124413b8306139c02a913b001213e422b80430216222c023849f1376349413281da80ab44ec2e8867b09c60a3c09d807e801319ec00484e300aa44ec14791390277192c14d825f0cf62de429c90af0a060ce4225801480ab19ec021800909c6065c018813b00aa07ec2378c7f040a11ac0e48109045e3c944a4801f06ee4502117c10b0d1a33742c6822e83f716540fd421d821632e413e8c5a83f7002433d84e30f8614e202ac00909c601545ba413b8012040e27181030b9a04ea0cbc2fb1eca14ca018c20d02062ef2004c67b001208740188197041900c633d821d037600240fd82af053e097c87f8337008600c484b811f05b2387c70282e31a790a7e33d821d055e06ec00481fb03ae010c018829f05b308f488a87051182220488088c2855f1734155c5b3170d0a7e14181fd226a33dc1158d270b66042210ec00903f6075c021867b06662ef4661812b053e33845fc80f107220864710821d1c090a7e0fe913519ee08946208cec825703dc14180318bca00c4095860485073384706827d856644d2004c1d70ba2060c0c48008847f32e482a902117f1062633d90ef0d062ef408882890b660abc3254009830644ec2e881fb03ae010c12f867b21de083c03d827904f63d241a080d908b2129c0048189079a16c411f905504ca169c5fc423f808613e411f8cb9040232f20c4c4590c9618cc0c4840f22bd062627c820f21de10841b181890bc22a64117829e831339345fc8cb880133f340c4864b0c66002213acf4921fe09d2132c481174244c211fc04319c633842f0823d893e011a117d05511523ec20c1d13b0ba219ec89c8a070132192c11785d121de060c820422f85ba43bc569918483f7075c12f867b0c5e139c77680a503f62ebc89d808f06822ad487d911083f70294317867b1dda04240fd8fb7112d07ee052804309ce028c084820d008e127c08a8d3c83cf113c4a485b10f49075e085817d89ce055e08590ef0f8e2652084c1fd040225c2073c12b008d03860fd8dcc814b19ec11d820704ed027e0e68220808726b405282010212027c33d86330c9616c451f85ad0b1a010c070820d17361654141827d2269038604f867b0c66192c2d880e1036e027c33d86330c9616344d680a50b6228fc454813314d1038604f867b0c66192c2d88156814b26b404f867b0c66192c2d88a3f0b5a163402188cd124603fc7e882cd0e0e04e434c897b014a2a7c0ab867b0c66192c2d891c2813f29e402180e7013e07dc1178219173a26fc4918aa701fe355204fc043021626b412f804321de08fc073820f045e027c19c817d06821d7c4918a6501fe08647e880a70e0a01dc3cb897b031609ec579866b01c105f649289c114ce2a9407f8201014e32c466c807705c625f40c58cd0813f010c073822f041e027c49289c1154a03fc100823c813f26b402190ef01ce08bc107809f01fe1d7c491409f847a027c0c58219198e33b40938cb281cf05f433d85b30c961854132906103ae047c84b80e683af05f413284a707023d3c0be867b0b66192c30a82650bc641840eb8043094e0e0408580571f2a02bc06c822103ce271c0948127047a0a7c1158cb484cb010c0be810b0b6608fc0fb82d913de04740eb8683135a18b4155892514ce09944be42ab855608b447342ab81fe0aaa0ebc88b03ae233a16cc68302fa19ec2d9864b0086042c157c5cf0c2a083c6c9811100e20d344b08acf167d08fe0be867b047e065e2d981970c9508fe11f820d0ba200fc8738d92847f43bc021825f05b20b8408582e5068208fc1578aa517f241dc20942e58086042c16c82e1013e083c02182af119e2fe411e42e1938224ec5ca89be85b3097c10790ef00861744117827b0682280448989ad01fe08f41008a76847f25f411f893a845f233c46685931116233c11788cc85a7222c10088b680a301447c342d1862e449a142c1f9044a08f66628ce1024e32c20bec8bb147e29e40be82191736017c665820f0b2a02bc06b82211c9204a40928d3282fb29e451f8b9b00be41242ca80af044208646758ced076e33a2084c0430215038633d8c2d184e2a9a052c1af095101560e382048087015433d8043014a06ec4e040a580860154070817d0b1a16cc2d88aa50402042453380a5155505f602a867b0c9618cc53c410995561764783810908be2a82070c0550cf60384325863305b625f2070c04300aa16342d985b1154a25f41668bb71555010e02184e716e9005e04f8017137d027e100823c808719ec13b817d09ca071c6188c331cfe45b4070804308ee389c057809e82fb0b2c142825f0cf618bc76b908702fa412402e83390fbe006c86642cb96ea055e335807a80ab159c02a8a3f02ae0b4416585b685a319ec317864b0c263304168847309ca071c7d98e7f1e350b465cd8ccb1da90b2e0ab8055057f173c03d4157935a08b44b54055935a055c02a85b3055f08b411f4055a1de26b40ab867b0c961854316805503861a0c22c8561226e08fe3af897a83af) (ReplayFast.packedGroup 6 0xdc00383330c5e069c03d8273069a19ac0418b390c7a162c0c184d7026d00de33d800b03764122005c25f0086001c005823d041e43bc09983411fda280401b908d01c213e40c18219153500de12f813301b2015c00f8043000e002c11e818901d6116419b8fa514023fb40888341041e43bc004867b0072060c03e83c705361b2407d80370226061203ec67b04be010c004800721de083c005823d02660cdc0888fed1402036422c818901d6015c00f8039005a0d041d480ab079a3c941d3912f08fa0784129807d022741545fc858f130101f60538d21218e01f2055c67b04be010c004800721de083c005823d02660cdc0888fed1402036422c818901d6015c00f80390682072201cc0ab1e462e9c0be80391a52094c0538cb71a42344468b8d090522044a099c043000e002c11e820f21de002433d81331fe6015c22c8803003a007c10f819301563c8c0cb815100720a1467641978086001c005823d031204cc0758193008e13e427589d31fe643bc57e908c8327010c003800b047a04cc02b801d043e200c09d81f48267097c0218007001608f40c490ef0cf602bc05880db01ae18f483d82210266065c0cf81930086001c005823d041e43bc00482dd07160e9c0e4c039218e011a0cfc0ad015e3f0415280590651065e79690fb032716cc4e34133815e088400380430c7a02c4005823d0312083c33d81f5032645d40858f2d074e055c3b88efd026619ac10082ab1979064e0218007001608f483d80db03262b4c4e34193815e08840218007001608f431e907b01ae036c0c48193079a271a0c9c043000e002c11e81f5041e43bc09981f9044a011c6e6850b1c9d062610790ef17360174824805f177a330c2ca87c321ba007431e81f90306087c09982251d86392a005c0070012065c005859922dd002e0cf8009000e065c22b81891116002c0758193008d002e05780d70c7a41ec110800b11ba08642ed8e5881d711640754197833e0624021820f000e19ec0cb81c9039a3bd46c0848f09223be477380ab0c7a46a20e6cf9501b603aa0e4c599118507062cc85a111bd065e0cb888a833f062444585b3032f23043af88c2832745bc3af845f116d06260038009173601745de859521ba0ccc0cd801d043e392445285951986388c1128e7a827713c4023413789e2249a099c1f51a7a125471040ab83ce242a052c4e516e90156445819b116604cc4604007800e1654003867b1bea1f0c02f84dd07ca14c201ccbf9043204546a58d471a8a30d48718d48806f274c0858cdd20aa04dc5fc40078cf600e433580a50556010c10790ef09ca042c26e846f0012001c28c83e508b2015c00f89491e1246240be858d05120aa401b8cdd0462415448886ea806f042c01b888b05a6080482a8d0c806f00dc10089a5022a27ea01bc10b20aa343452e40078cf600e433580a50556010c12f820f21de139408584dd08de001c1e6829b0a620d0413d821d006e04ec0848054800f19ec01c866b014a0aac021820f21de139408584dd08de002405580b9015a0704110845900ae14c400f8457078e2c245f2823f006e061482a8bf92366164c00341859a56089c676848d1c9504ee445820109e6235a055c67b007219ac05282ab0086083c87784e5021611bc05584710a4e0f1c02b801d0036087c8178189006d02ae01c866b014a097c10790ef09ca042c26e846f001214c419c834103923d3c13d84590d1a007400d801f155e0e9c897902f017a3e3412580ab0276334c5158125182504ee08591351a1a259a055c89705a2335444340a5807213743418803015a02c42388d8e807304ec052867b007214cc29c84711cfe010c0cb846f21de0614401805705362cc400e80190036192c10f861902fa00dc05581898312246410088f2815711c47b3819f1e2202aa0c4c5e31672315c626822709223b646c4417d806e04244e6413b8cf600e429c847115aa03ae40184a6814b19ec01c83c70a7100e633d803915aa1a0c2534039808611bc33d819701d6029409d8039111607240e3868302fa1a3429080370402415446f85991a5505f633d8ad521de222c021819708de002414d8b79006e080416990550c063432075c0a508de19ec075413b8cf6061201cc67b08de00e405280eb83ce0e9c2348b78814b007c7a740a3844202f472d4039a1de11bc12f8039031619ec0e383410086065c34180370bc604540518bf9236608646a740a3996a08946594039838e097c1a0867b0086065c237800917da083402a810919ba44d401c8bf880ab0834018803799ba2fe437c90548063045405180a7196a096c49c40098086097c33d80091116015401b84e30062065c05288d315aa040c6fa846f040a11ac1a080eb0bc63c944e6828319ba04948d98d40814b19ec01b84e3030900de0eb90ef008600dc7b280091116011c24f867b014a054409d80ad033e015c02f8b39003a06ec10f8f9f11ed04ee01b80a509f22b4431e850109be116422580ea814b43bc01b84e702f205ec0c988e101ae116472240a3a26a07fc82a40378146137c02180370caa00244458047093e0154052810b021e26dc2e68241226a174c82a40a584be43bc05184df008600244458047093e015433d862f1dda02945ba89b702fa08340dd90d706823d3c2f1801d049e087c5158fe1050d028e02180091116)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4403808f92ea2012025c0350096203c27888088097012c02384f11049012e025806700d20bfc38c879d09ea1c6c047810c8227019c03482ff0e3213d40328b4e821b01940348b4f107d023e03580690117172c2ff8658809704ec0b34049809200d4317806520521ab42f69179049a04ac05c814309a6323c319811b1e4a21640258133011619bc637856f1929022e64c8ca1188612544ec404b806a093412781f3015e28440358069223e13ec2b1810d1cae05ba024c035009217b401a80490d5a019c032824d1422093c05e802903e63eac42c8f250096044c045808f0ade1ee4622411394321ab40338d9f1b5608946ca408f94321ab4033808b0ade366c2f98d9681173ef4033866f1b5d012e6de8d9d0ade36ca024c06700d23d8c6d38b931b46012c0248da5010b141c023404b8c5e011c7b18b2d00ce01a42858d8d168205c2024c06700d2191c6d0403783de204a01ac085011e012c627806500d601a463d8035006e325c4c28f32806f01ac0258065011e0124655803702f90126047806500d6012c01a8c4f1bf2325c042804911d230fc01b8ca702ce12542478c9d194a253464d8113011632f42e790bc822701940358069054e31ea045c06500d601a463d857f0aee31c4654854f18d22ff41148c86810b012401a808f0096313c035806500d231ec05e80bb1ff5012e01a8049010a02f405d844d064a012c0454085806e00d4024808f010a022c7b1811300ca01a46fc8c7702aa4034823814082ab01a40328f6311d230dc6408f3718f212540b341418646009c0769045175e0fca089c0b91695022e01a832100ca023c0348c83006e060a042c035009244640428b55009704ac01b808f00ce0194629804b18a9021601a804922cd00de02484f8806b01240478113006a02145358036810b00d427380bb027e2e8c0bc4037811e0124089803500ce01940348037188e314c1218fcd18aa0c9c025c66f189500de0898037060a2b2c80640378f3e05040478049022600d404284e713fe012c0578ecb18763bec1089157006d012e0a0808f0092044c3178eed13fe05545f589350116012c0ca4155806a27fc2068af11fe100d64ff806300d601940348fd918f6313c1228243027e00d47dc8a37192e32ac27e817c822705540898049011e0194034896d030a062464083f7011e0194034844120fe31f462c850b008d0626182817320fe0fda0c2c08f009205544b68f3700ca044c32b862f07ee113483f8173030a0c1c7be863310b2088c46a8132830b01940348c83030732043378c7682ab023c0328113009201ac0348c7b189e0c1464b815520fe05ec6308183099e329a0c1c06700d60194034866f1956111c651850b10ca41644354155811e01940358c4f00d231ec1828c97027e01240c141138092023c035806500d2044c63d8c4f060a04fc64b815503070194035806918f6427c27f8cab02fb19bc653415581623fca089c04922ea0fe2024c08f09c2044c0a2817720fe018c0a28c4f02aa018c5c08145189e2d048ba860300910556270814502ee27fc1f68155009313840a2817717021dc426b80490c4a09ec607830a8227044c04289d3102a05be0338069105a0c044db411389c2023c033806500d20624023816f188e2c846258113032d05be0b7804682cf20dc189882481f7207c8898812811f03ec047816710ca060c279886082cf01ac0be88472056213207dc0fb011e13840b3818f09c20224047806700d601a40c281890326067c6da8da31b620a745aa89f901761bea0cfc06700d2117c4108b830e361fa461188448327023c0c9845f032f0c4c41041938c5e019c03580691b6a368c13682691f9a3b5c6d48db90be236b43228db6831f2e4c3648a288313019c034881f0602204a0c2cb5b09d60614419807d107d06160358069030a04dc4264185968a45143a5418380ce212c43584c910c903ee047816701f605bc0bec06b00ca2cf403e874b1f26440a0b7c0fb028a044a0b3c06b00d220ec435813796e21e743f2895c8227019c035806500d22cf43a5903500fa20b45c1883e81f7019c0358069106621345b8902b0f52211c38d814517062082055c11301f602aa099cc73195a15bc64f412ba2ce45ec19140fb80d6019403486570caa2cb40958add01f62b92095cb2d0426195432b808f1f8a04ac01a8251002a02f41fb412b965a1d1c035806916222e7c3d590651749044e33c806b00ca01a40558b2d20522b745cf8fc51f86419481f410d80d601940348811107a21bc5a786f716e103ae429881e8107020c42f8007096a029407540fba2f6063a07bc153165903ae0338065102e1fbc88487f681572d0444940838156020c42887ef00d6043442740e18972001a055c08310da219443080070932019c279816f0fe1020e42f87ef008e19ec3178065102e2d040b38ed70fed01f6035806500d22d8459e405595fe2bdc2f98b0480873d1c00040398c5a460a01bc08f1dba2faa018d06904f5002e57c8afb0cd9001e33d800b03764714003400983c63642003c00b0cf606ec5de8037000e19ec00581bb21de017402f87c3003602b4004908d05964332004c67b001606ec6618043041e43bc01b8007066603dc0048055007204ac01882828073010c004867b001606ec31980f700aa017c02e801b003a1f0c661820f21de) (ReplayFast.packedGroup 6 0x22a44cc80cd019213ac37983ff0af903362ec8075171d03264cc83e107c6267c26a847f00ea0642062c0d11c3903063768a4a815718b40b44069945e01a412a8c84814f468c0bb4099891a361a03fccf114f2391c7218ad880d7031450580ab1446029c513862f00fe288429e806b0cf203042ed8629141e138c6178b9512a501fe0558a23043201fc50780ab144603145058d770f621e442ed85970ae6286a035c0ab144603140358a0a80ff02ac511807f12a608b44c9407f8b9a029c51380ab14460314505809900fe01ae512806b008d03060558a2305a2275a053c637014d02ae05380c1018a282c063804708c216ac51280ab0de5031e2d686331111031606284a5144e286c0638679008e0a3434d40c7894a289c50d80c5018e11bc25a8a230b3203243f2867109d613cc50e84dd0a5e115c07940c98f2e309c51240c7818a129451380c11436011c27891a10fca1f9c34b8787018e12648838511113a283c0d78d3912021f244eb40c78b66192c0dd8615144643dc2cc8bb2818b176451240c194421e4c4c940ab89e2286a053c6ed144d023e27681da811b17645424051977a2e6c2b1400380060142006c62d08be0032045d0f904e9020e1508295068d020610c80c880f33b6c527407593360dac4d2406b81de25ca033c7c300cd01a65178c0304b2382a029d0dd00be035c6f680d91ce6036c75980c1210e324c7528053085e01745de9049173600b470d8d051d363f6c8b5825b21a2066c06382ad0355013e022804f16ce04447a3867d000212ec5768ef70a85019601890ba809f43bc0228065057a013c22c8057003a007c01e80690cd617440bd86ed215201d46828cd719f601e45d68201231e29bc2018cfe80d343bc03282bd00ae00f4027804504f201ac4978081010601a46f681291d71020e6828cd7044e3d240004081808a01f2035d0ef00ca0af402b803d003a1164027804500d601e203ec6ed118d01e66828cd719f6029c6808abf044e153c2b38001208633f459d85ef1a0d01ae8778065057a015c22c804f00ce01140358b5d1add01ae02286ed00d6386c7ed89ab040229ba035c04500d31bb41644067a1de330c5de80659d8e09ea027c2bd0222116484c40458cf63ff47ff8615009e01141a790ff057a0004107811100ae418401e82270382370c69d812319ad0116877804f1ffe19ec06b8de104ae1a0c02f879b008a0cf400082271841011606b80570d060d241458273008a19ac567900e80c7018c8db8e7480c717bc85f404f8006001c031860d1d36035c33d8de11ad6013c7ff825304ae1a0c3e390ef00be24bc0008e1b1a0a2fec64983cb1d6607640728ea515ce0d4c80c40638cf637846b5825306560d3c6f682bd030243bc02b8c93005a00f4682812300f1012e75e856d1d4501263c98a80806f011c22f8a58806b02e418e813f019a05d40bb8ed11af60c32007c45f022d00367db91b91efe1ebc11585fa80071bb40078003006a200401a800d0006019c03287ed035a03fc0b086dd0e4e0cc201ac049006a07dc0fe81ff00d6098440c8f4d10b23b7c4db403585620194034825d09ea1c94197400d806a1fda001c037008e0034033806b00d2018c3d3877500fa000c82c800d00d601a472b88668007003402580490cf2018c3d3877500fa1d3c3d486df0f3a00d407b8083010220e40018d57108d020603187a70eea1dfc033806b099618043e7407d80ce01ac43484cd10c5018e882885a809700d4035806900961dcc3ce8b710ffd012e00680350ff6019c03584cd0ff100de00680350106012c3f980370ff5012e006806700d6003c59b86d71f262d5c428400f810620d2006c00f10b601ac0348b710f521c6c006808301f5003e024803501ee012c031807d001a21ac26e8b4122d900360358069026d000e007800d0006019c035806500d2102c204838d1cae05940b1845d035a0dc4062810480fb022c03e80810fe9022e3ff884d166e2ca45a2408180d601a459b86db0dbe1e7404540638096020c41f8833010600d402480f700d601940348b710bb201f43d3883b0e9e19e426e8409185a115c22e8843107a14bc29f90328097020c0358069009620fc5b8879d071a204a025c04909be00d407b85d122da012c3108487010221ac43184f100c5020603580690b8a395c18887b318ea215a025c04b09d6012426f803501ee17448b6803500c701ac0348081184a2dc2025c04909be00d407b85d122da135426b814900c6012c040c7ff10d606c459b86d70dbe1b74786878b0e4e19c419a851280c7137c26b814909aa012401a80f70ba245b4025886b09e2218a025c3ef09be1744031806b00d22dc489985d90f421dfc18887af0f660234025837f010210a424584570486152c2fd404b809200d407b85d122da02340418065009610a41c189d30f9d012e22b81d10ae217ec1968c64809321c40358069103618b440e403590be020c0558034806f0c54033806b16ae1c4c5ef4035806a0164024803500d601940348321009600dc40283151cc2325c15b8e770526415a025c067103e20ec7dd871b0fd240b441b404980ce0124275804b103e3eec38a8674809700d402484eb0096044c075404b80ce01a4047404980d201240258037103e0c8418a8e62806f00d40258069021a019c4ba803682270c4c089410d80ce)) (q (ReplayFast.packedGroup 6 0x361204cc09917de123c77541339c96123c2b58ee882570f7c76a8076822f1bb485441138dda29f2086c6ed1371041e3768a9681a717341bd80d2820b1dc400c40c18bb60302032d0870d52019207dc2b30572256a07bc701222903ce7b080b481e3135400c40ef8b5601da053c65d014e1f6432b90ef1f8e406a053c1110cbe195432d86570d060d3487780a681d743bc82f8f2d1661039625a800680fb1744271807c81bb19ac13d4005800a362a066c0051dd903260028cc0812700140f6408d800a07a2045c0050a4901f6002904a80e300140f8405b800a19b202ac0050c4d012626f8018806f299c08a88b88033016c0248019006e0292024c055000e12e401bc0550032012402d8207000e12d45398055000e12640468047006e0ad202dc05b00d5012602489ae80b726bc02d807100aa0cac25a82eb0f360f6c02a8679003213942978df109d606a43944071814a006202dc047117a0c5431681b30fa501563768a86809f117403b40438c56080a00cc9af0c5a245445e87bb1fa1004e00f8f748017173c00390bd0126053a002c6670cd2055c021800b000a198400c86310c5e41d457680d700aa0a2c00986ed038e42a2021c20f0086006400586690c621984317866707b60f1c8d38abf17e22c8c58a826a8087013c7ca86310c5e2b5c528804f17ea01dc00c86690c621984317866717ce09ac1d6804317e2298c8438426809f01dc00c86310c5e013c0388ad714a22f9c1db8c00809f002c03b80190c6218bc56b91a70a3a2fc41d88c00803318c431780190b7a006431783dd05e22f3200cc00b000a01f400c805b180d00661ec800b009e002c1e5801880fb18bc25e86310c5e2944602405b976a17c4602404f800a30345dd85f31801002e066800a80871284446400b800a2eac027807d01162f4400583d900b5002e0458bd1000a2eac5e6800b0452010c5af408b8c5e0f745768bcc80fb013c03e8bd10ae2022c0f58bc481172f2403b808b07562f0a045c6690c62199c020838507120d6c843842480fb013c317807701162f141da807c8117013c317807700e22f0c1dd807d896e2f32038c6310fa9013e318804f179201c403b807d07720ecc5e187d5178901f603886310c5e466a038c04f1792175433486610c5e01c45e883cd07ba0f5c5e28bcd0a5e2f0c275876d118e438c8778ae080e300145d5804f00b717d45e4404f8c62183c305862f009e0f6c1e38bd101d6013c1ed8bd1000a2eac7a3822b16bd013e318862f0f7d008e1db8076803318c4307860b0c5e160455f40058046001480380050c1e182c00c804f0b5e007c79f401980b60014318862f17fe16e45f890870d522c2c00c405b800a01dc318862f00e216e428e80d91e52421c354805b17ce007c1d18bf100320eb44978c0480e3013c002860f0c16160c8d380d900b6007c37e404f800a2b5a011c0050c6218bc528401980ee19a4318866718020eac5f383851156279c02086d8800b001400c8071004601b45898f42801718c43178107093a08048c88aa8800b002c002804f0682022a027c0dd158d001600580050c5e2bac86f83cd07b643bc027807d068246b45e6407d8c5e0bcc177898316c62f32027c62f00f9002e334800b21de2652005c10b0cd219843178667009e0bc4005404f8c6218bc6b74005800a03340724005800a411c0278341037a022a027c005208e0364064804f019b18bc17840058c5e036431880cd1286001416380ef05e2013a077c62f0c6203c2066c62f01b218c40778005058e0334078c34105922f42066c0d901de001405f862f118e19a433080f1093239fc25540058c1e182c05e82bb000a0332078c0d9017e200c33486310cc218bc5b98b6f157e12ec1ce8fe5234d03be06c80c881d7161c55f40e58b522f42064c6310c1e182c317909703c20b0c0648005157d022e33486310cc218bc333810b01150336308862f052e0a4c14c830913162b045f040c98c6218bc4c340c18bb22af2045cd6f001501de0458a4700ee03040da8a450f26266a045c0c9019a159c03b808b01ca03ac8938315141903ae2ef82190ace178c6138b910ef5039603b80cd018218bc33d8ed701ca26dc4cf827719823e4488e899881cb18b4060862f00ee19ec76b80cd04ee33045248a3d223a2902068c56704cd03367c880cd226e24da066c5670b32258c31690f51e79025e10c80910c9233ba03bc097136e025c03b89910cd6198c32e80cd148a30b44988936819b025c03b914d0bb218ac3ee409780ee02ac3c98a450cc619743358c2d05b6254203bc0770b9e0334522407780ee025c0668a4512ca08b4166914914a61bfc385819b018228fc04e8115042a0692066c793012f26dc03bc5d9033601dc0cc83170fc61c3c0b5407780ee025c2cc8a46812f01dc2c680c10cd6198c32e85a1148a30b42e685450192025c0e3809d029a265c7c78484812f016404b40c981e244944cd4097931a0b6c4a34077819229142e686630cba19ac61685d90182033449b898d13320acc4ab87b10f5a1e447868c27176219cc4d084eb062216b406888f11e7a01dc5dc809715d103462e686630cba19ac616910b00b214d4571834c819b46e40648a450cc619743358c2d0bb21ebc4ab8962819303242ec85d114aa3ed43c787af12ae22a449b40c981920b344cd40c98cd6) (ReplayFast.packedGroup 6 0x1d4052807d116603bc027808b110207f413f85d91189022e04e8075000e00dc324801301d6173c085808b1a4501f604e80e5057e027403a80e501de001c0528499059a3f2c09c870712d61a64096404d813a040c04e8007006e1924009807d01ca01d410680ef009a04240524095813a001c01b86490026043a049c09d000e00dc32480130c82159c2cc8093012d00d604e8007006e1924009867b032a19ac01b8145006a05d40bc862504da41ba039c0a505b644d2033c09d006e001c32485dd01bd013604e80e5000e00dc324904919c9011604e804d013a02540034035813a0504039867b014e051401a809b0f12058c0548155017d00de033803701a22fe403a809100ce00dc04f804481a3027401b810b00ce001c06880e500ed0346069803701a2042c02384f11a0602ac03388c304420242069c09d01a200dc0858067000e01dc072804701a613c468140d3813a001c0338037021601dc0728047015605441108cc9035e034a070c0a5117603fc4894077973624bc02f805d19f63404058801f00ee0e8467e40d380ce00dc048891a81a30274033867b01a229e2041c7930149019e04e80a5010608048c68d3700ce374a041c09d010634dc01b810b177a335a041c075008e02748c680a501061e4c53b4083813a34dc0b880a5000e1264278850f01ee1e0a022c083044100de04e8045038e001c25c8045038e011c04e8d3701a619ec02281c7019a03840e181a9014a18b40038499059a00dc27584f109de29e40a081450032045c2ed847f0c2e0f8432681650b1a1454534403785f606a428885e90f020c4478690a7026a3ac46b4845f006d04d6083915d02820514185862502c5034e04e80d3008a001c0e1909081a702747ff80d314f2029431689ed062e04d2069c045038e034a09bc0cb0295038604e800707b2027402281c701c104ce2f58ed30196323401b86d4808b02740228f830cf60d2c1a78297212e04ca022c09d02a60112099c1e12349034e04e80a50c5a001c24c867b166a011a052c0d3134a02744db89ad014a039402380070932003a07cc5410bae05fa052cb9b013a001c07c8649014a042c25c80750266344c86e892f1a16063c6874133813a001c07c80a5021612e403a8101813a192486e892f0202346c0be8d14820305dc03b8d2281f30274052810b000e12e403a8b9b19f643744978cfd00ee3402052c09d000e029425c40d381a6139c5ba809d01ca011c07c80d3040e274c08040f9813a034c33d80e5019a081c05389b7137e263c104893a814f027433d80a70191034e04e813301a603e44d985b30bba43e44d6809d1116039402388f3136a06bc2cc81150432373c17d8d4c81f3034c0998adb1365034e04e8137026603e44d985cd1e9a034c1cf40f9813a04dc09980070932053c4df81b9008e05c407c414f829e027209bc09d0266001c24c89ad136626d409b8103008d04de2788136826704cc04e888b135a23cc00380e5008e06bc3158499231504ce099809d000e12e427181b7092e00420acced302b1054e04e80070cf6437c1a7413782e22e6200ac4f309de2482009c09d034e054c3098ffd0cbe19740858007033612d430d83d907aa43bc2ae842903561a1c0098be91f5e3f742f282368027027409b867b002a0d34009816683571a2c7b8857a834f197c8778e5d1e9e26520cdc657013a19ec0cd418d813a18cc32686630d9e151485e83bf0b0e06348a941a59ada3afc2478eba833f000489690ad091e358a0cbc4f3032d06762768ed91d7d06662488a7880870274003832100d629e44ec8def00862a7a0cbc4ef1195044e2c989de821b027400381cf18ba051c05b8969133a2d0c608850713b901ce0378072820f02ac55840b9a2ba3ac2055c0b91f310276086809d008e041c31687490fc2405c089409d813a02aa0cac14100b5050e2e78621028625841ae4161a296078c779414b89e629e2054c1630c060062043c04904f602a4043814b028602fc0b0816281570434055806a82bb32446d6815d1a01009601282d51ef607940ce8f8882cb15043d1901280e701cc0b140d39f42034a047c481011d02062778599010105660ca8ea8822f05140a08164813b449403ac19700ea039408b40758f86065c7d8819700ea44d408b80ef033219f42ec89570f5e1ec43d6878f0f223c348498adf172e41545fc83110b5a02746ac8633069a2b8c65f4075832e045c07780070cfa01d45fc91b30432449c188834d069643fc324815880eb066403e8197022e19f40a79055033e3ec407785d90a7e08cc03a87e50f1e2e5c3d783110bf1067e077866b1f62176429f80750f1a1e3c78687af17623e9c2fb407581de172403a8550833319f432b819903371f0c6618e0700bd06660728117032f03f446941239aca048c6f341959d6213046d64193897a06fc32641918752118a03bc3ab00ed063e1d9807683130ec403b4185877a01da0c1c3b500ed05f61dc807682ef0ebc03b417188c201da0b7c3ad00ed05ae1c8807682d312fc2744167897e0fe200cc4d70031059626c801882c7136c00c416187da00620a4c149003105561f88018829b0fbc00c414b829600620a2c1450031050e24480188283138400c413f89ba006209bc655003100d60de8034800b187c00241338b3e01da04cc099026e04cc5f741378ad2))) (q (q (ReplayFast.packedGroup 6 0x1c79340e7800e21d2072d1c3013903864d1809c816b001c05a40df800e3b6a06ac00713b1034e0038c1881a3001c0a340cd800e2c6a064c00713bd031e00389e0817f001c87940b9800e43b2054c00711b5029e0038f1e814b001c44f40a1800e3d5204fc0070b45026e00388c8812f001c55940958ca60272049c6cf0139023e25a809c811b3d1404e408b8cf20272044c63f0139020e319809c8103001c484407d800e285203dc007064101e600382c680eb001c0e740738b620272037c007058101ae2d9809c80cf193404e40658ca2027202fc64f01390166321809c809b001c73c4041819205ec02d808904e100e604e86a5015e010421f82210b5a314201bc6a5016240da01ac00705d500b600380788053001c035401b800e0c543b7400d801a23ca008c13f0a5d001604e802d0052001470a80110b6216cc4458201006900467598007000a385411582271cda3cc40004005813a00a400885b10d9e0f2c7a3809d005216c40c682dd21f618cc002806f1796161c310808c8023006c0fb809d00523acc2d980110069006e0038005178243e400082291cda411c01c4005813a00a4016888b009a001400d85b3006a080470a8f7b217500d6003802d046a237c73685db1e3e3ad200dc01b000a00d4759804d061e088c0008229044e39b48788e14806b3acc7d2802d0052188c01b89610381001604e80290c6611bc2d8864d006a199402c8625003202ac577800480b3027431980290b621934332846f006a0134185830f00b218847a481c480b300640b1844b149d006e003804d05ae006c18585a300ad0136003802d112a41ca022c065041900a60148eaf008a016474f40459996027402280290c66193c3328b74808b02740038029005a222c0228de7009a18cc7d4864f0cf2051c1008bbd1c29013600380451bce00b402681de80b305bc5cd8e96809b001c014802d21663a7c08580d51a010116003809d00523abc0e781cb0cf2193c31983a51d3e05bc0508e96805312e40168028806b00b40cb80b8805b00d46f3802d1d5e049c0948d650d263402016c045005a43bc01a88fd009a048c680803d1e5a45d4085805701da413c058846d0c7a0564082404d800e00b487780351bce1a4c5e08d0102e6057402381b30231011601a8044805b027401a802d096a0116824805d00be340400d80ad0236048a01ac09d000e035c3e382fb0f861a0c02b8d011aca385400e81251d5e12d41ee87171d66086c1138000805b3abc0168d010d26359409387c71bcd00b609481251bce0bec6b24029800e027433c888b006a3404016864f0ca618cc0228e6d005216cc11a82011c2a43bc341803f1ee637c2022c007208e43fc08f803995963a2a01bc00710fa41c201ac10b09ca055a016c09d096a00a46618e6c8053141415990870f86017402f8c911bce006c01680ad02be2b1408d81811ac9004e0148eee801f001c8cf8ee4801b001c035800d001e3464023400f801e001c315806b062a3e5a007c09d000e01ac18a800f1366031c89389b4801f1e4c007800700d61a54460400f800e0274063800700d60ae476c891c801b001c03582b9135a1c8c45d400b800e01ac0ea89ac800f027400380370c92004c01a800f0cf608ec026800d00b2173c0228c2d0282011c0058a610102297a005c09d000e00dc3248013006a003c33d823b009a003402c85cf008a30b40a0800b008e117c047803914f5003604e8007006e19240098035001e19ec11d800b009a011c052800d13ca27d416d845f129630b42e78141008a023c01cd13d14f1003604e80a5000e00dc3248013006a003c33d823b1f6e07dc1c6879705b600345308967184e061c52f400d813a013402380a505b618b400380370c92004c01a800f0cf608ec32c871b0e123edc0fb8499001a15540d48ed9008a061c335826f059d00d604e804d000e12e404e8035014a002c01c80ff121e013400785cd012a01241668047006e001c324862d21ee019c0704039813a02941668035006e002c007804d008e001c324862d0072243c2e6809500920b6c472807b21ee244c033c53b047100e604e800b009a011c00380a5093206bc7e887070d3204ba01ac0a5006a01cc892403587fa003c2e78045006a02740268007006e1924009867b001e30b40b485cf008a042c0528b3310ba2a540a18092806b0274026804708be002c0528007093200e407c891a8017003c052862d00ce002c38f91250f2201cc4628c270b9e0114461400b813a00dc03388b3001e001c3248013014a19ec00581f703fa22044628c2d030e050489e88c28017027403388b3009a011c003849900161c1c3c39107011622ea005c09d014a019c4598fb7112e003c8a482df110203f40058035118644f44624067801e029431682db11022e14033400f801e020c460400f81060274007804d008e029433d8a771a72039c4f880cd1231003e00780a5009a297402382011166295c03a84f10936453a007c08314ee02740268047000e126403e800f152101f604e804d008e117c0038499011601f4287408b809a04ea03ec0a502421e0a03ac115013a16840528201006e001c324807521f604744978d8080eb02740268037000e19247128d3f0d92047a026c09d006e03ac08580e5009a01f41c28075000e192407781011a2501f604e804d01ca) (ReplayFast.packedGroup 6 0x2e0228003041a0314054893d062a141c747400980060834022806f0a0e24f470980791c15000e02880130012000c07b80f9014e036408190cb21de002c00780150612186416a805f00ca040403590ba801f43bc00180d900a203e4074801310920f341b1808d001e040200ac001002a035406380cb033e01ac2758c11019100566af82fd1d120664746400ba1de000c06c80f901ee432c0818013014e0aa4004800104a61a4c5e082fb023605cc6248027004203341d38e5f1bbe0bf467c8c8b0102030c01782c503b9000e005808b0a0a014401883db000a0f5c1e6806b004a094c87790db01ba09cc29c90af0a5e035c760801500060bec0604003800a0144004800100362ac47718c8d0322000c3a8401b801200040098243018e006c06482012219005606f8fe880070c64001400ba1de0144018806b00160f3402983e100c201141ed800507ae009406e803b0d262f04050817302c631248ae8047002a042201dc05307c2323402780130bc6011461e849114ca1e4c4d3400b80a200c41eb83db004a002c06e80b28017014401885d100c201141ed800507ae0f3401280b500120004009803b0016124c02a8043048601b402480470a0e06748568a788093195c2e880490032107c02d8149029a021a036d15d005a012420f88e1029a46fa021c04500f6010a02ac0130bc5010e05f812e801700ec030805100620f6c1eb806b004a0f9c00580890c261744009805b0092178c8ae8619178201540d0830b008501568ae8619012e010e021819d008d002e2e880b50026017c32d86651de6107c0388fcd00160d9c02a400b81ea00ac08d814d0346011c0ce800a80c3009430b805f0cc6461a018c02500123fba012c05100260024036808d00ca025433186650c2e186430a807f06c63e5406d820b03ca00c4042900d1726119401280610bc601ec04d80f1026e3a3a012c1e50612009401680f080ff004c036808d1fae003c6338095008a019430c8663007e0144004868d041e43bc341907b013e18f403f80310196026404e89cf042229e41bc849f01cd021604a804f008a019430c808d0cc6004c004915b0bc6032c53c848d010a0c3c1848131048e0512042c09b00f62efc812400f80ca18540468663007e004c095855d0416178c16e90fb03ca25241d380bd0176037c007811b1db20462036c06d0116004c2f18085017239d2036c03f00da015a060ce8d1d12322c74390c11abd02ce2e8842880db01441eb803f00d608440f290fb05ba03cc1ed83cd03ee004c12980af015a02c406780d720f6027c007811b1ee62a8c29c850102190146009806d006e022c04a805f0b6e18542e7805080db02cc3548f2900be023430a8a6d0b6d004e041809300e6017c0598126801304a47a4812d0026020c077805f00123bca009c129025a3d24036821f1e3243e40518f131e7200747798013011a04bc05f8ebb1c2e0304746412f9d4e384c74480c199120804064806b210d02fe05f8c89025e383c10080c1210d04be2ed80c6817f3a4405f8d6c825b03dc07c8fde82533d240c5808301de017c331813d02c1049e041809300e6017c08ac08b006d041e0c4816f000a3e5473340bf89220352042c03700fb01f476c405380a6021479184790d9202fc7554085808a00dc03e804f00a60214002812702520004140812d0c7a047c7568107089604542808217034635b2096c5e31d7d04a609480ab05463afa094c07d0441049e0028045006e01f402780530be60212090c0ab05423a3a08acdeb1bca02ac2258a4f0a02377c0d18d3504420b8c00040859cd639c4225863d1e46041c08f8a4f0a0200146e88e751cca068c14882171aa5014e027803700fa01142468a7901720214002847916122932027c0371cd2013c0298004817f036c7f8405380a601f6039809280a711e45848ea707b617c4752404f9cd200dc2fa85f31d4a3a9c03985e2806f011405f8473000a06140c48053024244ac01b81151cd2143402782b900f9048602280bf08e600140c280530312008c7498e6703d617cc09040bfa10e01145cd8129017e062409385c7000904a63558b64824f421c0c4816f0306001474d8e991cce036c347848d08f6043c22080dd0a6d02fe73480b9857200a203cc48d021d011603c80830126017c3318665008a02e460a8f53000902e603c809300e6020c02f80b381f2036435490870201011602280d90171011603c80930af20004041805f0cc601cc0778e6f008a089470b4079817e3adc31e80ab023e01e40598606818301ac06040b38c7a02ac0598ad11bfa068c11089c4817f049c2f184eb017e0a5c4ce4127824e178c09682231cde03ec7a382731de600ec094808c825b39bc0009031045200fc75c812991f2181a093c5e310ed039e6b48deb1d461244073400b801629da092c4eb09e604fc0458532824705ac75041219d76008c74e41098a1a37aa04ec311013a042418482230195047e05585e6823b3a9c3378e8882333a440d280d4813301ec04c41178f8614c208acde90312378a04cc07f018e035404c8e4c822719940ab4007800e044a079c00701e503ee00380fa816f001c05b410f800e2552074c0071ef10276074809c8213001c0ad4103800e2b2a080c0071bad03fe003895881fb001c0e940f9800e429207bc007208d03be7d4809c81d7)) (q (ReplayFast.packedGroup 5 0x24075800502223dd407e80d901f203dc0378e5d02e6432c0b68040800b0024001892f000a43bc47e8001000e002c00f800d07ba23d484890d701620fd46468827008d0036005801d043e00fc7f7400b800624bc002800700ba015c1ee83cb015e02b405882210a0217ac0658a791f0a018c8cc4009800624bc00290ef11fa00040039049007a1f1c1ee83cb00ae3cb43ad9175015e02c431e80e301da041410f904f15e204ca000c0070012002c0358075021606340008d051992166405b4009801e0034003800300ea042c0008cc9016e03442c983dd1a09000603a8bf9008e08640008f19044200246ef80a502410036003800300220164085800d00ea34140268cc88023020c0338073001f001c005c4b90005001e004800f0006002c047808b0326001c0858cf9013e4242007c00b01160384003800da0aa00340ea80d28017000c003800b17f2023c048908704463d1c803806904e644d2005c003000e042c047807680130c54014400789ca000c0478b748007002c003809500d600244e9858d08ae000c7bf4007801600241ed80068007003c009800908ae000c2ed80fb175217f2003c0450016004c00480650c320044003838f091a005c0008019088a00b4568811f145a068c00a4019801e004c001804b01f639c200bc011008a001c24684910026088479c80ab1ad1001e0328619011a198c0098003002e03ec00c8221043e3c640518f13185202ac872811d1d8a001c7524019802e000400c82291d49006600983630011005e0078013002e0022008c00f002600240018a79021e39cc008801786c639a2008c00f002615b42b480011e2639d2005c00f001600da007c00300dd002e004809500161464072400b800601bc009800b001e00440b580fa8023000c087400f820e39ba005c003001201bc0098ff70016043c734400b8012004c7fb8ea31d42022c02f8617091e04942798d610a4e2f0400c400980060024041809300e6017c037811480130024001800b00de00da005c0090006002c7c08fa113de00fc519802a80170024001806f001639bc818810f01f6028c091400b800a002400581890046003c7498933022d003e04a80090066357401c80008017385c0c480231c263e8c70840098012025403580110016003a008c003041a01bc00b810f1c15002e04584eb09e60042004c0050016000c037800900d6023403286630c2a157c7a385e3019603ec03e8e748013002c004800f80060834037800f01fe382c3e580a8801f000c0378c1101f6382c0ff89408017000c03780a300160e9c7d083cd1fdd002e228844f01be002c035808d00ca198c30a8c670ab9) (ReplayFast.packedGroup 1 0x35041e000c00384b9000e0004002808300e6019c877811301d50016000800721de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28800 : (runProg 6 (evenMask 217) (s28800,get4 s28800 0) p28800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h42 h46 h54 h56 h63 h64 h68 h76 h84 h90 h91 h94 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4191 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z879 20),(R Z5568 u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1928,Z6682,Z1928,Z1928⟩,⟨(R u57 Z2936 57),Z7488,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z286,(R (R (R Z4774 u42 42) u76 76) u106 106),Z286,Z286⟩,⟨(R u7 Z1135 7),(R (R Z5762 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6979,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,Z7729,Z3317,Z3317⟩⟩,⟨⟨Z461,(R (R Z4981 u42 42) u106 106),Z461,Z461⟩,⟨(R (R Z1472 u30 30) u61 61),Z6162,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7132 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3564,Z7851,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z710 7),(R Z5288 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1754,Z6416,Z1754,Z1754⟩,⟨Z2660,Z7285,Z2660,Z2660⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4379,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5611 u42 42) u106 106),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1972,Z6892,Z1972,Z1972⟩,⟨(R u121 Z2961 121),Z7548,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4832 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5797 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2250,Z7021,Z2250,Z2250⟩,⟨Z3375,(R Z7750 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z5022 u107 107),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6224,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2489,Z7163,Z2489,Z2489⟩,Z3615⟩,⟨⟨(R u71 Z748 71),(R Z5358 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u67 67),Z6476,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7333 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4473 u42 42) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1049,(R (R Z5664 u42 42) u106 106),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z6912,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3107,(R Z7596 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z334,(R (R (R Z4862 u42 42) u76 76) u106 106),Z334,Z334⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5864 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2310,Z7061,Z2310,Z2310⟩,⟨Z3424,(R Z7768 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z631,(R Z5203 u90 90),Z631,Z631⟩,⟨Z1649,Z6288,Z1649,Z1649⟩,⟨(R u57 Z2518 57),Z7214,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩,⟨⟨Z794,(R (R Z5385 u90 90) u107 107),Z794,Z794⟩,⟨Z1847,(R Z6536 u28 28),Z1847,Z1847⟩,⟨Z2735,Z7400,Z2735,Z2735⟩,Z3858⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z4595 u107 107),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5713 u42 42) u106 106) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u56 Z2047 56),Z6940,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3200 126),Z7654,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4921 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u27 Z1353 27),(R Z6062 u28 28),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u126 Z2384 126),Z7091,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,Z7817,Z3469,Z3469⟩⟩,⟨⟨(R Z673 u30 30),Z5247,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1700 65),Z6368,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,(R Z7250 u28 28),Z2610,Z2610⟩,Z3722⟩,⟨⟨(R u1 Z830 1),Z5516,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,Z6598,Z1871,Z1871⟩,⟨(R u63 Z2839 63),(R Z7445 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4219 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,Z5587,Z909,Z909⟩,⟨(R (R Z1948 u46 46) u54 54),Z6704,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7508,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z290,(R (R Z4787 u76 76) u90 90),Z290,Z290⟩,⟨(R u7 Z1143 7),(R (R Z5768 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6988,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,(R Z7734 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4986,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1495 u94 94),Z6172,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2461,Z7141,Z2461,Z2461⟩,Z3570⟩,⟨⟨(R u7 Z719 7),(R Z5303 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u106 106),Z6432,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2664,Z7292,Z2664,Z2664⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4393,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z977 20),(R Z5617 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1976,Z6896,Z1976,Z1976⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7563,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4840 u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5805 u107 107),Z1182,Z1182⟩,⟨Z2260,Z7025,Z2260,Z2260⟩,⟨Z3382,(R Z7754 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z559,Z5031,Z559,Z559⟩,⟨(R (R Z1605 u91 91) u127 127),Z6236,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2497,Z7169,Z2497,Z2497⟩,Z3619⟩,⟨⟨Z758,(R Z5367 u90 90),Z758,Z758⟩,⟨Z1818,(R Z6493 u28 28),Z1818,Z1818⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7348,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4524,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,(R (R (R Z5668 u42 42) u106 106) u117 117),Z1070,Z1070⟩,⟨(R u71 Z2016 71),(R Z6922 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3117,Z7608,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4868 u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5906,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7072 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3433,Z7781,Z3433,Z3433⟩⟩,⟨⟨Z641,Z5224,Z641,Z641⟩,⟨(R Z1654 u94 94),Z6304,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2542 121),Z7222,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3670⟩,⟨⟨Z804,(R Z5391 u90 90),Z804,Z804⟩,⟨Z1852,(R Z6550 u28 28),Z1852,Z1852⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7413 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4635 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R Z5721 u107 107) u117 117),Z1105,Z1105⟩,⟨Z2061,Z6953,Z2061,Z2061⟩,⟨(R u126 Z3205 126),(R Z7690 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4929,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z6093,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R Z2396 u106 106),Z7099,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3475,Z7828,Z3475,Z3475⟩⟩,⟨⟨Z680,Z5260,Z680,Z680⟩,⟨Z1712,Z6380,Z1712,Z1712⟩,⟨Z2619,(R Z7254 u28 28),Z2619,Z2619⟩,Z3729⟩,⟨⟨(R u65 Z847 65),Z5537,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z6628,Z1893,Z1893⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7449 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4231,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5599 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1954,Z6884,Z1954,Z1954⟩,⟨(R u121 Z2953 121),(R Z7523 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z294,(R (R Z4793 u76 76) u90 90),Z294,Z294⟩,⟨(R u7 Z1149 7),(R (R (R Z5775 u42 42) u106 106) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,(R Z6996 u28 28),Z2198,Z2198⟩,⟨Z3328,(R Z7740 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z493,(R Z5008 u117 117),Z493,Z493⟩,⟨Z1553,Z6188,Z1553,Z1553⟩,⟨(R (R Z2477 u46 46) u64 64),Z7148,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3577⟩,⟨⟨(R u7 Z725 7),(R Z5340 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,Z6445,Z1773,Z1773⟩,⟨Z2668,Z7300,Z2668,Z2668⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4425,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5628 u117 117),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R u7 Z1986 7),Z6900,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7588 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4847 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1193 20),Z5818,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2267,Z7039,Z2267,Z2267⟩,⟨Z3388,(R Z7760 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z599,(R Z5038 u117 117),Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6252,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2502,(R Z7178 u28 28),Z2502,Z2502⟩,Z3635⟩,⟨⟨Z774,(R (R (R Z5375 u42 42) u90 90) u106 106),Z774,Z774⟩,⟨Z1823,Z6512,Z1823,Z1823⟩,⟨Z2700,Z7365,Z2700,Z2700⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4559 u42 42) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u117 117),Z5696,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2022 71),Z6928,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3121,Z7627,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),Z6036,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2336,Z7082,Z2336,Z2336⟩,⟨Z3445,Z7792,Z3445,Z3445⟩⟩,⟨⟨Z649,Z5235,Z649,Z649⟩,⟨Z1659,Z6324,Z1659,Z1659⟩,⟨(R Z2581 u54 54),Z7227,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3689⟩,⟨⟨Z808,(R Z5401 u90 90),Z808,Z808⟩,⟨(R u68 Z1857 68),(R Z6562 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u126 Z2818 126),(R Z7434 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,Z5745,Z1118,Z1118⟩,⟨Z2074,Z6965,Z2074,Z2074⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z7694 u28 28),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4940 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z6116,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u63 Z2407 63),Z7107,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3519,Z7842,Z3519,Z3519⟩⟩,⟨⟨Z693,(R (R Z5271 u42 42) u106 106),Z693,Z693⟩,⟨(R Z1736 u42 42),Z6392,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2635 u59 59),Z7261,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3737⟩,⟨⟨(R u65 Z854 65),(R (R Z5545 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,Z6646,Z1908,Z1908⟩,⟨(R u56 Z2885 56),Z7457,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4291 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z5604 u117 117),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1960,Z6888,Z1960,Z1960⟩,⟨(R u121 Z2957 121),(R Z7528 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z298,(R Z4818 u76 76),Z298,Z298⟩,⟨(R u71 Z1165 71),(R Z5790 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z7008,Z2242,Z2242⟩,⟨Z3337,(R Z7745 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R (R Z5015 u42 42) u106 106),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z6200,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨Z2482,Z7155,Z2482,Z2482⟩,Z3594⟩,⟨⟨(R u71 Z740 71),(R Z5352 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1790,Z6460,Z1790,Z1790⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7322 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4439,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,(R Z5639 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z6906,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3092 u59 59) u64 64),(R Z7592 u28 28),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4854 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5833 u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z7050,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3415,(R Z7764 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z621,(R (R (R Z5198 u42 42) u90 90) u106 106),Z621,Z621⟩,⟨Z1638,Z6268,Z1638,Z1638⟩,⟨Z2506,Z7204,Z2506,Z2506⟩,Z3644⟩,⟨⟨Z782,(R (R (R Z5380 u42 42) u90 90) u106 106),Z782,Z782⟩,⟨Z1830,Z6525,Z1830,Z1830⟩,⟨(R Z2716 u84 84),Z7391,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3833⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R Z4571 u42 42) u106 106),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1082,(R (R Z5709 u42 42) u106 106),Z1082,Z1082⟩,⟨Z2031,Z6934,Z2031,Z2031⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7632,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4879 u76 76) u117 117),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6048,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2345,Z7086,Z2345,Z2345⟩,⟨Z3454,Z7801,Z3454,Z3454⟩⟩,⟨⟨Z653,Z5241,Z653,Z653⟩,⟨(R u65 Z1689 65),Z6348,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2589,Z7243,Z2589,Z2589⟩,Z3696⟩,⟨⟨(R u1 Z814 1),(R Z5512 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),Z6580,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7440,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3878⟩⟩,⟨⟨⟨Z268,(R Z4746 u76 76),Z268,Z268⟩,⟨(R Z1127 u94 94),(R (R (R Z5756 u42 42) u106 106) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2080 u120 120),Z6975,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3302 126),Z7715,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4966,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z6130 u28 28),Z1461,Z1461⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7128 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3530,Z7846,Z3530,Z3530⟩⟩,⟨⟨(R Z703 u94 94),(R Z5278 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1741,Z6408,Z1741,Z1741⟩,⟨Z2646,Z7276,Z2646,Z2646⟩,Z3753⟩,⟨⟨Z869,(R Z5551 u107 107),Z869,Z869⟩,⟨(R Z1922 u117 117),Z6664,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z7482,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4197,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z881,(R Z5573 u117 117),Z881,Z881⟩,⟨Z1931,Z6688,Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z7491 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z287,(R (R Z4775 u76 76) u107 107),Z287,Z287⟩,⟨(R u7 Z1137 7),(R (R Z5763 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z6981,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,Z7731,Z3318,Z3318⟩⟩,⟨⟨(R Z462 u42 42),(R Z4982 u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1485,Z6164,Z1485,Z1485⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7134 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3566,Z7852,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z713 7),Z5292,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,Z6420,Z1757,Z1757⟩,⟨Z2661,Z7287,Z2661,Z2661⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4380,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5612 u42 42) u106 106),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1973,Z6893,Z1973,Z1973⟩,⟨(R u121 Z2962 121),Z7557,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4833 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1174 71),(R (R Z5798 u107 107) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2251,Z7022,Z2251,Z2251⟩,⟨Z3376,(R Z7751 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z547,(R Z5023 u107 107),Z547,Z547⟩,⟨(R (R Z1602 u91 91) u127 127),Z6226,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2490,Z7165,Z2490,Z2490⟩,Z3616⟩,⟨⟨(R u71 Z749 71),(R Z5361 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6480,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u20 Z2681 20),Z7338,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4475 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,(R (R Z5665 u42 42) u106 106),Z1051,Z1051⟩,⟨(R u71 Z2010 71),Z6916,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3114,Z7598,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4863 u42 42) u76 76) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5878,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2313,Z7064,Z2313,Z2313⟩,⟨Z3425,Z7778,Z3425,Z3425⟩⟩,⟨⟨Z632,(R Z5206 u90 90),Z632,Z632⟩,⟨Z1651,Z6292,Z1651,Z1651⟩,⟨(R u57 Z2524 57),(R Z7217 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3663⟩,⟨⟨Z798,(R (R (R Z5386 u90 90) u107 107) u117 117),Z798,Z798⟩,⟨(R u68 Z1848 68),(R Z6538 u28 28),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2738,(R Z7401 u28 28),Z2738,Z2738⟩,Z3859⟩⟩,⟨⟨⟨Z194,(R (R Z4607 u107 107) u117 117),Z194,Z194⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5715 u42 42) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2052,Z6942,Z2052,Z2052⟩,⟨(R u126 Z3201 126),Z7657,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z387,Z4926,Z387,Z387⟩,⟨(R u27 Z1358 27),Z6068,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u126 Z2388 126),Z7092,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,Z7822,Z3470,Z3470⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5248 u42 42) u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z6370,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,(R Z7251 u28 28),Z2611,Z2611⟩,Z3725⟩,⟨⟨(R u65 Z840 65),(R Z5517 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z6600,Z1879,Z1879⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7446 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4221,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5588 u42 42) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6708,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),(R Z7512 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z291,(R (R (R (R Z4789 u42 42) u76 76) u90 90) u106 106),Z291,Z291⟩,⟨(R u7 Z1145 7),(R (R Z5769 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6992 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3322,(R Z7736 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4987 u117 117),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1496 u94 94),Z6176,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2463,Z7145,Z2463,Z2463⟩,Z3572⟩,⟨⟨(R u7 Z720 7),(R Z5327 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1763 u106 106),Z6436,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,Z7294,Z2665,Z2665⟩,Z3764⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4405 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u20 Z983 20),(R (R Z5621 u107 107) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1977,Z6897,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7566,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4842 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1184,(R (R Z5807 u107 107) u117 117),Z1184,Z1184⟩,⟨Z2261,Z7026,Z2261,Z2261⟩,⟨Z3384,(R Z7756 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z569 u28 28),(R Z5032 u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1606,Z6240,Z1606,Z1606⟩,⟨Z2498,Z7170,Z2498,Z2498⟩,Z3620⟩,⟨⟨Z765,(R Z5371 u90 90),Z765,Z765⟩,⟨Z1819,(R Z6494 u28 28),Z1819,Z1819⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7352,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4527,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u117 117),(R (R Z5670 u42 42) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),Z6923,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3118,Z7614,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4869 u76 76) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,Z5918,Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),Z7075,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3437,Z7787,Z3437,Z3437⟩⟩,⟨⟨Z644,(R (R Z5225 u42 42) u106 106),Z644,Z644⟩,⟨(R Z1655 u94 94),Z6308,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2556 u117 117),Z7223,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3671⟩,⟨⟨(R Z805 u76 76),(R (R Z5393 u90 90) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u68 Z1853 68),(R Z6552 u28 28),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7418,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4659 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z5734 u117 117),Z1108,Z1108⟩,⟨Z2067,Z6955,Z2067,Z2067⟩,⟨(R u126 Z3207 126),(R Z7691 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4931,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z6100,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2401,Z7102,Z2401,Z2401⟩,⟨Z3509,Z7829,Z3509,Z3509⟩⟩,⟨⟨Z682,(R (R (R Z5268 u42 42) u106 106) u107 107),Z682,Z682⟩,⟨Z1724,Z6382,Z1724,Z1724⟩,⟨Z2620,(R Z7255 u28 28),Z2620,Z2620⟩,Z3732⟩,⟨⟨(R u65 Z849 65),(R Z5538 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z6632,Z1894,Z1894⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7450 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4263 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5600,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1955,Z6885,Z1955,Z1955⟩,⟨(R u121 Z2954 121),(R Z7524 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z295,(R (R (R Z4795 u76 76) u90 90) u117 117),Z295,Z295⟩,⟨(R u71 Z1158 71),(R (R Z5777 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2200,(R Z6999 u28 28),Z2200,Z2200⟩,⟨Z3331,(R Z7741 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z500,(R (R (R Z5012 u42 42) u106 106) u107 107),Z500,Z500⟩,⟨(R u63 Z1557 63),Z6192,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7150,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3589⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5342 u42 42) u90 90) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1787,Z6448,Z1787,Z1787⟩,⟨(R u20 Z2670 20),Z7303,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4427,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5632,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6903,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),(R Z7589 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4849 u42 42) u76 76) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5819 u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2268 u42 42),Z7040,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3390,(R Z7761 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z609,(R Z5047 u117 117),Z609,Z609⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6256 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2503,Z7189,Z2503,Z2503⟩,Z3637⟩,⟨⟨Z777,(R (R (R Z5376 u42 42) u90 90) u106 106),Z777,Z777⟩,⟨Z1824,Z6516,Z1824,Z1824⟩,⟨Z2706,Z7380,Z2706,Z2706⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4561 u42 42) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z5698 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6929,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3123,Z7629,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4874 u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6040,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2339,Z7083,Z2339,Z2339⟩,⟨Z3446,Z7796,Z3446,Z3446⟩⟩,⟨⟨Z650,(R (R Z5237 u42 42) u106 106),Z650,Z650⟩,⟨(R u1 Z1663 1),Z6328,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2582 u54 54),(R Z7238 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3690⟩,⟨⟨(R Z809 u76 76),(R (R Z5404 u90 90) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1858,(R Z6568 u28 28),Z1858,Z1858⟩,⟨(R (R Z2821 u117 117) u120 120),Z7436,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4741 u42 42) u76 76) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5753 u42 42) u106 106) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2077 u120 120),Z6968,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z7695 u28 28),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4942 u42 42) u90 90) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6120,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2413 63),Z7113,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3524,Z7843,Z3524,Z3524⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5273 u42 42) u106 106) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1737 u42 42),Z6394,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2638 u59 59),Z7262,(R Z2638 u59 59),(R Z2638 u59 59)⟩,Z3738⟩,⟨⟨(R u65 Z856 65),(R (R Z5546 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z6648,Z1919,Z1919⟩,⟨(R u56 Z2888 56),Z7458,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4299 u90 90) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z5608 u42 42) u106 106) u107 107),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1963,Z6889,Z1963,Z1963⟩,⟨(R u121 Z2958 121),(R Z7529 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4821 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5791 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2247,Z7010,Z2247,Z2247⟩,⟨Z3341,(R Z7746 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5016 u42 42) u106 106),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1581,Z6208,Z1581,Z1581⟩,⟨Z2485,Z7156,Z2485,Z2485⟩,Z3596⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,Z6464,Z1791,Z1791⟩,⟨(R u20 Z2675 20),Z7327,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4443,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1044,(R Z5643 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R Z6907 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z7593 u28 28),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4859 u42 42) u76 76) u106 106) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R Z5843 u117 117),Z1210,Z1210⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z7051,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3417,(R Z7765 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z623,(R (R Z5199 u90 90) u107 107),Z623,Z623⟩,⟨Z1639,Z6272,Z1639,Z1639⟩,⟨Z2507,(R Z7205 u28 28),Z2507,Z2507⟩,Z3645⟩,⟨⟨Z783,(R (R Z5382 u90 90) u107 107),Z783,Z783⟩,⟨Z1832,Z6526,Z1832,Z1832⟩,⟨(R (R Z2717 u84 84) u120 120),Z7392,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3837⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R (R Z4575 u42 42) u106 106) u117 117),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1088,(R (R Z5710 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u56 Z2038 56),Z6935,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3195 126),(R Z7633 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4883 u76 76),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6052,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2346,Z7087,Z2346,Z2346⟩,⟨Z3455,Z7808,Z3455,Z3455⟩⟩,⟨⟨Z654,Z5242,Z654,Z654⟩,⟨(R u65 Z1692 65),Z6352,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z7244,Z2602,Z2602⟩,Z3716⟩,⟨⟨(R u1 Z817 1),Z5513,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1863 68),Z6584,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7442,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3879⟩⟩,⟨⟨⟨Z269,(R (R Z4768 u76 76) u90 90),Z269,Z269⟩,⟨(R Z1128 u94 94),(R (R (R (R Z5757 u42 42) u106 106) u107 107) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2081 u120 120),Z6976,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3303 126),Z7723,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z436,Z4968,Z436,Z436⟩,⟨Z1464,(R Z6132 u28 28),Z1464,Z1464⟩,⟨(R Z2449 u107 107),(R Z7129 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3531,Z7847,Z3531,Z3531⟩⟩,⟨⟨(R Z704 u94 94),(R Z5279 u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1744,(R Z6409 u28 28),Z1744,Z1744⟩,⟨Z2647,Z7277,Z2647,Z2647⟩,Z3754⟩,⟨⟨Z873,Z5559,Z873,Z873⟩,⟨(R Z1923 u117 117),Z6668,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7483,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4199,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z5577 u117 117),Z882,Z882⟩,⟨Z1937,Z6694,Z1937,Z1937⟩,⟨(R u57 Z2946 57),Z7497,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z288,(R Z4778 u76 76),Z288,Z288⟩,⟨(R u7 Z1139 7),(R (R (R Z5764 u42 42) u106 106) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),(R Z6982 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,Z7732,Z3319,Z3319⟩⟩,⟨⟨(R Z464 u42 42),Z4983,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1487,Z6166,Z1487,Z1487⟩,⟨Z2454,(R Z7135 u28 28),Z2454,Z2454⟩,Z3568⟩,⟨⟨(R u7 Z714 7),(R Z5294 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1759 u106 106),Z6424,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2662,Z7288,Z2662,Z2662⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4387 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R (R (R Z5613 u42 42) u106 106) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1974,Z6894,Z1974,Z1974⟩,⟨(R u121 Z2963 121),Z7559,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4838 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z5802 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2252,Z7023,Z2252,Z2252⟩,⟨Z3378,(R Z7752 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z550,(R Z5024 u107 107),Z550,Z550⟩,⟨(R Z1603 u127 127),Z6228,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2491,Z7167,Z2491,Z2491⟩,Z3617⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5363 u42 42) u90 90) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6484,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u20 Z2682 20),Z7339,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4519 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,(R (R Z5666 u42 42) u106 106),Z1054,Z1054⟩,⟨(R u71 Z2012 71),Z6919,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3115,Z7603,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4864 u42 42) u76 76) u106 106) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u120 120),Z5898,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7068,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3427,Z7779,Z3427,Z3427⟩⟩,⟨⟨Z635,Z5222,Z635,Z635⟩,⟨Z1652,Z6296,Z1652,Z1652⟩,⟨(R u121 Z2535 121),Z7219,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3665⟩,⟨⟨Z799,(R (R Z5388 u90 90) u107 107),Z799,Z799⟩,⟨Z1849,(R Z6542 u28 28),Z1849,Z1849⟩,⟨(R (R Z2740 u54 54) u61 61),Z7409,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4623,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5719 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2057,Z6945,Z2057,Z2057⟩,⟨(R u126 Z3202 126),(R Z7688 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4927 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z6080,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u126 Z2390 126),Z7093,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,Z7823,Z3471,Z3471⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5254 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z6372,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2612,(R Z7252 u28 28),Z2612,Z2612⟩,Z3726⟩,⟨⟨(R u65 Z843 65),(R (R Z5532 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z6608,Z1885,Z1885⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7447 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4224,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5594 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1951,Z6710,Z1951,Z1951⟩,⟨(R u121 Z2950 121),Z7518,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z292,(R (R (R Z4790 u76 76) u90 90) u107 107),Z292,Z292⟩,⟨(R u7 Z1146 7),(R (R (R Z5770 u42 42) u106 106) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,(R Z6993 u28 28),Z2194,Z2194⟩,⟨Z3323,(R Z7737 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4992 u42 42) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1497 u94 94),Z6180,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2472,Z7146,Z2472,Z2472⟩,Z3574⟩,⟨⟨(R u7 Z722 7),(R Z5328 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1764 u106 106),Z6440,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,Z7295,Z2666,Z2666⟩,Z3775⟩⟩,⟨⟨⟨Z35,(R Z4407 u117 117),Z35,Z35⟩,⟨(R (R u20 Z992 20) u28 28),Z5625,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1981 7),Z6898,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4844 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5812 u107 107) u117 117),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2264 u42 42),Z7035,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3385,(R Z7758 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z5036,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1614,Z6244,Z1614,Z1614⟩,⟨Z2500,Z7172,Z2500,Z2500⟩,Z3632⟩,⟨⟨Z770,(R (R (R (R Z5373 u42 42) u90 90) u106 106) u107 107),Z770,Z770⟩,⟨Z1820,Z6500,Z1820,Z1820⟩,⟨Z2694,(R Z7357 u28 28),Z2694,Z2694⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4539 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1073 u117 117),(R (R Z5676 u107 107) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2019 71),Z6925,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3119,Z7615,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4870 u76 76) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5942,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2321 u61 61),Z7078,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3441,Z7788,Z3441,Z3441⟩⟩,⟨⟨Z646,Z5227,Z646,Z646⟩,⟨(R Z1656 u94 94),(R Z6310 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2560,Z7225,Z2560,Z2560⟩,Z3675⟩,⟨⟨(R Z806 u76 76),(R Z5397 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u68 Z1854 68),(R Z6554 u28 28),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u126 Z2815 126),Z7419,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4667,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,Z5738,Z1112,Z1112⟩,⟨Z2069,(R Z6961 u28 28),Z2069,Z2069⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7692 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4933 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6108,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2402,Z7103,Z2402,Z2402⟩,⟨Z3512,Z7830,Z3512,Z3512⟩⟩,⟨⟨Z687,(R (R Z5269 u42 42) u106 106),Z687,Z687⟩,⟨(R Z1734 u42 42),Z6384,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2623,(R Z7256 u28 28),Z2623,Z2623⟩,Z3733⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5542 u42 42) u106 106) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z6636,Z1899,Z1899⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7451 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4271 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z5601,Z917,Z917⟩,⟨Z1957,Z6886,Z1957,Z1957⟩,⟨(R u121 Z2955 121),(R Z7526 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,(R Z4813 u76 76),Z296,Z296⟩,⟨(R u71 Z1161 71),(R (R (R Z5779 u42 42) u106 106) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z7002,Z2207,Z2207⟩,⟨Z3333,(R Z7742 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z5013 u42 42) u106 106),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z6194 u28 28),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7153,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3591⟩,⟨⟨(R u71 Z736 71),(R Z5346 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,Z6452,Z1788,Z1788⟩,⟨(R u56 Z2671 56),Z7319,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4431 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1024,Z5633,Z1024,Z1024⟩,⟨(R u7 Z1990 7),Z6904,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7590 u28 28),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4852 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,(R Z5824 u117 117),Z1196,Z1196⟩,⟨Z2285,Z7042,Z2285,Z2285⟩,⟨Z3412,(R Z7762 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z615,(R Z5195 u90 90),Z615,Z615⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6260,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2504,(R Z7192 u28 28),Z2504,Z2504⟩,Z3641⟩,⟨⟨Z779,(R (R (R Z5377 u42 42) u90 90) u106 106),Z779,Z779⟩,⟨Z1826,Z6518,Z1826,Z1826⟩,⟨(R (R Z2714 u84 84) u120 120),Z7383,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z180 68),(R (R Z4563 u42 42) u106 106),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1077,Z5700,Z1077,Z1077⟩,⟨Z2024,Z6931,Z2024,Z2024⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7630,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4876 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),Z6044,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2342,Z7084,Z2342,Z2342⟩,⟨Z3449,Z7798,Z3449,Z3449⟩⟩,⟨⟨Z651,(R Z5238 u107 107),Z651,Z651⟩,⟨(R u1 Z1666 1),Z6332,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2585 u54 54),Z7240,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3691⟩,⟨⟨(R Z810 u76 76),(R Z5406 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u68 Z1859 68),Z6572,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2825,Z7437,Z2825,Z2825⟩,Z3876⟩⟩,⟨⟨⟨Z247,(R (R Z4742 u76 76) u107 107),Z247,Z247⟩,⟨(R Z1124 u94 94),(R (R (R Z5754 u42 42) u106 106) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2078,(R Z6972 u28 28),Z2078,Z2078⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7696 u28 28),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4946 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,Z6124,Z1447,Z1447⟩,⟨(R u63 Z2415 63),Z7117,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3525,Z7844,Z3525,Z3525⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5275 u42 42) u106 106),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1738 u42 42),Z6400,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2644,Z7266,Z2644,Z2644⟩,Z3739⟩,⟨⟨Z859,(R (R (R Z5547 u42 42) u106 106) u117 117),Z859,Z859⟩,⟨(R Z1920 u117 117),Z6652,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2897 56),Z7475,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4307 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5609 u42 42) u106 106),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1966,Z6890,Z1966,Z1966⟩,⟨(R u121 Z2959 121),(R Z7530 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4828 u42 42) u76 76) u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1169 71),(R (R Z5792 u107 107) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2248,Z7016,Z2248,Z2248⟩,⟨Z3372,(R Z7747 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R Z5017 u42 42) u106 106) u117 117),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1582,Z6212,Z1582,Z1582⟩,⟨Z2487,Z7158,Z2487,Z2487⟩,Z3613⟩,⟨⟨(R u71 Z745 71),(R (R Z5354 u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1797,Z6468,Z1797,Z1797⟩,⟨(R u56 Z2677 56),Z7329,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4447,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1046,(R (R Z5653 u42 42) u106 106),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6909,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z7594 u28 28),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4860 u42 42) u76 76) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R Z5853 u117 117),Z1222,Z1222⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z7055,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3420,(R Z7766 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z625,(R Z5201 u90 90),Z625,Z625⟩,⟨Z1640,Z6276,Z1640,Z1640⟩,⟨(R u57 Z2509 57),Z7211,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨Z787,(R (R Z5383 u90 90) u107 107),Z787,Z787⟩,⟨Z1835,Z6532,Z1835,Z1835⟩,⟨(R (R Z2718 u84 84) u120 120),Z7396,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3840⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R Z4576 u42 42) u106 106) u117 117),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1097 u30 30),(R (R Z5711 u42 42) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 Z2042 56),(R Z6936 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3197 126),Z7639,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4884 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1312 u28 28),Z6056,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2377 126),Z7088,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3456,Z7810,Z3456,Z3456⟩⟩,⟨⟨Z657,(R Z5243 u117 117),Z657,Z657⟩,⟨(R u65 Z1694 65),Z6356,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,Z7245,Z2607,Z2607⟩,Z3718⟩,⟨⟨(R u1 Z823 1),Z5514,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1864 68),Z6592,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7443,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,Z3880⟩⟩,⟨⟨⟨Z270,(R Z4771 u76 76),Z270,Z270⟩,⟨Z1129,(R (R (R Z5759 u42 42) u106 106) u107 107),Z1129,Z1129⟩,⟨(R Z2082 u120 120),Z6977,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3306 126),Z7727,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z440,Z4971,Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),Z6136,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7130 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3534,Z7849,Z3534,Z3534⟩⟩,⟨⟨Z705,(R Z5280 u107 107),Z705,Z705⟩,⟨Z1750,(R Z6410 u28 28),Z1750,Z1750⟩,⟨Z2649,Z7278,Z2649,Z2649⟩,Z3756⟩,⟨⟨(R u20 Z875 20),Z5561,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1924,Z6672,Z1924,Z1924⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7484,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,(R Z4105 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4203,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R Z5582 u117 117),Z897,Z897⟩,⟨(R (R Z1945 u46 46) u54 54),Z6698,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z7502 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z289,(R Z4779 u76 76),Z289,Z289⟩,⟨(R u7 Z1141 7),(R (R Z5766 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3320,(R Z7733 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4985,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1490,Z6168,Z1490,Z1490⟩,⟨Z2459,(R Z7136 u28 28),Z2459,Z2459⟩,Z3569⟩,⟨⟨(R u7 Z716 7),Z5301,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u106 106),Z6428,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2663,Z7289,Z2663,Z2663⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4392,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z974 20),(R (R Z5615 u42 42) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1975,Z6895,Z1975,Z1975⟩,⟨(R u121 Z2964 121),Z7561,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4839 u42 42) u76 76) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1177,(R (R Z5803 u107 107) u117 117),Z1177,Z1177⟩,⟨Z2259,Z7024,Z2259,Z2259⟩,⟨Z3380,(R Z7753 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z553,Z5029,Z553,Z553⟩,⟨(R (R Z1604 u91 91) u127 127),Z6232,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2495,Z7168,Z2495,Z2495⟩,Z3618⟩,⟨⟨Z754,(R (R Z5364 u90 90) u107 107),Z754,Z754⟩,⟨(R (R Z1817 u67 67) u107 107),Z6492,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u56 Z2683 56),Z7340,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4523,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1060,(R (R Z5667 u42 42) u106 106),Z1060,Z1060⟩,⟨(R u71 Z2013 71),Z6920,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3116,Z7604,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4866 u42 42) u76 76) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5902,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7069,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3430,Z7780,Z3430,Z3430⟩⟩,⟨⟨Z637,Z5223,Z637,Z637⟩,⟨(R Z1653 u94 94),Z6300,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2541 121),Z7220,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3666⟩,⟨⟨Z800,(R Z5390 u90 90),Z800,Z800⟩,⟨(R u68 Z1851 68),(R Z6548 u28 28),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7412,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4627,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5720 u107 107),Z1103,Z1103⟩,⟨Z2058,(R Z6949 u28 28),Z2058,Z2058⟩,⟨(R u126 Z3204 126),(R Z7689 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4928 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z6092,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R u126 Z2394 126),(R Z7097 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3472,Z7825,Z3472,Z3472⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5258 u42 42) u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z6374,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z7253 u28 28),Z2613,Z2613⟩,Z3727⟩,⟨⟨(R u65 Z845 65),Z5534,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z6622,Z1888,Z1888⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7448 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4227,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R (R Z5598 u42 42) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1952,Z6712,Z1952,Z1952⟩,⟨(R u121 Z2951 121),(R Z7522 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z293,(R (R Z4792 u76 76) u90 90),Z293,Z293⟩,⟨(R u7 Z1148 7),(R (R Z5772 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,(R Z6995 u28 28),Z2196,Z2196⟩,⟨Z3324,(R Z7738 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z5002 u42 42) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1498 u94 94),Z6184,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7147,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3575⟩,⟨⟨(R u7 Z723 7),(R (R Z5331 u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z6444,Z1765,Z1765⟩,⟨(R u56 Z2667 56),(R Z7297 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4408 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z5626,(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R u7 Z1984 7),Z6899,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4845 u76 76) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1191 56),Z5817,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2266 u42 42),Z7036,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3386,(R Z7759 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z5037,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6248,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2501,Z7175,Z2501,Z2501⟩,Z3633⟩,⟨⟨Z771,(R (R (R Z5374 u42 42) u90 90) u106 106),Z771,Z771⟩,⟨Z1821,Z6508,Z1821,Z1821⟩,⟨Z2695,Z7363,Z2695,Z2695⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4555 u42 42) u106 106) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u117 117),Z5693,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2021 71),Z6926,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3120,Z7623,Z3120,Z3120⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4871 u76 76) u107 107),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u57 Z1242 57),Z6032,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2325,Z7080,Z2325,Z2325⟩,⟨Z3443,Z7791,Z3443,Z3443⟩⟩,⟨⟨Z647,(R Z5231 u117 117),Z647,Z647⟩,⟨(R Z1658 u94 94),Z6316,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2576,Z7226,Z2576,Z2576⟩,Z3677⟩,⟨⟨(R Z807 u76 76),(R (R Z5399 u90 90) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1855,(R Z6560 u28 28),Z1855,Z1855⟩,⟨(R u126 Z2816 126),Z7421,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4679 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5741,Z1114,Z1114⟩,⟨Z2071,Z6962,Z2071,Z2071⟩,⟨(R u63 Z3231 63),(R Z7693 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4939 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z6112,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u63 Z2404 63),Z7105,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3515,Z7831,Z3515,Z3515⟩⟩,⟨⟨Z689,(R (R Z5270 u42 42) u106 106),Z689,Z689⟩,⟨Z1735,Z6386,Z1735,Z1735⟩,⟨Z2632,Z7258,Z2632,Z2632⟩,Z3735⟩,⟨⟨(R u65 Z853 65),(R (R Z5543 u42 42) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z6644,Z1902,Z1902⟩,⟨(R u56 Z2884 56),Z7456,(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R (R Z4011 u42 42) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4275 u42 42) u90 90) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 (R u20 Z919 20) 27),Z5602,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1959,Z6887,Z1959,Z1959⟩,⟨(R u121 Z2956 121),(R Z7527 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z297,(R (R (R Z4816 u42 42) u76 76) u106 106),Z297,Z297⟩,⟨(R u71 Z1163 71),(R (R (R Z5784 u42 42) u106 106) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2212 u59 59),Z7003,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3335,(R Z7743 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z515,(R (R Z5014 u42 42) u106 106),Z515,Z515⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z6196 u28 28),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2481,Z7154,Z2481,Z2481⟩,Z3593⟩,⟨⟨(R u71 Z739 71),(R (R Z5348 u90 90) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1789,(R Z6456 u28 28),Z1789,Z1789⟩,⟨(R u56 Z2672 56),Z7321,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4435 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R Z5634 u117 117),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6905,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R Z7591 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),(R Z4853 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1197 56),(R Z5828 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2289 u106 106) u107 107),Z7049,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3413,(R Z7763 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z620,(R Z5196 u90 90),Z620,Z620⟩,⟨Z1637,Z6264,Z1637,Z1637⟩,⟨Z2505,Z7203,Z2505,Z2505⟩,Z3642⟩,⟨⟨Z780,(R (R (R (R Z5378 u42 42) u90 90) u106 106) u117 117),Z780,Z780⟩,⟨Z1829,Z6524,Z1829,Z1829⟩,⟨(R (R Z2715 u84 84) u120 120),Z7390,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3831⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z4567 u42 42) u106 106),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1079,(R (R (R Z5708 u42 42) u106 106) u107 107),Z1079,Z1079⟩,⟨Z2030,Z6933,Z2030,Z2030⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7631,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4877 u76 76),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u121 Z1280 121),Z6046,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2344,(R Z7085 u28 28),Z2344,Z2344⟩,⟨Z3451,Z7799,Z3451,Z3451⟩⟩,⟨⟨Z652,Z5239,Z652,Z652⟩,⟨(R u1 Z1672 1),Z6340,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2586 u54 54),Z7241,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3692⟩,⟨⟨Z811,(R (R Z5511 u42 42) u106 106),Z811,Z811⟩,⟨(R u68 Z1860 68),Z6576,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 Z2826 56),Z7439,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3877⟩⟩,⟨⟨⟨Z267,(R Z4745 u76 76),Z267,Z267⟩,⟨(R Z1126 u94 94),(R (R (R Z5755 u42 42) u106 106) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2079 u120 120),Z6973,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7699,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4947 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1459,Z6126,Z1459,Z1459⟩,⟨Z2423,Z7124,Z2423,Z2423⟩,⟨Z3527,Z7845,Z3527,Z3527⟩⟩,⟨⟨(R Z702 u94 94),(R Z5277 u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1739,Z6404,Z1739,Z1739⟩,⟨Z2645,Z7267,Z2645,Z2645⟩,Z3752⟩,⟨⟨Z864,(R (R Z5549 u42 42) u106 106),Z864,Z864⟩,⟨(R Z1921 u117 117),Z6656,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z7481,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,(R (R Z4083 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4371,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5610 u42 42) u106 106),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1971,(R Z6891 u28 28),Z1971,Z1971⟩,⟨(R u121 Z2960 121),Z7535,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4829 u76 76) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R Z5796 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2249,Z7019,Z2249,Z2249⟩,⟨Z3373,(R Z7749 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R Z5019 u42 42) u106 106),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R Z1600 u91 91),Z6216,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2488,Z7159,Z2488,Z2488⟩,Z3614⟩,⟨⟨(R u71 Z746 71),(R Z5355 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6472,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u56 Z2678 56),Z7331,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4455 u117 117),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1047,(R (R (R Z5663 u42 42) u106 106) u107 107),Z1047,Z1047⟩,⟨(R u7 Z1997 7),Z6911,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3102,(R Z7595 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4861 u42 42) u76 76) u106 106),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1229 u84 84),Z5855,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,(R Z7058 u28 28),Z2295,Z2295⟩,⟨Z3422,(R Z7767 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z628,(R Z5202 u90 90),Z628,Z628⟩,⟨Z1642,Z6284,Z1642,Z1642⟩,⟨(R u57 Z2512 57),Z7213,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩,⟨⟨Z788,(R (R Z5384 u90 90) u107 107),Z788,Z788⟩,⟨Z1846,(R Z6533 u28 28),Z1846,Z1846⟩,⟨Z2731,Z7398,Z2731,Z2731⟩,Z3854⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R Z4583 u42 42) u106 106),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5712 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u56 Z2044 56),Z6939,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3198 126),(R Z7643 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4889 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6060,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),Z7090,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,Z7813,Z3458,Z3458⟩⟩,⟨⟨Z663,Z5245,Z663,Z663⟩,⟨(R u65 Z1698 65),(R Z6362 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z7248 u28 28),Z2608,Z2608⟩,Z3719⟩,⟨⟨(R u1 Z828 1),Z5515,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1865,Z6596,Z1865,Z1865⟩,⟨(R u63 Z2836 63),(R Z7444 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3881⟩⟩,⟨⟨⟨Z271,(R Z4772 u76 76),Z271,Z271⟩,⟨(R u7 Z1132 7),(R (R Z5761 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6978,Z2083,Z2083⟩,⟨(R (R Z3315 u120 120) u127 127),Z7728,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z452,(R Z4975 u117 117),Z452,Z452⟩,⟨(R (R Z1471 u30 30) u61 61),Z6150,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2451 u127 127),(R Z7131 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3563,Z7850,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5281 u107 107) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1751,(R Z6412 u28 28),Z1751,Z1751⟩,⟨Z2658,Z7279,Z2658,Z2658⟩,Z3757⟩,⟨⟨(R u20 Z877 20),(R Z5562 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1925,Z6680,Z1925,Z1925⟩,⟨(R u57 Z2935 57),Z7486,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4107 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28800 ok28800)
