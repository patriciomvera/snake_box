import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s39656 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 828747003763834900) (lf 90117)) (node (lf 94569074278532) (lf 136352327729216) (lf 94569074278532) (lf 94569074278532)) (node (lf 15772377291) (lf 1053947873035206720) (lf 15772377291) (lf 15772377291)) (node (lf 2023669) (lf 1130511269615927332) (lf 2023669) (lf 2023669))) (node (node (lf 95118293082253) (lf 900819990092513334) (lf 7453232287984164061210) (lf 95118293082253)) (node (lf 12819243183) (lf 7379562415175108132908) (lf 12819243183) (lf 12819243183)) (node (lf 5973401683) (lf 8634103167064992415834) (lf 5973401683) (lf 5973401683)) (node (lf 210014640652350) (lf 1130511271360757822) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 152837887811602) (lf 7379472334386467536924) (lf 7969849215037097885734) (lf 152837887811602)) (node (lf 12953526455) (lf 1116998268757737524) (lf 12953526455) (lf 12953526455)) (node (lf 123160269373598) (lf 1103475376589717516) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195173) (lf 882787994900283400) (lf 3195173) (lf 3195173))) (node (node (lf 846764701413228692) (lf 1008926173768138780) (lf 882809985938522174) (lf 846764701413228692)) (node (lf 55531042054213) (lf 9150566945342316298294) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 1130511268676403222) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 1044957166320730120) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204359) (lf 1053928081825431563) (lf 7969759133148945661972) (lf 1204359)) (node (lf 1035927981531652230) (lf 14630469718) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 778319) (lf 1008922878185996360) (lf 778319) (lf 778319)) (node (lf 2007157) (lf 138001058676774) (lf 2007157) (lf 2007157))) (node (node (lf 1695883) (lf 1026926277485690944) (lf 8191264180520473935898) (lf 1695883)) (node (lf 106114751766673) (lf 1008922876306948140) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709622493385) (lf 137998104625160) (lf 123709622493385) (lf 123709622493385)) (node (lf 3449251) (lf 1130525565817438282) (lf 3449251) (lf 3449251))) (node (node (lf 14563942549) (lf 1035913683047710748) (lf 101166478917674) (lf 14563942549)) (node (lf 105565801250972) (lf 136347495612468) (lf 105565801250972) (lf 105565801250972)) (node (lf 6913024035) (lf 1103509461450686476) (lf 6913024035) (lf 6913024035)) (node (lf 3440941) (lf 972865486348091400) (lf 3440941) (lf 3440941))) (node (node (lf 158333969637404) (lf 11543429164) (lf 972888576092667978) (lf 158333969637404)) (node (lf 5839069251) (lf 954873077803057210) (lf 5839069251) (lf 5839069251)) (node (lf 61030211084363) (lf 1130494776270176282) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342685) (lf 8781316788803793485836) (lf 3342685) (lf 3342685)))) (node (node (node (lf 2483134469) (lf 14630469643) (lf 693636811356061718) (lf 2483134469)) (node (lf 1053937981793255562) (lf 136354743648356) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107619411) (lf 9150611991234194735176) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 138001058709546) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 15033090059) (lf 7969903254934091546656) (lf 1812127763)) (node (lf 1387172460461703188) (lf 1117015864433901612) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909905995) (lf 134701985955848) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 666609712007053320) (lf 3162383) (lf 3162383))) (node (node (lf 10404369013426299748362) (lf 123155771768860) (lf 972878686393663536) (lf 10404369013426299748362)) (node (lf 35738356162593) (lf 1026920777309962294) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930430971973) (lf 138001058529300) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408183) (lf 972870983906312200) (lf 3408183) (lf 3408183))) (node (node (lf 12953329809) (lf 15435874356) (lf 12953329809) (lf 12953329809)) (node (lf 7047028805) (lf 128649974693946) (lf 7047028805) (lf 7047028805)) (node (lf 1126030764498763978) (lf 1130534358689366042) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3539307) (lf 7453205258689818394636) (lf 3539307) (lf 3539307)))) (node (node (node (lf 17717329929) (lf 94561892663307) (lf 1071957876451164182) (lf 17717329929)) (node (lf 103915728511147) (lf 7379517379178834346028) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933972254741) (lf 8634103163766457532500) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521933528) (lf 1103503966308384816) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 46731190509573) (lf 100066027552796) (lf 909817290051633188) (lf 46731190509573)) (node (lf 105015777091751) (lf 105557411708980) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126020317460381850) (lf 134705744510984) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195163) (lf 101165002031112) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 8043681221830785957916) (lf 1071961177267748926) (lf 18143888187405)) (node (lf 869299194036617376) (lf 9150485880549023481910) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7449944167) (lf 1103466581167652886) (lf 7449944167) (lf 7449944167)) (node (lf 3440961) (lf 972881979022753800) (lf 3440961) (lf 3440961))) (node (node (lf 11476983971) (lf 14227767354) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906181) (lf 900825484362317888) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911055) (lf 134700912476192) (lf 16040911055) (lf 16040911055)) (node (lf 3506553) (lf 7453340366678639755276) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 155659) (lf 105562176487435) (lf 6125039689778361270292) (lf 155659)) (node (lf 125355869642884) (lf 15034024008) (lf 125355869642884) (lf 125355869642884)) (node (lf 1654980) (lf 8486484164185122619456) (lf 1654980) (lf 1654980)) (node (lf 2007219) (lf 134701180911652) (lf 2007219) (lf 2007219))) (node (node (lf 10537246853) (lf 5771837451) (lf 7969786158045244817434) (lf 10537246853)) (node (lf 16040452267) (lf 1008911881190506540) (lf 16040452267) (lf 16040452267)) (node (lf 5973401623) (lf 1053967672163516516) (lf 5973401623) (lf 5973401623)) (node (lf 3162371) (lf 134702925742142) (lf 3162371) (lf 3162371))) (node (node (lf 10671546515) (lf 1008900885000323100) (lf 909818389563260966) (lf 10671546515)) (node (lf 136352328261814) (lf 1026930672914726964) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025179297) (lf 138001058463756) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211559) (lf 1044917583901540360) (lf 3211559) (lf 3211559))) (node (node (lf 10805829787) (lf 1026943870812586012) (lf 8781560010671462629438) (lf 10805829787)) (node (lf 15369543875) (lf 1117015865104990262) (lf 15369543875) (lf 15369543875)) (node (lf 66527500738633) (lf 137998776270870) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342673) (lf 6051198665889813790732) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335435) (lf 425995) (lf 101165002522644) (lf 1335435)) (node (lf 58827831861283) (lf 15704342614) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 123158724788296) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 1103492970520854566) (lf 958517) (lf 958517))) (node (node (lf 1433759) (lf 109960223178824) (lf 7453232291282698944544) (lf 1433759)) (node (lf 864788446912544912) (lf 9150539918246993887276) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564368585) (lf 134700240912392) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 134704670638160) (lf 3178761) (lf 3178761))) (node (node (lf 118757994446996) (lf 7822239228152575868956) (lf 7453340383171314171946) (lf 118757994446996)) (node (lf 4362592311) (lf 1117012562409111604) (lf 4362592311) (lf 4362592311)) (node (lf 15369789603) (lf 1130485979774369812) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 909817289648668680) (lf 3211569) (lf 3211569))) (node (node (lf 10805829789) (lf 126455380754476) (lf 999917870841004112) (lf 10805829789)) (node (lf 6912925769) (lf 1026930672914726970) (lf 6912925769) (lf 6912925769)) (node (lf 59930564976683) (lf 134702523695130) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342687) (lf 8781325796003048243212) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630814725) (lf 15301640203) (lf 738672807629848598) (lf 4630814725)) (node (lf 59926672416811) (lf 819749693805723692) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698586323) (lf 981901273039814740) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 134701583564842) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 123159932780555) (lf 7453232293481722200100) (lf 10403094675)) (node (lf 34638307680295) (lf 8634112148975479734316) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765570287955625001034) (lf 134702925594632) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293455) (lf 765688905285599240) (lf 3293455) (lf 3293455))) (node (node (lf 120407194820755) (lf 1116978477548388380) (lf 909823887121399856) (lf 120407194820755)) (node (lf 106115691421881) (lf 7379562420672666271798) (lf 106115691421881) (lf 106115691421881)) (node (lf 107598678076773038304280644) (lf 1130511268542185492) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391803) (lf 972874282441244680) (lf 3391803) (lf 3391803))) (node (node (lf 8265006124671624773776) (lf 105565330604086) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436416009) (lf 1035947767908483130) (lf 5436416009) (lf 5436416009)) (node (lf 7315742821) (lf 1103475377931894816) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 7969732107153134878732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 352267) (lf 123156846141484) (lf 882787995705966614) (lf 352267)) (node (lf 103915460059277) (lf 8412535047308448284716) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974708232082422267924) (lf 1053962166686400598) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056427) (lf 134703329247300) (lf 2056427) (lf 2056427))) (node (node (lf 10182981046450943836164) (lf 116558702215196) (lf 8560262117887677497380) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 119852807700532) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 1103463281961631756) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 81369229328392) (lf 3375389) (lf 3375389))) (node (node (lf 10478164980977407000588) (lf 9150485866255372320796) (lf 972888582535184458) (lf 10478164980977407000588)) (node (lf 5033730115) (lf 8412670160794827784246) (lf 5033730115) (lf 5033730115)) (node (lf 7449927719) (lf 1103472078725873686) (lf 7449927719) (lf 7449927719)) (node (lf 3227973) (lf 999906875724562440) (lf 3227973) (lf 3227973))) (node (node (lf 15235113123) (lf 15301640250) (lf 15235113123) (lf 15235113123)) (node (lf 15571026121) (lf 8633977051981774651456) (lf 15571026121) (lf 15571026121)) (node (lf 1949928) (lf 1103509462792863776) (lf 1949928) (lf 1949928)) (node (lf 3375485) (lf 8191264172823892541452) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548883) (lf 85765799510027) (lf 6125057704176870785044) (lf 548883)) (node (lf 161635054706722) (lf 136352864600136) (lf 161635054706722) (lf 161635054706722)) (node (lf 1695823) (lf 1035951072483262528) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 1130525563267301412) (lf 2023603) (lf 2023603))) (node (node (lf 18120032266) (lf 15033524282) (lf 972878684917268506) (lf 18120032266)) (node (lf 1450033) (lf 9150449846254446313516) (lf 1450033) (lf 1450033)) (node (lf 65427317907479) (lf 9150639028225121796196) (lf 65427317907479) (lf 65427317907479)) (node (lf 3252619) (lf 1130534361105285182) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 819740897712701468) (lf 8781559997477323096102) (lf 819742003734659206)) (node (lf 32439015923739) (lf 123159530078260) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709958062240) (lf 1130511268005314572) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326247) (lf 909811792090447880) (lf 3326247) (lf 3326247))) (node (node (lf 10671579287) (lf 8634103132980131954716) (lf 8560262132181328658494) (lf 10671579287)) (node (lf 13490495621) (lf 900825483422728250) (lf 13490495621) (lf 13490495621)) (node (lf 16712016103) (lf 1103509462121775126) (lf 16712016103) (lf 16712016103)) (node (lf 3490133) (lf 828743704692031500) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 12886007872) (lf 882786896194338836) (lf 1597603)) (node (lf 10994736881380117200906) (lf 128657491050586) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 184723389923400) (lf 1008926176720928840) (lf 184723389923400) (lf 184723389923400)) (node (lf 2023543) (lf 1103500667102363686) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 1117002666804314123) (lf 855785095008075808) (lf 10805715085)) (node (lf 3557187603) (lf 1008926174841880620) (lf 3557187603) (lf 3557187603)) (node (lf 16711950553) (lf 134700912082952) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 134705744511056) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 8412535038512355262492) (lf 8781559999676346351658) (lf 1269787)) (node (lf 106115691372703) (lf 1117018059967332404) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442819) (lf 1103472078591655956) (lf 15772442819) (lf 15772442819)) (node (lf 3326257) (lf 855775192826560520) (lf 3326257) (lf 3326257))) (node (node (lf 15100813471) (lf 475188) (lf 8560289168072744091736) (lf 15100813471)) (node (lf 1468220762757857346) (lf 981901273039798330) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 58830516477995) (lf 1103489671180615706) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424613) (lf 7010456379322219577356) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074183301) (lf 15436177510) (lf 765694405394120726) (lf 11074183301)) (node (lf 26941055082509) (lf 94563771777068) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1053958868151484500) (lf 14698569875) (lf 14698569875)) (node (lf 66528440295513) (lf 1130525563669954602) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161207443) (lf 128657893703691) (lf 855785095276511268) (lf 14161207443)) (node (lf 65425170161703) (lf 900819985864507444) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765570287405265141786) (lf 134703730999304) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227925) (lf 76971182751752) (lf 3227925) (lf 3227925))) (node (node (lf 981870491076804746) (lf 8043645193033766928412) (lf 8560262124484747264048) (lf 981870491076804746)) (node (lf 106115691389089) (lf 1008911881861595190) (lf 106115691389089) (lf 106115691389089)) (node (lf 107598678076773038304034852) (lf 137998642053140) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522875) (lf 12348686344) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 119858981978166) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 126458870415418) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 138001058627616) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 7969759128750899150860) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1400971) (lf 105557411659787) (lf 8560262110191096102934) (lf 1400971)) (node (lf 103915460010125) (lf 900814488306401324) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307530389) (lf 136354475212886) (lf 119311307530389) (lf 119311307530389)) (node (lf 208914994790492) (lf 16443179088) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10537312389) (lf 125354795368476) (lf 7453277330577507614758) (lf 10537312389)) (node (lf 135802505322663) (lf 900825483422728244) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376087639) (lf 1103466580496564236) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 1071938082556772360) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638235) (lf 8486457122796149047324) (lf 127555697705040) (lf 103914654638235)) (node (lf 14161584323) (lf 981884780365398070) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 1103475377260806166) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260743) (lf 999910174259494920) (lf 3260743) (lf 3260743))) (node (node (lf 29140078338053) (lf 109964048269376) (lf 29140078338053) (lf 29140078338053)) (node (lf 12175256455500754599946) (lf 1008922877649125440) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1900720) (lf 1103475378200330276) (lf 1900720) (lf 1900720)) (node (lf 3473789) (lf 8191327223218675843084) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 85771235803164) (lf 7453232284685629177876) (lf 1138821)) (node (lf 127005875364007) (lf 125358553464916) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 8634112159970596012096) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 1103475378334548006) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 136347495383051) (lf 7969849208440028119066) (lf 1433745)) (node (lf 20401618993) (lf 8412616112101741101100) (lf 20401618993) (lf 20401618993)) (node (lf 48934106603593) (lf 138002266234954) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 1130525565414785092) (lf 3318163) (lf 3318163))) (node (node (lf 12416458903) (lf 954848888547082268) (lf 7453277332776530870314) (lf 12416458903)) (node (lf 1414162721943142426) (lf 119852807929908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 137998105182220) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 101165807435784) (lf 3260715) (lf 3260715))) (node (node (lf 14966579351) (lf 11543199788) (lf 999906875724660804) (lf 14966579351)) (node (lf 15369543813) (lf 123158187737146) (lf 15369543813) (lf 15369543813)) (node (lf 136904835899593) (lf 1103469879971020826) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391835) (lf 666609716033650700) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 13422362635) (lf 972858889278717972) (lf 1409359877)) (node (lf 783720904639398026) (lf 15705309290) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 1026943873765376072) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1130534359494672422) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1035944471588290644) (lf 7969849211738563002400) (lf 1204243)) (node (lf 12282388627) (lf 9150566939844758159404) (lf 12282388627) (lf 12282388627)) (node (lf 52233044189267) (lf 134701314785288) (lf 52233044189267) (lf 52233044189267)) (node (lf 3244301) (lf 1103503968992739416) (lf 3244301) (lf 3244301))) (node (node (lf 50031738707987) (lf 864776894657544220) (lf 8781623050071129653290) (lf 50031738707987)) (node (lf 105565935485086) (lf 954863182198292534) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139264581) (lf 1103475377126588436) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473717) (lf 972868784883023880) (lf 3473717) (lf 3473717))) (node (node (lf 15100813469) (lf 704564) (lf 15100813469) (lf 15100813469)) (node (lf 1468229559387799618) (lf 1053958868151468090) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 13355929156955920744490) (lf 137999044706330) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457383) (lf 8781343810401557757964) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 16643981323) (lf 909828289865531414) (lf 1368199)) (node (lf 11068532859376786292748) (lf 1035922479140732972) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51132995625029) (lf 1026943874570682452) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988130267224) (lf 1103492971191943216) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1220629) (lf 1117019160485757030) (lf 972878685588357156) (lf 1220629)) (node (lf 11437512784544503578646) (lf 123157516566580) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 134704670638088) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 693635708220506120) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 8633941003393546321948) (lf 104465953325118) (lf 18143888236557)) (node (lf 106115288670369) (lf 7822320307239519846454) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099005867797004452) (lf 1103509461987557396) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3309887) (lf 130854232637448) (lf 3309887) (lf 3309887))) (node (node (lf 11208532131) (lf 128655075131446) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 1053968763756265530) (lf 57730333810761) (lf 57730333810761)) (node (lf 1648378493627318350) (lf 1130511269347491872) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3408249) (lf 909828289194442764) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1206980094170578948) (lf 125351036878859) (lf 828750302701420570) (lf 1206980094170578948)) (node (lf 846771849111306380) (lf 1026915279751823404) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098997070630109332) (lf 1026943874973335642) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986864191) (lf 138003608961118) (lf 7986864191) (lf 7986864191))) (node (node (lf 954848892909928580) (lf 774704901304713244) (lf 972878685722574886) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 123158187737140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195727) (lf 1103472078054785036) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 747680004065902600) (lf 3244321) (lf 3244321))) (node (node (lf 88521223348365) (lf 1026906483659030556) (lf 1071975470918910040) (lf 88521223348365)) (node (lf 1613893) (lf 1116992771199778870) (lf 1613893) (lf 1613893)) (node (lf 1071984270166999206) (lf 138001058545686) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3195211) (lf 127550328799240) (lf 3195211) (lf 3195211))) (node (node (lf 10773348923200854310916) (lf 15033958464) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698537163) (lf 9150539929242110165056) (lf 14698537163) (lf 14698537163)) (node (lf 811091) (lf 138001058660388) (lf 811091) (lf 811091)) (node (lf 3383707) (lf 7453160227091591118868) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 7453178241490100633620) (lf 155653)) (node (lf 125355869642914) (lf 116561655005256) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314768067) (lf 1116998268757917760) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056437) (lf 909817292534661156) (lf 2056437) (lf 2056437))) (node (node (lf 10537279629) (lf 105557411708939) (lf 7453250302382673575962) (lf 10537279629)) (node (lf 16040468655) (lf 7822284272944942678060) (lf 16040468655) (lf 16040468655)) (node (lf 48934106587159) (lf 8634112174264247173210) (lf 48934106587159) (lf 48934106587159)) (node (lf 210014640521278) (lf 909831586185822270) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1252047979033059346) (lf 7822194192156302082076) (lf 7453367402570055188518) (lf 1252047979033059346)) (node (lf 136902151184567) (lf 954873077803057204) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008928926708908190) (lf 1130496974353940492) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227941) (lf 909809593067159560) (lf 3227941) (lf 3227941))) (node (node (lf 846764701413228684) (lf 8412697168098940895260) (lf 7969876249829001691198) (lf 846764701413228684)) (node (lf 55531042021381) (lf 1026943872557416502) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500755045) (lf 1103492969447112726) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211601) (lf 5534689831825006821388) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335431) (lf 1116978477548142603) (lf 7453277320681902964756) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1835094) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 909391) (lf 8412670170690432434248) (lf 909391) (lf 909391)) (node (lf 991349) (lf 1130507971215212582) (lf 991349) (lf 991349))) (node (node (lf 1302663) (lf 1035933476740448320) (lf 972862187813601306) (lf 1302663)) (node (lf 12953460909) (lf 8412670155297269645356) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930389) (lf 81371712356360) (lf 136904298930389) (lf 136904298930389)) (node (lf 3514795) (lf 1103509465611436106) (lf 3514795) (lf 3514795))) (node (node (lf 14564139157) (lf 1116978477548339228) (lf 972878685991010346) (lf 14564139157)) (node (lf 1564735) (lf 123159932780596) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 1103512759985618956) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 1044923081459761160) (lf 3457325) (lf 3457325))) (node (node (lf 19327623196) (lf 119858310889516) (lf 1044946171204337738) (lf 19327623196)) (node (lf 6912811075) (lf 109956934729786) (lf 6912811075) (lf 6912811075)) (node (lf 61030211084331) (lf 1103475377529241626) (lf 61030211084331) (lf 61030211084331)) (node (lf 3244383) (lf 7010438364923710062604) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630618117) (lf 1835143) (lf 7453205264187376533526) (lf 4630618117)) (node (lf 1417261) (lf 128658296356966) (lf 1417261) (lf 1417261)) (node (lf 5839151171) (lf 8634112164368642523208) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 1130507971483648042) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570224147) (lf 126452897726550) (lf 8191264183819008819232) (lf 5570224147)) (node (lf 11363716796102272647188) (lf 8486529189186280128556) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909905947) (lf 138000520839176) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 675616911396012040) (lf 3211535) (lf 3211535))) (node (node (lf 87421711769747) (lf 1026906483658801180) (lf 7453340386469849055280) (lf 87421711769747)) (node (lf 175926223028272) (lf 1035927976698921014) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930430971941) (lf 1103486372243030036) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424567) (lf 882802288551657480) (lf 3424567) (lf 3424567))) (node (node (lf 15100813457) (lf 15704342580) (lf 15100813457) (lf 15100813457)) (node (lf 4899512329) (lf 136347495612474) (lf 4899512329) (lf 4899512329)) (node (lf 1126030764498763946) (lf 1103472079396962336) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3342701) (lf 7969714092754625363980) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1138699) (lf 864785690750451723) (lf 7453340372176197894166) (lf 1138699)) (node (lf 97318390292621) (lf 7822239236948668891180) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132995510293) (lf 9150639019429028773972) (lf 51132995510293) (lf 51132995510293)) (node (lf 1121531563521933496) (lf 1130525564072607792) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 46732801187861) (lf 10469457948) (lf 7969903257133114802212) (lf 46732801187861)) (node (lf 105015777091735) (lf 109955995090996) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956382669815962) (lf 138004279394312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 855765297221763080) (lf 3244315) (lf 3244315))) (node (node (lf 51129505521685) (lf 1008916278163341340) (lf 107764488208452) (lf 51129505521685)) (node (lf 869298094524989600) (lf 954863182332723254) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61029942616103) (lf 1130488178931875862) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 1044939574134423560) (lf 3522881) (lf 3522881))) (node (node (lf 12013854883) (lf 704570) (lf 12013854883) (lf 12013854883)) (node (lf 127557845983428) (lf 8043681241621995257920) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040911023) (lf 137999447359520) (lf 16040911023) (lf 16040911023)) (node (lf 3539321) (lf 8191210129628363997196) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286731) (lf 9060401163) (lf 828750302298767380) (lf 286731)) (node (lf 1368103) (lf 125357748158536) (lf 1368103) (lf 1368103)) (node (lf 1654924) (lf 8634058116775067467840) (lf 1654924) (lf 1654924)) (node (lf 2056439) (lf 137999715794980) (lf 2056439) (lf 2056439))) (node (node (lf 11610988677) (lf 119852807700491) (lf 855785094605422618) (lf 11610988677)) (node (lf 12819226791) (lf 8412580083304722071596) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470487) (lf 1117018066946818148) (lf 52232641470487) (lf 52232641470487)) (node (lf 3187075) (lf 138001460625470) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 8412490002516081475612) (lf 7969903258232626429990) (lf 12282159251)) (node (lf 34638576115755) (lf 1117002666804314164) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101313240) (lf 1103486371706159116) (lf 15101313240) (lf 15101313240)) (node (lf 3227943) (lf 720660604922314760) (lf 3227943) (lf 3227943))) (node (node (lf 10805829783) (lf 1035951070067343388) (lf 972881979022901310) (lf 10805829783)) (node (lf 125908377182403) (lf 8486529194683838267446) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257893) (lf 1103500666028621846) (lf 15638257893) (lf 15638257893)) (node (lf 3375445) (lf 6124985642184786214924) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597579) (lf 12214255627) (lf 972878684514615316) (lf 1597579)) (node (lf 10994520700901422022666) (lf 16643981398) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16040845519) (lf 1026930672914841672) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 1130514568285077542) (lf 2040053) (lf 2040053))) (node (node (lf 1695903) (lf 981894678989979720) (lf 7453250305681208459296) (lf 1695903)) (node (lf 1466419) (lf 123156845740076) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 137998775795720) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 138003205521488) (lf 3211529) (lf 3211529))) (node (node (lf 118759605059732) (lf 819740899860201500) (lf 7969849217236121141290) (lf 118759605059732)) (node (lf 4228341815) (lf 125359358771252) (lf 4228341815) (lf 4228341815)) (node (lf 15772475619) (lf 1103466581033435156) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 90165322481672) (lf 3244337) (lf 3244337))) (node (node (lf 106113677910173) (lf 128654404042796) (lf 1044953867785797712) (lf 106113677910173)) (node (lf 5839118403) (lf 1053952271081603130) (lf 5839118403) (lf 5839118403)) (node (lf 61030076801099) (lf 138001058578458) (lf 61030076801099) (lf 61030076801099)) (node (lf 3514795) (lf 6051225687487578062860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 15301959780) (lf 7453232285785140805654) (lf 10000375941)) (node (lf 24741897609229) (lf 94561892728876) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 123159530094676) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 138000118448170) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 1035947770123173978) (lf 7453250307880231714852) (lf 12013707411)) (node (lf 34638307680279) (lf 9150638997438796218412) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765570287955625000986) (lf 138001460477960) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326223) (lf 101164465094664) (lf 3326223) (lf 3326223))) (node (node (lf 711654513434574986) (lf 7379562406379015110684) (lf 7969903263730184568880) (lf 711654513434574986)) (node (lf 106115691421873) (lf 7822284278442500816950) (lf 106115691421873) (lf 106115691421873)) (node (lf 107598678076773038304280612) (lf 1103492969312894996) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440955) (lf 104465953177608) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 109963377180726) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 1053962166686400570) (lf 7047159881) (lf 7047159881)) (node (lf 7315742765) (lf 1130496975696117792) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 7453232280287582666764) (lf 3359091) (lf 3359091)))) (node (node (node (lf 614411) (lf 123156845395979) (lf 909809593470238742) (lf 614411)) (node (lf 103915728511141) (lf 8633895976193365557292) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726246480931749908) (lf 125359358771286) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056411) (lf 111063023394890) (lf 2056411) (lf 2056411))) (node (node (lf 10537312403) (lf 10469687324) (lf 8781623046772594769956) (lf 10537312403)) (node (lf 135802102669463) (lf 15032860724) (lf 135802102669463) (lf 135802102669463)) (node (lf 1567303803656110108) (lf 1130484879725854732) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3391773) (lf 972858889278226440) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875768844) (lf 954848888681562140) (lf 999910180299456586) (lf 10478164982626875768844)) (node (lf 614467) (lf 8486457137089800208438) (lf 614467) (lf 614467)) (node (lf 108203214782563847118798886) (lf 1130493676490096662) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 1044942872669356040) (lf 3162439) (lf 3162439))) (node (node (lf 8338730055520019054755) (lf 15435874362) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 9150485886046581620800) (lf 1663051) (lf 1663051)) (node (lf 15973810352) (lf 1130534359092019232) (lf 15973810352) (lf 15973810352)) (node (lf 3391869) (lf 8560199054298754662412) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548899) (lf 864776894657298443) (lf 7453223277486374420500) (lf 548899)) (node (lf 161635054829607) (lf 14227783764) (lf 161635054829607) (lf 161635054829607)) (node (lf 5436465227) (lf 1053965470992777280) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 1103509463061299236) (lf 2056419) (lf 2056419))) (node (node (lf 1187979) (lf 125351036928011) (lf 999900282681540634) (lf 1187979)) (node (lf 167130062790700) (lf 7822320301741961707564) (lf 167130062790700) (lf 167130062790700)) (node (lf 7986667543) (lf 137999045009434) (lf 7986667543) (lf 7986667543)) (node (lf 3260675) (lf 134703328395332) (lf 3260675) (lf 3260675))) (node (node (lf 10805764245) (lf 85765799706652) (lf 972868784883367974) (lf 10805764245)) (node (lf 1414164371814629418) (lf 1026937269984591924) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101264032) (lf 1103492968776024076) (lf 15101264032) (lf 15101264032)) (node (lf 3162411) (lf 84667764260872) (lf 3162411) (lf 3162411))) (node (node (lf 12819095707) (lf 9150638988642703196188) (lf 909834882237677636) (lf 12819095707)) (node (lf 125908377215173) (lf 954868679756480570) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257865) (lf 1130531059885998102) (lf 15638257865) (lf 15638257865)) (node (lf 3539285) (lf 7010429357724455305228) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 12885426187) (lf 909808493958610964) (lf 7158066364012550996100)) (node (lf 96218878664867) (lf 136354072559706) (lf 96218878664867) (lf 96218878664867)) (node (lf 22549241934) (lf 8412697192288196706376) (lf 22549241934) (lf 22549241934)) (node (lf 991351) (lf 1130525563401519142) (lf 991351) (lf 991351))) (node (node (lf 11879456909) (lf 116557292945492) (lf 909828290536620064) (lf 11879456909)) (node (lf 3959873587) (lf 8412697176895033917484) (lf 3959873587) (lf 3959873587)) (node (lf 16711885001) (lf 137999446966280) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 138004279394384) (lf 3326217) (lf 3326217))) (node (node (lf 32437539397651) (lf 8486322014807327686684) (lf 972870983906623530) (lf 32437539397651)) (node (lf 864796144030826654) (lf 1117019159478976564) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15772442787) (lf 1130493676355878932) (lf 15772442787) (lf 15772442787)) (node (lf 3375413) (lf 882796790993436680) (lf 3375413) (lf 3375413))) (node (node (lf 123708011454623) (lf 12885426228) (lf 8781650096957661364312) (lf 123708011454623)) (node (lf 1468229558850879554) (lf 123159530078266) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 13355938164705535475786) (lf 1130511268944838682) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3457381) (lf 7453178237092054122508) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 15704342539) (lf 7453277321781414592534) (lf 13221666949)) (node (lf 59926672416805) (lf 981879282806980652) (lf 59926672416805) (lf 59926672416805)) (node (lf 981901281160872082) (lf 1117009263874195540) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 13872496543863466164312) (lf 1103509463463952426) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013756563) (lf 136354475212811) (lf 882806693040783396) (lf 12013756563)) (node (lf 65425170161687) (lf 954863182198259764) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610245066955) (lf 138002265882632) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 972854491231649800) (lf 3162391) (lf 3162391))) (node (node (lf 981871590588432522) (lf 1008911880116764700) (lf 8781623053369664536624) (lf 981871590588432522)) (node (lf 106115691323553) (lf 8412580088802280210486) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474425541) (lf 1103500665894404116) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162431) (lf 118759604551688) (lf 3162431) (lf 3162431))) (node (node (lf 3422871587) (lf 15033876534) (lf 3422871587) (lf 3422871587)) (node (lf 44535120437257) (lf 128657893703738) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960551) (lf 1103486373048336416) (lf 7449960551) (lf 7449960551)) (node (lf 3539315) (lf 7453277316283856453644) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1663115) (lf 116553870114827) (lf 8781623039076013375510) (lf 1663115)) (node (lf 846773498580123812) (lf 954857684640153644) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 117112149942421) (lf 1035953265466703958) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056381) (lf 16845832272) (lf 2056381) (lf 2056381))) (node (node (lf 14295474325) (lf 126454307012636) (lf 855785095410728998) (lf 14295474325)) (node (lf 135801968320663) (lf 954868679756480564) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376087631) (lf 1130488178260787212) (lf 6376087631) (lf 6376087631)) (node (lf 3522845) (lf 693636807732150280) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 9150539909450900865052) (lf 130854232637520) (lf 86322065875085)) (node (lf 15235326147) (lf 123157516828726) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 1130496975025029142) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293511) (lf 1071967769371164680) (lf 3293511) (lf 3293511))) (node (node (lf 55528894341157) (lf 116561118134336) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328513094792527882) (lf 8412670166292385923136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 1130496975964553252) (lf 974947) (lf 974947)) (node (lf 3506557) (lf 8560262104693537964044) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 981870486713761803) (lf 747678907372978196) (lf 1204357)) (node (lf 819750800901554310) (lf 126458065109076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 647243) (lf 9150620994035402981440) (lf 647243) (lf 647243)) (node (lf 1859763) (lf 1130496976098770982) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 900825487650652224) (lf 8191210137324945391642) (lf 1695889)) (node (lf 106114751783085) (lf 8486403088396713525292) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882133) (lf 16845283408) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326211) (lf 1130534361507938372) (lf 3326211) (lf 3326211))) (node (node (lf 14563942551) (lf 85767678754844) (lf 7969786166841337839658) (lf 14563942551)) (node (lf 12953559213) (lf 15033090100) (lf 12953559213) (lf 12953559213)) (node (lf 6778806339) (lf 1103500665357533196) (lf 6778806339) (lf 6778806339)) (node (lf 3309867) (lf 882793492458504200) (lf 3309867) (lf 3309867))) (node (node (lf 14966841503) (lf 105564659515436) (lf 1044942872669454404) (lf 14966841503)) (node (lf 125908377182341) (lf 1026926274868150330) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016073) (lf 1130491477735243802) (lf 16712016073) (lf 16712016073)) (node (lf 3440987) (lf 7969660049559096819724) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 14227767307) (lf 999880487445594132) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 16644833400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 1035951073020133448) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 1103478677137915946) (lf 974951) (lf 974951))) (node (node (lf 1543675923) (lf 1117009263874179083) (lf 8191210140623480274976) (lf 1543675923)) (node (lf 100067571941522) (lf 1026943871886327852) (lf 100067571941522) (lf 100067571941522)) (node (lf 52233044189259) (lf 137999849668616) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260685) (lf 1103509466550960216) (lf 3260685) (lf 3260685))) (node (node (lf 10404224881745549475850) (lf 900805692213379100) (lf 855785096081817648) (lf 10404224881745549475850)) (node (lf 864796144030826654) (lf 100061329965110) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731139264549) (lf 1130496974890811412) (lf 57731139264549) (lf 57731139264549)) (node (lf 3506485) (lf 882798990016725000) (lf 3506485) (lf 3506485))) (node (node (lf 106113677893777) (lf 14630469684) (lf 106113677893777) (lf 106113677893777)) (node (lf 1646665) (lf 1117009263874179130) (lf 1646665) (lf 1646665)) (node (lf 13355938164155175485482) (lf 1103500666297057306) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391851) (lf 6051252709085342334988) (lf 3391851) (lf 3391851)))) (node (node (node (lf 17716813828) (lf 16644137080) (lf 101165136740374) (lf 17716813828)) (node (lf 11068532857727317475340) (lf 1053936877918650412) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132995624981) (lf 1035951073825439828) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775456441) (lf 1130514568956166192) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 29139004465171) (lf 1117021358502264843) (lf 7453340379872779288612) (lf 29139004465171)) (node (lf 105015777091763) (lf 1026920777309929524) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126021967331868874) (lf 138003205521416) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293463) (lf 720657306387382280) (lf 3293463) (lf 3293463))) (node (node (lf 51129505521691) (lf 9150449837458353291292) (lf 972881985465417790) (lf 51129505521691)) (node (lf 869299194305118384) (lf 900819986804178998) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1099004218327990436) (lf 1130531059751780372) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3350935) (lf 882809985133166600) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 136351656640566) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 1117019159478976570) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943847) (lf 909815093511405600) (lf 16040943847) (lf 16040943847)) (node (lf 3424633) (lf 101164465651724) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1206988890263601156) (lf 136347495333899) (lf 7453205266386399789082) (lf 1206988890263601156)) (node (lf 846773498580074636) (lf 1035922479140782124) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9002984002601856041108) (lf 1035951074228093018) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986733119) (lf 134705745166440) (lf 7986733119) (lf 7986733119))) (node (node (lf 1237015) (lf 6715389547731715719196) (lf 999900283486847014) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1026926274868150324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195679) (lf 1130493675819008012) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 765694402843820040) (lf 3277089) (lf 3277089))) (node (node (lf 103914654638221) (lf 1035913683047989276) (lf 1044957171689521246) (lf 103914654638221)) (node (lf 46734143692867) (lf 1008926175512969270) (lf 46734143692867) (lf 46734143692867)) (node (lf 1108013067185963174) (lf 1103486372377247766) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3244363) (lf 999917870841004040) (lf 3244363) (lf 3244363))) (node (node (lf 10773348927598900822020) (lf 125357211287616) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15772278987) (lf 981890277923536960) (lf 15772278987) (lf 15772278987)) (node (lf 811059) (lf 1103486373316771876) (lf 811059) (lf 811059)) (node (lf 3408255) (lf 675621313334919188) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 286725) (lf 1105931) (lf 7969687075554907602964) (lf 286725)) (node (lf 1026915284114751620) (lf 13422477384) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 1008926176184057920) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007267) (lf 1103492970386636836) (lf 2007267) (lf 2007267))) (node (node (lf 11611021453) (lf 109955995090955) (lf 7969759136447480545306) (lf 11611021453)) (node (lf 11745452199) (lf 864785692227010604) (lf 11745452199) (lf 11745452199)) (node (lf 6376071255) (lf 9150639022727563657306) (lf 6376071255) (lf 6376071255)) (node (lf 210014103650366) (lf 1103492972131467326) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 152837888065559) (lf 774704903586414620) (lf 882796791798988838) (lf 152837888065559)) (node (lf 16711622839) (lf 981894675969933364) (lf 16711622839) (lf 16711622839)) (node (lf 123160269275294) (lf 1103478675124649996) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309861) (lf 82468740972552) (lf 3309861) (lf 3309861))) (node (node (lf 846763051944411276) (lf 8486484144393913319452) (lf 909831583702794302) (lf 846763051944411276)) (node (lf 11953868501719538221060) (lf 1035951071812173878) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731273498697) (lf 1130514567211335702) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244369) (lf 5682263784414951669772) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597575) (lf 11543085067) (lf 792714903646765076) (lf 1597575)) (node (lf 1400875) (lf 15301640278) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 8634031099575349706824) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 1130511269750145062) (lf 958565) (lf 958565))) (node (node (lf 1433735) (lf 954873081225707592) (lf 8781623041275036631066) (lf 1433735)) (node (lf 11879686289) (lf 8486457131592242069548) (lf 11879686289) (lf 11879686289)) (node (lf 15101272277) (lf 134700106678280) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 1130531063375659082) (lf 3547567) (lf 3547567))) (node (node (lf 14564139169) (lf 819740897981153308) (lf 999900283755282474) (lf 14564139169)) (node (lf 35738356244535) (lf 1026940568519524404) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772459235) (lf 1130534357749841932) (lf 15772459235) (lf 15772459235)) (node (lf 3522861) (lf 747687700647411720) (lf 3522861) (lf 3522861))) (node (node (lf 158333969637404) (lf 15033794604) (lf 8191327257303536304202) (lf 158333969637404)) (node (lf 5839118409) (lf 981894675969933370) (lf 5839118409) (lf 5839118409)) (node (lf 59930565173323) (lf 1130496975293464602) (lf 59930565173323) (lf 59930565173323)) (node (lf 3277151) (lf 7453160222693544607756) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 1835019) (lf 720658409120333846) (lf 2483200005)) (node (lf 26941055131685) (lf 136354877866086) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151123) (lf 9150620998433449492552) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 909820591069544490) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422773267) (lf 136348502523990) (lf 972865486348484640) (lf 3422773267)) (node (lf 1387172460461588500) (lf 8634103141776224976940) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909840411) (lf 16443179016) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 693631310173929480) (lf 3244303) (lf 3244303))) (node (node (lf 120407194837147) (lf 1035913683047759900) (lf 7969849220534656024624) (lf 120407194837147)) (node (lf 175926223028256) (lf 1053942375476838454) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731139018789) (lf 1130507970007253012) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522871) (lf 909823886718533640) (lf 3522871) (lf 3522871))) (node (node (lf 15101075617) (lf 16643981364) (lf 15101075617) (lf 15101075617)) (node (lf 5973352521) (lf 123159932780602) (lf 5973352521) (lf 5973352521)) (node (lf 1126030764498567338) (lf 1130493677161185312) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3285391) (lf 828752500785184780) (lf 3285391) (lf 3285391)))) (node (node (node (lf 106507) (lf 900814492534374444) (lf 7969849206241004863510) (lf 106507)) (node (lf 103915460059301) (lf 819749695953223724) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762974726248130400632900) (lf 123159932780630) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521802424) (lf 1130534360165761072) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801122309) (lf 105563585773596) (lf 972867685371740196) (lf 46732801122309)) (node (lf 135802505339063) (lf 116553870164020) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241869909) (lf 134706147213320) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 882786895388639240) (lf 3277083) (lf 3277083))) (node (node (lf 10477894764999764770828) (lf 8412616103305648078876) (lf 1071964475802632260) (lf 10477894764999764770828)) (node (lf 1597507) (lf 8043735279319965663286) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 1103469879702585366) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 107757508788232) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 14630469690) (lf 15235080355) (lf 15235080355)) (node (lf 14497161412) (lf 1008916280579260480) (lf 14497161412) (lf 14497161412)) (node (lf 1076488969238724782) (lf 1103500666699710496) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3187075) (lf 7453367388276404027404) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 10469212171) (lf 7453205263087864905748) (lf 548875)) (node (lf 56628540137507) (lf 126457259802696) (lf 56628540137507) (lf 56628540137507)) (node (lf 13557596300) (lf 9150566950839874437184) (lf 13557596300) (lf 13557596300)) (node (lf 2023651) (lf 1103500666968145956) (lf 2023651) (lf 2023651))) (node (node (lf 11611119757) (lf 119856096297018) (lf 909828290133966874) (lf 11611119757)) (node (lf 16040452263) (lf 8486367059599694495788) (lf 16040452263) (lf 16040452263)) (node (lf 5839151127) (lf 1117019166458445926) (lf 5839151127) (lf 5839151127)) (node (lf 3195139) (lf 1103500668712976446) (lf 3195139) (lf 3195139))) (node (node (lf 12282224791) (lf 8633850931400998748188) (lf 8191264187117543702566) (lf 12282224791)) (node (lf 34638576115739) (lf 116554004594740) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709958062240) (lf 1130507969470382092) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260711) (lf 101165404733448) (lf 3260711) (lf 3260711))) (node (node (lf 12819112095) (lf 1053965468576858140) (lf 1044939574134571070) (lf 12819112095)) (node (lf 14295834821) (lf 8634103147273783115830) (lf 14295834821) (lf 14295834821)) (node (lf 136904835916005) (lf 1103503964563554326) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391829) (lf 6272559594774731063308) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 12214951990) (lf 7453340371076686266388) (lf 1335443)) (node (lf 10994736873683535806474) (lf 15034171482) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130856783569098) (lf 1053952271081717832) (lf 130856783569098) (lf 130856783569098)) (node (lf 2007269) (lf 134701315129382) (lf 2007269) (lf 2007269))) (node (node (lf 1695919) (lf 123158725189704) (lf 7969759139746015428640) (lf 1695919)) (node (lf 3691421747) (lf 1026915279752052780) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930377) (lf 134700509380616) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227913) (lf 134705073340496) (lf 3227913) (lf 3227913))) (node (node (lf 118759605141654) (lf 8043600157037493141532) (lf 7969876238833885413418) (lf 118759605141654)) (node (lf 1432179870104240182) (lf 126458870415412) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 15504007363) (lf 1130488178797658132) (lf 15504007363) (lf 15504007363)) (node (lf 3260721) (lf 972867685371379720) (lf 3260721) (lf 3260721))) (node (node (lf 123705863954589) (lf 136350985551916) (lf 1071975465952673872) (lf 123705863954589)) (node (lf 6912860227) (lf 1117002666804314170) (lf 6912860227) (lf 6912860227)) (node (lf 61030076801067) (lf 1103486372645683226) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375461) (lf 6125012663782550487052) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074117765) (lf 15436144742) (lf 747680006884605974) (lf 11074117765)) (node (lf 59926403964965) (lf 864785690750517292) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916691) (lf 1026937269984608340) (lf 14295916691) (lf 14295916691)) (node (lf 136356019617974) (lf 1103500667370799146) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14161191059) (lf 1117012562409111563) (lf 7969759141945038684196) (lf 14161191059)) (node (lf 30239992635415) (lf 100059450884148) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287955624935450) (lf 134703328296968) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178773) (lf 882782497342062600) (lf 3178773) (lf 3178773))) (node (node (lf 8043492070650799079562) (lf 7822284264148849655836) (lf 972874282441506864) (lf 8043492070650799079562)) (node (lf 106115691421857) (lf 864791189785149494) (lf 106115691421857) (lf 106115691421857)) (node (lf 107598678058756990325784612) (lf 1130514567077117972) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3473723) (lf 107764488110088) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 116560447045686) (lf 2617548835) (lf 2617548835)) (node (lf 5973286921) (lf 1117012562409111610) (lf 5973286921) (lf 5973286921)) (node (lf 7315693613) (lf 1130500274231050272) (lf 7315693613) (lf 7315693613)) (node (lf 3391859) (lf 8191102043237306908684) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155211) (lf 1026915282369413164) (lf 972859988790345750) (lf 1155211)) (node (lf 97318390243469) (lf 9150404810258172526636) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400518164) (lf 126458870415446) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958557) (lf 134703731900490) (lf 958557) (lf 958557))) (node (node (lf 14295408787) (lf 119857237147676) (lf 7453250308979743342630) (lf 14295408787)) (node (lf 100617327796375) (lf 125351036928052) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 1103464381473275916) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 999880487445102600) (lf 3440925) (lf 3440925))) (node (node (lf 88521223397525) (lf 1008922875233206300) (lf 118759604551760) (lf 88521223397525)) (node (lf 680003) (lf 8634031089679745056822) (lf 680003) (lf 680003)) (node (lf 128108608643239) (lf 1103473178237517846) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 111056043720712) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 15704342586) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 954868679890862144) (lf 58829979639883) (lf 58829979639883)) (node (lf 1949872) (lf 1103473179177041956) (lf 1949872) (lf 1949872)) (node (lf 3416479) (lf 8781559983183671934988) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 9518817198302440800260) (lf 85770967367708) (lf 738671708118220820) (lf 9518817198302440800260)) (node (lf 1324114369164140578) (lf 119860995244116) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 663631) (lf 1117015865776078912) (lf 663631) (lf 663631)) (node (lf 2056403) (lf 1103512761596231716) (lf 2056403) (lf 2056403))) (node (node (lf 1187975) (lf 128649974464523) (lf 1071957876719599642) (lf 1187975)) (node (lf 20401496108) (lf 8043681230626878980140) (lf 20401496108) (lf 20401496108)) (node (lf 103367511432038939215151126) (lf 137999850315814) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3285391) (lf 138001863278660) (lf 3285391) (lf 3285391))) (node (node (lf 12416376981) (lf 864776894657495068) (lf 8191327237512327004198) (lf 12416376981)) (node (lf 1414164371814629402) (lf 1035944469373550644) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859683) (lf 1130514566540247052) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 738678302235164680) (lf 3195179) (lf 3195179))) (node (node (lf 14966579355) (lf 11543150636) (lf 7969903274725300846660) (lf 14966579355)) (node (lf 15369674949) (lf 105558888153146) (lf 15369674949) (lf 15369674949)) (node (lf 16712016101) (lf 1103512760656707606) (lf 16712016101) (lf 16712016101)) (node (lf 3359063) (lf 7231790286609372577804) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 12886040640) (lf 7969903248337021779988) (lf 1089541)) (node (lf 129204361732267) (lf 15302656100) (lf 129204361732267) (lf 129204361732267)) (node (lf 184723389923400) (lf 8634058121173113978952) (lf 184723389923400) (lf 184723389923400)) (node (lf 8121147495) (lf 1130531060959739942) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 116554004594699) (lf 972878685319921696) (lf 11879587985)) (node (lf 3959840787) (lf 8486484153190006341676) (lf 3959840787) (lf 3959840787)) (node (lf 1117015867454554312) (lf 134701180551176) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 134706147213392) (lf 3178765) (lf 3178765))) (node (node (lf 50029725442067) (lf 8633895967397272535068) (lf 8191327239711350259754) (lf 50029725442067)) (node (lf 105565935550638) (lf 864791188308705334) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 1103473178103300116) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 909818389160312840) (lf 3391797) (lf 3391797))) (node (node (lf 10805813393) (lf 13422362676) (lf 8781695132953935151192) (lf 10805813393)) (node (lf 1468229559387750466) (lf 1026937269984591930) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 13355938164705535475754) (lf 909811794976522266) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3506533) (lf 7969687071156861091852) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221798021) (lf 15704612970) (lf 792716003158392854) (lf 13221798021)) (node (lf 59926403915789) (lf 123156845461548) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 1008926177526235220) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583272) (lf 1130534359763107882) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161240211) (lf 136354475368568) (lf 909828290805055524) (lf 14161240211)) (node (lf 65424633159703) (lf 100061329932340) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066907) (lf 16442327048) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 999876089398525960) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 8412580074508629049372) (lf 882809992917844030) (lf 1286173)) (node (lf 106115557171377) (lf 8486367065097252634678) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474179749) (lf 1103503964429336596) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244351) (lf 122058139484168) (lf 3244351) (lf 3244351))) (node (node (lf 3422904355) (lf 125356540198966) (lf 3422904355) (lf 3422904355)) (node (lf 48933166948361) (lf 136354475212858) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960527) (lf 1130507970812559392) (lf 7449960527) (lf 7449960527)) (node (lf 3252619) (lf 7969786150348663422988) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 9060401204) (lf 6051252716781923729434) (lf 1155085)) (node (lf 792728653582860428) (lf 981879282807029804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 1053967664244621398) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007229) (lf 134704671424600) (lf 2007229) (lf 2007229))) (node (node (lf 14295408773) (lf 128653330300956) (lf 909828290939273254) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 105558888153140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054863) (lf 1103469879031496716) (lf 6376054863) (lf 6376054863)) (node (lf 3178785) (lf 720658405899026440) (lf 3178785) (lf 3178785))) (node (node (lf 103914386186389) (lf 981870486714236956) (lf 999917876880851032) (lf 103914386186389)) (node (lf 14161633475) (lf 1026920777310191670) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787996386) (lf 1130500273559961622) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342663) (lf 118753162035208) (lf 3342663) (lf 3342663))) (node (node (lf 55528894275589) (lf 12885606464) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175328519692063694858) (lf 8486457142587358347328) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974931) (lf 1103478676735262756) (lf 974931) (lf 974931)) (node (lf 3539325) (lf 8781623033578455236620) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 123155772399644) (lf 7969741118750436147220) (lf 1335429)) (node (lf 1035923583015338118) (lf 128657088397396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 9150639008433912496192) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 1130500274633703462) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 105558888153099) (lf 909811792493494298) (lf 1302667)) (node (lf 11879702701) (lf 9150485875051465343020) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882121) (lf 138004682154094) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 134703731048522) (lf 3350935) (lf 3350935))) (node (node (lf 14564139159) (lf 981870486713958428) (lf 855785095679164458) (lf 14564139159)) (node (lf 12953559197) (lf 125351037157428) (lf 12953559197) (lf 12953559197)) (node (lf 7181492323) (lf 1103503963892465676) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 909815090625380360) (lf 3326251) (lf 3326251))) (node (node (lf 8191210140627843104918) (lf 109962706092076) (lf 8191327254005001420868) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 1035933474257109050) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020816129425608) (lf 1103472078994309146) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490139) (lf 8191020978444014092300) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 1106006) (lf 1044916484390387732) (lf 4630585349)) (node (lf 1053937981860438154) (lf 126459138850916) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6107603027) (lf 1053965471529648200) (lf 6107603027) (lf 6107603027)) (node (lf 974935) (lf 1130500274902138922) (lf 974935) (lf 974935))) (node (node (lf 1812111379) (lf 119855827861590) (lf 882793493264105504) (lf 1812111379)) (node (lf 29140480991253) (lf 1035951071141085228) (lf 29140480991253) (lf 29140480991253)) (node (lf 52233044189211) (lf 134701583253512) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293453) (lf 1130534362850115672) (lf 3293453) (lf 3293453))) (node (node (lf 10404368996933625331722) (lf 954848888547131420) (lf 909828291610361904) (lf 10404368996933625331722)) (node (lf 105015575691422) (lf 981884780365168694) (lf 105015575691422) (lf 105015575691422)) (node (lf 59930162520133) (lf 1130500273425743892) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522869) (lf 909820588183601160) (lf 3522869) (lf 3522869))) (node (node (lf 123705863938193) (lf 1835060) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436416069) (lf 119852807929914) (lf 5436416069) (lf 5436416069)) (node (lf 131407411765419) (lf 1130525562596212762) (lf 131407411765419) (lf 131407411765419)) (node (lf 3441003) (lf 6125039685380314759180) (lf 3441003) (lf 3441003)))) (node (node (node (lf 145140366778372) (lf 94561490010123) (lf 972878684648833046) (lf 145140366778372)) (node (lf 11068532859376786243596) (lf 1116987273641361452) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 46734814781461) (lf 1117015867118256212) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 134701986218032) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46731190509587) (lf 94568469331996) (lf 7969849213937586257956) (lf 46731190509587)) (node (lf 101717107957927) (lf 1035927976698888244) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967331868826) (lf 134705073340424) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326231) (lf 738671705165299720) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 7822320292945868685340) (lf 999903583229689918) (lf 15944730714125)) (node (lf 869299194305118368) (lf 1008916279908171830) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1099005867796758692) (lf 1103512760522489876) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3375425) (lf 909831583300042760) (lf 3375425) (lf 3375425))) (node (node (lf 12013838499) (lf 12885426234) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 1117021358502264890) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943823) (lf 1103492970118201376) (lf 16040943823) (lf 16040943823)) (node (lf 3449251) (lf 972878683977744396) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1206988891270258698) (lf 100059450884107) (lf 7969714100451206758426) (lf 1206988891270258698)) (node (lf 11879702699) (lf 1053936877918699564) (lf 11879702699) (lf 11879702699)) (node (lf 1098995421161226388) (lf 1053965472737607770) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7449862207) (lf 134706147819630) (lf 7449862207) (lf 7449862207))) (node (node (lf 47832446984211) (lf 774704901707366428) (lf 1071957877524906022) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 1035933474257109044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269373646) (lf 1103473177566429196) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293473) (lf 792716001010696200) (lf 3293473) (lf 3293473))) (node (node (lf 103914386137229) (lf 1053928081825906716) (lf 1071978769453793374) (lf 103914386137229)) (node (lf 55530236715075) (lf 8412697182392592056374) (lf 55530236715075) (lf 55530236715075)) (node (lf 1108016365787996326) (lf 1130507970141470742) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3293515) (lf 1044953867785797640) (lf 3293515) (lf 3293515))) (node (node (lf 125905692565667) (lf 126456722931776) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698504387) (lf 123158187917376) (lf 14698504387) (lf 14698504387)) (node (lf 679987) (lf 1130507971080994852) (lf 679987) (lf 679987)) (node (lf 3441023) (lf 6051225691885624573972) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 548869) (lf 100064618266635) (lf 6051252713483388846100) (lf 548869)) (node (lf 125355399856260) (lf 119860189937736) (lf 125355399856260) (lf 125355399856260)) (node (lf 13624713357) (lf 8412697187890150195264) (lf 13624713357) (lf 13624713357)) (node (lf 2007251) (lf 1130514568150859812) (lf 2007251) (lf 2007251))) (node (node (lf 95118293049477) (lf 116553870163979) (lf 7453277323980437848090) (lf 95118293049477)) (node (lf 12819226795) (lf 8043645201829859950636) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 1035953273654001764) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720439936224313406) (lf 1130514569895690302) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1252047979033059346) (lf 8043555121041219354652) (lf 7969876236634862157862) (lf 1252047979033059346)) (node (lf 16711688377) (lf 123158724673588) (lf 16711688377) (lf 16711688377)) (node (lf 122610177917086) (lf 134702523580428) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162407) (lf 972859988789870600) (lf 3162407) (lf 3162407))) (node (node (lf 846764701413179532) (lf 8634058096983858167836) (lf 7969903271426765963326) (lf 846764701413179532)) (node (lf 14295802051) (lf 1053965470321688630) (lf 14295802051) (lf 14295802051)) (node (lf 66527500755017) (lf 134700241387542) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260753) (lf 5903624713299868942348) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1204363) (lf 11543863340) (lf 909828289731313684) (lf 1204363)) (node (lf 58827831877675) (lf 15435874390) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 9150539933640156676168) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 909818392046288934) (lf 958549) (lf 958549))) (node (node (lf 1695879) (lf 954873077803057163) (lf 7453223284083444187168) (lf 1695879)) (node (lf 12953460881) (lf 8634031084182186917932) (lf 12953460881) (lf 12953460881)) (node (lf 136903762026697) (lf 137998641561608) (lf 136903762026697) (lf 136903762026697)) (node (lf 3383707) (lf 1130534361910591562) (lf 3383707) (lf 3383707))) (node (node (lf 101165808402580) (lf 7084369465202851627036) (lf 1071957877793341482) (lf 101165808402580)) (node (lf 4362592315) (lf 1035947767908483124) (lf 4362592315) (lf 4362592315)) (node (lf 15369789635) (lf 1103464382010146836) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 101166075904008) (lf 3178801) (lf 3178801))) (node (node (lf 19327877153) (lf 125355869110316) (lf 8560262138778398425162) (lf 19327877153)) (node (lf 6912860233) (lf 123158724673594) (lf 6912860233) (lf 6912860233)) (node (lf 59930565173291) (lf 1130500273828397082) (lf 59930565173291) (lf 59930565173291)) (node (lf 3318163) (lf 675616915288408076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 15301927012) (lf 7453223278585886048278) (lf 4630683653)) (node (lf 26941055131661) (lf 136355146301546) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 9150639012831959007304) (lf 6107586627) (lf 6107586627)) (node (lf 16712130791) (lf 1130514568553513002) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 136347495612427) (lf 8191327234213792120864) (lf 10134659219)) (node (lf 1499191) (lf 9150611975841031946284) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 16845832200) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 720652908340805640) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 1053928081825677340) (lf 882802289357127728) (lf 120407060603027)) (node (lf 175926222913568) (lf 1116992771199549494) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930162274341) (lf 1103489670777962516) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359035) (lf 96762392346632) (lf 3359035) (lf 3359035))) (node (node (lf 123708011454609) (lf 12214288438) (lf 123708011454609) (lf 123708011454609)) (node (lf 7047094345) (lf 1026940568519524410) (lf 7047094345) (lf 7047094345)) (node (lf 1126029114627145898) (lf 1130494776672829472) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3342703) (lf 7453223273088327909388) (lf 3342703) (lf 3342703)))) (node (node (node (lf 221195) (lf 94563771711499) (lf 8191210135125922136086) (lf 221195)) (node (lf 95119232770189) (lf 1008906383632285740) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 1026940568519524438) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1121530463204868280) (lf 134702926594110) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10182836931262867980292) (lf 109961632350236) (lf 8191327236412815376420) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 5771837492) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 138004682096648) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 909808493555515400) (lf 3293467) (lf 3293467))) (node (node (lf 10478164982626875817996) (lf 8633977032190565351452) (lf 111063023091786) (lf 10478164982626875817996)) (node (lf 565315) (lf 1008922876978036790) (lf 565315) (lf 565315)) (node (lf 61029808365607) (lf 1130491477466808342) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178821) (lf 972885277557686280) (lf 3178821) (lf 3178821))) (node (node (lf 12013887651) (lf 1835066) (lf 12013887651) (lf 12013887651)) (node (lf 15570903236) (lf 8412616123096857378880) (lf 15570903236) (lf 15570903236)) (node (lf 16040927409) (lf 1130525562998865952) (lf 16040927409) (lf 16040927409)) (node (lf 3219847) (lf 7969903243938975268876) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 85765396856843) (lf 720657309608706068) (lf 286739)) (node (lf 161631833481250) (lf 128656283091016) (lf 161631833481250) (lf 161631833481250)) (node (lf 1605772) (lf 1026943873228505152) (lf 1605772) (lf 1605772)) (node (lf 2023635) (lf 1103503965503078436) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 15032860683) (lf 101165405175834) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 8633941012189639344172) (lf 16040583343) (lf 16040583343)) (node (lf 6376054807) (lf 1117021365481701482) (lf 6376054807) (lf 6376054807)) (node (lf 3227907) (lf 1130525565012131902) (lf 3227907) (lf 3227907))) (node (node (lf 100615985488019) (lf 9150359765465805717532) (lf 8560199068592405823526) (lf 100615985488019)) (node (lf 34638576050203) (lf 981901273039798324) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101313184) (lf 1103489670241091596) (lf 15101313184) (lf 15101313184)) (node (lf 3309863) (lf 882790193923571720) (lf 3309863) (lf 3309863))) (node (node (lf 14966595743) (lf 1117015863360159772) (lf 8191327250706466537534) (lf 14966595743)) (node (lf 15369576645) (lf 8634112154473037873206) (lf 15369576645) (lf 15369576645)) (node (lf 128108608659657) (lf 1130525562327777302) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424597) (lf 6493920523659648335884) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 475147) (lf 7969849205141493235732) (lf 1597587)) (node (lf 10994736881380184383498) (lf 125358956118106) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 184723389923400) (lf 1117002666804428872) (lf 184723389923400) (lf 184723389923400)) (node (lf 2007253) (lf 137999850012710) (lf 2007253) (lf 2007253))) (node (node (lf 7600842271574581133446) (lf 1117002667811340360) (lf 7453277327278972731424) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 1116987273641639980) (lf 3959857203) (lf 3959857203)) (node (lf 15101272265) (lf 137999044263944) (lf 15101272265) (lf 15101272265)) (node (lf 3260681) (lf 138003608223824) (lf 3260681) (lf 3260681))) (node (node (lf 118759605141652) (lf 1008906382558543900) (lf 909820588586516522) (lf 118759605141652)) (node (lf 106115691372719) (lf 136354475212852) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 1130491477332590612) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 101166210138120) (lf 3309873) (lf 3309873))) (node (node (lf 12953329823) (lf 12214255668) (lf 1044957166320730192) (lf 12953329823)) (node (lf 6912925775) (lf 116554004594746) (lf 6912925775) (lf 6912925775)) (node (lf 61030076604459) (lf 1130507970409906202) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 828747003226963980) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 15435874315) (lf 7453250300183650320406) (lf 13221601413)) (node (lf 59926403964941) (lf 954857684640104492) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698569923) (lf 1035944469373567060) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 1130522265135022122) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 125359358771211) (lf 7969786163542802956324) (lf 10403111059)) (node (lf 34638307581975) (lf 864791188308672564) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765561280206010400794) (lf 138001863180296) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195157) (lf 909804095508938760) (lf 3195157) (lf 3195157))) (node (node (lf 981871590655615114) (lf 864776896133988380) (lf 8191327243009885143088) (lf 981871590655615114)) (node (lf 106115691389105) (lf 8043645207327418089526) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076771388835266596) (lf 134700107169812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506491) (lf 111063023042568) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 12214517814) (lf 2885984291) (lf 2885984291)) (node (lf 7047028745) (lf 125359358771258) (lf 7047028745) (lf 7047028745)) (node (lf 1639370194860933164) (lf 134702523744288) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3424627) (lf 7453250294686092181516) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1269899) (lf 3892740107) (lf 1044917583902015510) (lf 1269899)) (node (lf 103915728511117) (lf 864785690750566444) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307530437) (lf 128657893703766) (lf 119311307530437) (lf 119311307530437)) (node (lf 893021) (lf 138002266783818) (lf 893021) (lf 893021))) (node (node (lf 117108525670547) (lf 15033663516) (lf 7969759143044550311974) (lf 117108525670547)) (node (lf 105015642742935) (lf 136347495383092) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909938767) (lf 1130485979237498892) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473693) (lf 1044916484389896200) (lf 3473693) (lf 3473693))) (node (node (lf 88521223397517) (lf 8412670146501176623132) (lf 122058139484240) (lf 88521223397517)) (node (lf 13624713411) (lf 9150539923744552026166) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 1130494776001740822) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 972888576092618760) (lf 3227975) (lf 3227975))) (node (node (lf 55528894275619) (lf 16643981370) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979607107) (lf 8043735284817523802176) (lf 58829979607107) (lf 58829979607107)) (node (lf 15973810352) (lf 1130494776941264932) (lf 15973810352) (lf 15973810352)) (node (lf 3441021) (lf 972854491232206860) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1106053) (lf 85767678558219) (lf 7969732111551181389844) (lf 1106053)) (node (lf 127005875298467) (lf 15034122324) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 8634103152771341254720) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 1130534359360454692) (lf 2056371) (lf 2056371))) (node (node (lf 1302673) (lf 128652189450298) (lf 7453340374375221149722) (lf 1302673)) (node (lf 167130062790700) (lf 1008916279237083180) (lf 167130062790700) (lf 167130062790700)) (node (lf 1777753) (lf 138000118751274) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 1103500669115629636) (lf 3293443) (lf 3293443))) (node (node (lf 14563860629) (lf 900805692213329948) (lf 8781623047872106397734) (lf 14563860629)) (node (lf 1414164371814563866) (lf 1117009263874179124) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6913040483) (lf 134699570298892) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 792721498568917000) (lf 3244331) (lf 3244331))) (node (node (lf 12819095703) (lf 100067101294636) (lf 972885277557784644) (lf 12819095703)) (node (lf 14295801989) (lf 981890277923356730) (lf 14295801989) (lf 14295801989)) (node (lf 15638241481) (lf 1130534358420930582) (lf 15638241481) (lf 15638241481)) (node (lf 3359067) (lf 7453151215494289850380) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 13422878792) (lf 8781559987581718446100) (lf 872488965)) (node (lf 129204227498147) (lf 15436873830) (lf 129204227498147) (lf 129204227498147)) (node (lf 22549241928) (lf 9150566955237920948296) (lf 22549241928) (lf 22549241928)) (node (lf 8121147479) (lf 1103512761730449446) (lf 8121147479) (lf 8121147479))) (node (node (lf 96767761850508) (lf 1026937269984591883) (lf 7453340377673756033056) (lf 96767761850508)) (node (lf 12282388643) (lf 8634058105779951190060) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 137999715434504) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 138004682096720) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 9150404801462079504412) (lf 8560262121186212380714) (lf 50031738724379)) (node (lf 105565935550622) (lf 900819985864540214) (lf 105565935550622) (lf 105565935550622)) (node (lf 59930430972003) (lf 1130494775867523092) (lf 59930430972003) (lf 59930430972003)) (node (lf 3424565) (lf 91264834125832) (lf 3424565) (lf 3424565))) (node (node (lf 12953329821) (lf 14227767348) (lf 12953329821) (lf 12953329821)) (node (lf 1468229559387799624) (lf 1035944469373550650) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 13355938164705535279146) (lf 1130514567479771162) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539301) (lf 8191048000041778364428) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1237127) (lf 16644104312) (lf 855785094336987158) (lf 1237127)) (node (lf 11068532859376786292772) (lf 1026915279751774252) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48933972369429) (lf 8412697198885266473044) (lf 48933972369429) (lf 48933972369429)) (node (lf 1693419988264583256) (lf 1130507971886301232) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7748434236364146507923) (lf 1117018059967332363) (lf 101166076264484) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 981884780365135924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 16844980232) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 675621309442588680) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 8486367050803601473564) (lf 909831590682116158) (lf 18143888236565)) (node (lf 106115557105825) (lf 8633941017687197483062) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099005867797004484) (lf 1130525562193559572) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3277119) (lf 127555697704968) (lf 3277119) (lf 3277119))) (node (node (lf 6644129827) (lf 126456051843126) (lf 6644129827) (lf 6644129827)) (node (lf 57729259970569) (lf 1053967664244621370) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927759) (lf 1103489671583268896) (lf 7449927759) (lf 7449927759)) (node (lf 3375481) (lf 855785093665898508) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9887652997285959254020) (lf 119852807651339) (lf 6125039693076896153626) (lf 9887652997285959254020)) (node (lf 846773498580123788) (lf 123156845510700) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1098997070630109380) (lf 1117021358502264918) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16779215036) (lf 134705074077790) (lf 16779215036) (lf 16779215036))) (node (node (lf 117108525670533) (lf 136349911810076) (lf 101166210482214) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 981890277923356724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1576312102422495310) (lf 1130491476795719692) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3211553) (lf 738672804676943880) (lf 3211553) (lf 3211553))) (node (node (lf 103914386186381) (lf 123155771998236) (lf 1044953873154637912) (lf 103914386186381)) (node (lf 15235375299) (lf 1053942375477067830) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 134702523662358) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162443) (lf 122052099571720) (lf 3162443) (lf 3162443))) (node (node (lf 10773132750418740527108) (lf 119859653066816) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385788735498) (lf 8634031095177303195712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 134702523777060) (lf 974899) (lf 974899)) (node (lf 3359103) (lf 8781650055176219508748) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 1026906483658555403) (lf 7453250299084138692628) (lf 1597573)) (node (lf 1035927981061849222) (lf 136353669906516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 8043735289215570313288) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 134702523793446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433739) (lf 123158187737099) (lf 7969903251635556663322) (lf 1433739)) (node (lf 12953460911) (lf 8043735273822407524396) (lf 12953460911) (lf 12953460911)) (node (lf 66526426865737) (lf 134699569741832) (lf 66526426865737) (lf 66526426865737)) (node (lf 3416479) (lf 138002265931850) (lf 3416479) (lf 3416479))) (node (node (lf 12416458901) (lf 123155771719708) (lf 909828291207708714) (lf 12416458901)) (node (lf 12684992669) (lf 126450683002932) (lf 12684992669) (lf 12684992669)) (node (lf 6913024067) (lf 1130525561656688652) (lf 6913024067) (lf 6913024067)) (node (lf 3391789) (lf 87966299193352) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 116559775957036) (lf 8781623064364780814404) (lf 1318945)) (node (lf 5302198339) (lf 1053947873035026490) (lf 5302198339) (lf 5302198339)) (node (lf 1925227) (lf 1103473178505953306) (lf 1925227) (lf 1925227)) (node (lf 3539291) (lf 8559955859918876213260) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409392645) (lf 1138774) (lf 7453178242589612261398) (lf 1409392645)) (node (lf 1053936882281627786) (lf 128658162139236) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5704933443) (lf 1117015866312949832) (lf 5704933443) (lf 5704933443)) (node (lf 974903) (lf 134702523826218) (lf 974903) (lf 974903))) (node (node (lf 5570207763) (lf 15033491542) (lf 909815091028377632) (lf 5570207763)) (node (lf 1387172460461703204) (lf 1053965469650599980) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 51133398212635) (lf 138000118136840) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326221) (lf 1130534363252768862) (lf 3326221) (lf 3326221))) (node (node (lf 10404369013426366930954) (lf 981870486714007580) (lf 101166881570864) (lf 10404369013426366930954)) (node (lf 1581121) (lf 123157516599350) (lf 1581121) (lf 1581121)) (node (lf 59930162520101) (lf 134702523645972) (lf 59930162520101) (lf 59930162520101)) (node (lf 3359031) (lf 93463857414152) (lf 3359031) (lf 3359031))) (node (node (lf 123708011454621) (lf 15301640244) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973286981) (lf 125351037157434) (lf 5973286981) (lf 5973286981)) (node (lf 129207851638955) (lf 1130531060154433562) (lf 129207851638955) (lf 129207851638955)) (node (lf 3457387) (lf 828750301761896460) (lf 3457387) (lf 3457387)))) (node (node (node (lf 145140366778372) (lf 819749693805658123) (lf 999900282413105174) (lf 145140366778372)) (node (lf 97318390292645) (lf 819749694074175532) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133264076869) (lf 8486529211176512684116) (lf 51133264076869) (lf 51133264076869)) (node (lf 136904835801273) (lf 138000521101360) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 46732801122323) (lf 10469408796) (lf 7453367401470543560740) (lf 46732801122323)) (node (lf 101717107957911) (lf 1116992771199516724) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021967331803290) (lf 138003608223752) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162395) (lf 747678904554258440) (lf 3162395) (lf 3162395))) (node (node (lf 51129237069845) (lf 900805693153017884) (lf 1044939579503476798) (lf 51129237069845)) (node (lf 869299194305052832) (lf 8486403093894271664182) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 104458973855752) (lf 3408193) (lf 3408193))) (node (node (lf 15235063971) (lf 13422362682) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 7822320312737077985344) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943791) (lf 1130514567882424352) (lf 16040943791) (lf 16040943791)) (node (lf 3473785) (lf 1071957875780075532) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9731940485) (lf 864791188308672523) (lf 7453223280784909303834) (lf 9731940485)) (node (lf 11879702695) (lf 1116987273641410604) (lf 11879702695) (lf 11879702695)) (node (lf 1098997070629994644) (lf 1117015867520909402) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 210014640652382) (lf 138004682702958) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 152835740327954) (lf 7084324429206577840156) (lf 7453340380972290916390) (lf 152835740327954)) (node (lf 9076653868811560468630) (lf 1053947873035026484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926708908190) (lf 1130494775330652172) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326241) (lf 101165136265224) (lf 3326241) (lf 3326241))) (node (node (lf 720662262378037388) (lf 1116978477548617756) (lf 1071984267011932264) (lf 720662262378037388)) (node (lf 55531042021443) (lf 8486484158687564480566) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108016365720846502) (lf 1103489670912180246) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342667) (lf 1071975465952673800) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565637) (lf 128655746220096) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772246211) (lf 1026926274868330560) (lf 15772246211) (lf 15772246211)) (node (lf 13651122103079349665842) (lf 1103489671851704356) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3473791) (lf 6125012668180596998164) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p39656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4436819b1d7e108404886c50d221c2c53c8e3924e249d4966c33f058e0cd2436d2c7045209b473282671caa01a4121886d05164b3419c486da58e08a41368e6519ce099c72a8e3900d2090c4368335259b0cfc9355281a5021c1a53cc0590516076453c821aa52705bc952486da58e08a41338e5503a20b1c949886ca5970a4c900820ea5931f9438352c79a4a08a496192ad1bd60194963819b03263afc6e0815925394a6694c86d2a58f08a4961828124c20ce2962c7e70dc14b0e3398669258309dc13d8071050e4b0295fc2290ce619a4049809701320ce415092bf04ee09ec960c1db04814afe0428228a57b101c74d8eb725770ef495a52b9884e141a95bc7e50ed54ad620a92b38122490436052b18dc24abe3f386c2a55b063414092ab86a60ce2114c2291cfd4aa619c80af067e10440d08091254f49b437a52a58cd64a8e037814ea4cf499c0ac806d1a494a3e19e828106c52ab630b860b00ae016417d8aac84534a3c94a82291cca0d3c19c92a1812e0aa294ac18d06a20ce2114d1f31caa08a41228e17048e3494026806d251e19ac6f5929502aa023c04b925f029e0b1c17182e11b82365c71c929f81824a2e0e8928aa52b01a494a819b1d7e4a76210929b81221b0494cc68b0dea068a94ac339067e4a5294bc19315894a3e11491f31caa026404f82811cca09141238e171a4a01340478155251e0cd419f83511bd64a560d086fb0d2a1cb414c528fa3e6395411482811cca091470b82471a4a0a2c71c81d101520b1c171928f1b2d4a4e10787070d161aa494592918006016a947c04d040200b45628dc1251b0304945c0ff2513083c943c6d90f8a1c32942c0ff00b64a0e36992818fca1aa293ec6f70d9f1f9c36752798ff21f2a930c34f1cfd47ce334820980e208222bbc07323e50cde34c870e845319ac4d182290336498475f42298cd226ac4cc882724f2395411483370aee172428c88250cd6268c191927d066a0ce4163828b1c72083c38586910d8a024421083ed0d0a16cc93fc7fb0f771fb43dd527d9cfe0cfc412834f1cca49ae9358eb6a4f71c3c04886990d9149ce3359272a4f319a4104c2870479080e101801d041149de0379272a4eb0744107486d90da365a939c0cf02a549c6149926f81221c9c936c7e50d8149ae149872724d31a2c36084150121499e0aa815702b2357c6928c9d8096023a556c0a3014a0cf219bc337193a0c8c5568281135a1a7c2c085ea955b2ab419e819b1d7e499633592639346498627889a0a4bf025c04c833ca4b7076410d4337866e2ab692d860b0c062ab41828662955b496c556865f1cfd496e2f485970bd2496c54e925719cd4976276850ea4b7160455684970646495292cc3630671495e1e48eb6a4ab18cc340923da392194a8e6c01f0062080275ec6810d4f1fdc35387e98fd219c2556c86d15592b163358ac380de054a556cebd1b2e12244d0469f8c6647322bbc3230aee2b1c31986810fee1a9c3eb869e94f30b8473f486d85c639fa34fc633193a19542d3c5810bd115de55d84b10aee182c301923c8aef15dc5638337866a0c1c73f4335866e02a419a457790da19a4562866b156629e453483230c7e1a043fb86a70fd21fec34f87cd0b4e0a2c3eb8c9d0c26182c5568ac30aee160432a45a7856619a411e833d1caa066c0c98ebf1b8212f426185a6955b0c8c534863f0d021fec34f87cd14f20acc3358ab30cd22b1464e851d0bfe110455652538cd20a3c2f2925181560ce23a2c62f071a11da352c6a50e89489e913874683c7078c0f2861ea49f18ac18386648d471a8c3f0524d863a492e3178676a493020c20752478c661a0a910d2210e8d49163ec87358fda1cd2350c7db0d421d841a1524385220d0a920c68b0f0210c291fc62b247b0c14332522f833648bc19c523b8c9218ac1818664a43f18ac90f5239a3ea00ca91bc6a70eb948d631f8682a4670d1416c92318eba1cfe3fc873ea45f02b4282522d8966486a915c59b0bd11cde39b83450d421d82914c7f7244f1fe43995225858247de33891f70e6d195e31186568f9f1f3c2ff478f8fba1e3a911c7f90f2d48863fc87d6a43f1644330521d816a0aa290dc62b0b36198290cc1bf0a25485e350874305b11e563fc8794a42b1f7439b5213854e0a7c05752118c2618148ef520f850e08e2906c2850475482e1ca84088ecf0e1400a87670fca1a22904c4010811481e3168556a40b18fc19482d6a407189c24c843b08c90f2e1e583c71ee90f2e1e283cb1ef1480638387e50e4d1d4e3f28752a3ff0c6c33b51fd8ee247ee3e286d8a3f319c43d891f78fba1fba8fac1dd03be187a8f9c427080947c62f485f1050647be21580aea3db033422951eb831e13fa8f4c4130865199e3158666a3cf10bc3b587e50f01140666984c519bd13f628080ab09f9479633883430fd61fb43af45a78c4618e433885a70bfd478e18f8676a3c3185430391df863a19da8eec4c90ce21e5c8edc7f90fd14766144823ca3af078411c51d58c4619542a591d38fb21ebe3f687aea3a318543038676a39f188c319857b0afe16042e891cd8caa472e34091c98fae471e3fc87f6a38b03540a651c38c4618e432b51c18896113401951bf85660c9418951bd83c20a1411151bb888213228dccbfd093a2f928dbcb73093a2d72329c6230ca5) (ReplayFast.packedGroup 6 0x17a29ebc0bd017636849398d6ea7ab01c49cb53d3a7320d1a9e8c0b3055134260aa8159273a34229e7c66900e2097c11f53cd851a17aa9a2d34503414f2e1518276a4b3076492c4d3d806e00e46998ceb273a34f29e4c07700ba4f1e9a186b8a78b030407f53c3861e08aa9e0c05927114efe0c9828106714ef60468278a77701a411553818c464e029dcc5e10bd1053e03786730cd609fc15480970166053c9dbcac50192061a9dac06f0ce619ac00d8051009a05440a98189030d4ece1938342a76309f412053978cd24e5a9d7c7150fce1bdc0d353ad8ff61d263f68748a757068407f92e50df14ea63e28718a74f1c6c9d2c7a70d794e8e20c8434a74302cc13682a8a73f090c14b539d80da02cc1369322a737071428953998fb61d8234ec69d0f114e5e0f0828504814e566c793938cfa365a9c8c27f04354e3e32a938d8ce21f643f687eaa7170244930d26100b91a8e3518790a71309fc92d53878372144a9c2c33d26ff0a049bf5383869e0cd29c0c6330ca94dfe14785eca6fb1fec3ccc7ed0f314dde9728716a6df17442f5526589e23a3a42ac66924ca27b442a89ff064e067c1a2936f0ebd2156932937710aa36bc1a88daa90ab4994335866910aa06240db814ea6ef4ddc07d866913da185c30583230656276418082f88fb71f743ed537b8d9202429bccdaf24e635f29bbd26526ea0464334926510aa19ac6b18189029e19a40dc8a38a4cb19a44f6867324ca0c8c193832b13fe2764180835ca6eb35e49b9d2731b55499633489ed0cd628c4514863d09e21a0c3fd87ed0e9249923c6c7ed0f194dbe3f6874926dd4dc631482af05814dbe334926513d94db62028e86a6d309047215237867e19a491b9368a63f074498f9274a6d719a493a820f25fa369291bc32b0cd20c9c5ab4747868648dc3a3536986522d129b3c2af057d4d8e037866926c54d960c9833ca6c708fc11e802d01522b129b0c58323a949ce0c89272a6bb01bc335935ca6bf01bc3358037007234346a2935d819205cc0a8530785660cac18a52d781624b5a932c315055e270a3fbc7f90fee491a931c623055e0c543a387f90fae1952413cda50b5e36da279c4f3269514062808cae89e747cc931860b0c2e0a3c19e926526ba0bec93992db0ce60a4419c8363067e2ab433589991346209c9af80af0376071c98388dd0a0613cc09b8dbca6bf1044938535d851e498c9328aad23e619a49ae85e5043a1044016929725b60ce419f9270a6bb15bc9adc2910be1498e932866b0336498c73c5359891e030499d53578856140a9aac36b00294d4e0cb82e306794d460649296a4cb0a442f6828f252a19cc9a68193033649940c081230a1a2692932c8dd0156025c04e9351193a4d4c9aa815924ca379a9aad2651b794d4e9328d1e993b025c04e8c9ca6a319ac3348d2d269f023c00f804f080a1022696d34f1a5a33ac0ab8cf29a5b05840ac8d2ca69f34bc6cd815d19ed4cde3149336a69b0cf41808338a6970a442f65337855e4cda34ac6950d8e1c3404885d704294cfe116871381224abc38a46918fca1c4a345c0910d8a1a4438586c10d161c9c99f4a7980e20a1c334823d0482090c0e58a78a67f4cfc93a53498faa1c2a9a3c0ff1ae54d1637c93438faa1ab29a0c5af1c554cfe1638335267b0cfc14c533b81224b8c08353398cd6123c2838e32a66f0afc9138314a66b1fe43a3533381560cf2998c629057e491432a52e98e2a4ba414a532f8072016a996c6170c16063494a82fb06794cae2b48e2aa6531f9c35b526fa4de0a52993c2c724e94c962b48da0a3b717fc33891db0f951a9e3538682a4f3152c3d6c5ff24f21eb2991c04d011d4c8603481d125f64c7e1168709263b1f9c38a52e1a5c21c2a98dc1bf06c54c660488079262f1b043f286b4a62b094414a5313806e1a6402f82110d52004c345876b07654c463ba869d81221a7436546998e0e1c3c34586990d521dcc96e530f8d8a0242986c0910d821b1434586910d521dbc96ed2dd00bd4c2e04883b30d8a4c263ea876ea60f065c19c833f260b49bc14c53038d161b04048530184ce08f297fc72f05294bf60e58240a5f7074410852f986d6123c1dc52f78cd6141a97ac02d04814bce1438240a5e316bc1b584c507ed49ce0379272a5df1b5c07f52ed80b6000c07f52eb8d6e4ba63f38728a5cf4b8c04852dfa5be0242972c7d50dad4b8e36b92e18faa1b1296fc6950d8d1cbe34c872ea5bb001c1d952db80ce01a46d252d9809a080296bc06d02f2327296ac7e50da54b4e01d92c780b649b60489261a4da1aa292cc28b00b20b8410d4e7f8f8a1b92700c673012e02c492c486d9c020f0c65b42298ce619a411492c700da21b4930828b1cfe09cc0f082409cff498495f8e7ea5a3157c1dc52cf867e068295fc34f05c20cd2930c86d1c2e38e40e692c700da4afc11492cf1cca0a041318e5500d2498419e8339058e0d3c107870b0faa2ab436280af08220242930c229258e098c72a806903363afc21080910d8a1a443859275058e498419a46958d2a1b6407f52cf90da385c71c81cd258e01b411482430ce619a41488273050e090401692971b82019c53c82870cd24b1c036824100464afc2088421015e066c75f4a79812249c4362833f0d220cd438582c7041d21b696382290486099c1368e551cca)) (q (ReplayFast.packedGroup 6 0x8f4121803700ed47a6060806725de04ea712c19f01fa19cc1678daf00ce030471281550306068437c86fb0faa1f1435686d70d8e1e1c080809123d20e9402e51e9807a3a042038e8b23d23a1a712c0fd059e36bc033936901f6025c04e935d1d164f5c01a8037007600f46868dfd1d02023c9ce8243080e395c743841324e134be07e833f1a5e0b1c19a8e25059e36bc033935d26d23a2c9eb8037007a343474084071d0e104c936d26d00c14f5e07e8daf0182019c055809d0cd619a402e86a90fca1a2400a8365080a0dac74353698152027433481cb03a24da29aec3c91d154bbe37087e70dee068a712c33f1a5e0b1c19a83291c4534be07e92851b42019c9e286d90f8a1b1c69780909b27504c6f74cf7806e33da697c0ab0152184c30586690846108471c8e330bca066c71183411c3a4f8c2bd4cf782b201da3b5c7c50df6068a07ec0ab015202743358669032606540c493f91b2603f43b58e231c66371ca0d8e251c364d8c1208243005a00c40a8840502aa38ac0358cf706823874a0493e50f8a33fc35d807699ef506c0d093ab0df64f5c3e28d370d764d7403b8cfe8ed7364c0c481950ed634bc2108cf69a5f123c28788c099ef03f46c98d2f01221b1467b87d500064bba67bcd9303124f546e581931c8603f404b80a9013a19ac36086c50fca1f5435a86f50dae03fc9fe80b9067e0d040a88e3d02aa0aa467b824300ed34be07e8d931a5e503600192de9a5f03f46c9809d0cd634bc0a892cf81724b7a92dc6c7012134be6978155031202443608cf70fca496c37a824703463732697c155259e024467bc0fd1b26062436086c50fca1f5437a86d701fe02ec0d18cf726ba34ba967c15527aa062403a925b0486092c04886c10fca1bd496781d9276a080292dd31700ed1dae9ea80fd1b2606240ca8193012e02a404e866b1d1e379c72880690ed6024436086c50fca1f5435a86f50dae4ff407f833f068202e400180bb1cc605446ab82a902aa4d7412180771a3d1dae0ca84151d5d03f66c993f9032a02ac05480a3013a19ac33482c7281a38cc9ea8e5100d2496c708803b039e4b4c02d86a90fca1dac344841b1d421014018836506de088c00a8e990abe03f41e183b4a82b16bc750540da7f206240c980ab015202743358669281a388c6e384212836389470d93630482090c016803102a210140aa8e2b00d64f6c3f386b700ee33fc9f28e1d068249c2712d3f90842364c0988855015602a4334806901221b143ea876f1c4a38ac2d78e39282a1792a0dc037007233fc9ae8d369c4b4fe42108d93015602743358669080a0d941b7848f07620f0c712540d88425032a09c03b00b55036a09803b281a1dac3f294198d52016aa09d40d0ede1f5436282c7282601a4048541786820a62436c0ab013a19ac3348e07080a0d941b7848f10da0ec2a09d3d524b637caa06d40d28254b4605580a90146027433586691d0e10140188365091e4b441115413a7aa0b1c0c48193015602a4051809d0cd619a410d802d0062054420281551bbe3a1c723806901221b043f286f506520682a06d3d5058e04c442a806b281a16bc92d92d31be5496e05480a324b550361638d93281a504ca0ac55f25f1504e05580a9014619a411185e503b2385aa06c06b25a54e4e1e183b29b2749cc0ca8d8f0842064c6be93f91ade4f546b9806901221b143ea876f0d821f943548d932725500e2af821c9b2702ac05486690bca4ffc2af8d93079e4b729ffc0ab015219a42b785e4a7f3065493980a927f250346c7842128064ffc04886c50faa1c2c97ec0a9013a19a493a820f25fa35caa01d273032650346be81891ace4fe430b860b04160bfc339835f1aea0d0443f9402a82302a404e866924ea083ca07d2fd1b954a1697687a70e1e083c0078005250950369fc819501520274334940d25da1e9c3879275041e4bf472852ed8d621b6c976540da81e5032970d2e10425503e9fc92730326185c305820b05fe06240ca84f10a1e2dcaa06d3f924e6064c30b860b04160bfc33589d0a81719ac1938b3ca8131bec36c809d0cd603fc05c8151280f05540d154018cfa39529fec09d0cd603fc0d080b927f94fe69fc9400a54f024495381a6a80306240c992730ce6359c6be940106be395c1a094030656220aa01d2730312359c0c98d7d068206546c7842126095006939940119de00dc0ca8d8f084206246b380a927fe024436087e50dea1ad404b809d0cd6500c0a88155034201dca02c33f04860aa2a01d2730312359c0648d2902c201e2a00d273032a363c21080a927fe024436087e50d524d749978d28a7ff01a40328d7327ca33ba9fcc193059e4d7c02d86a90fca1b0436993f8a7fb05540a853f98326065474793f91a8a02ec9fdc48f02014fe60c981951d1e4d7468680650842024272bce57059e35d2967c097015219cc13c8dc5259e0aa29fbc28126c94fd60608069061e0b3c09d93c527e74b9437152af802a0244957868ca7e31e9c38d53ef85c64e0a9f6c2830bc94fae9f58dc0a79f076c9e753eb861e39523acc0670eb11da63ea8768a7d3080c10393e783b609da3bac75b0ee94f96036866904c608f29f1c4230bce38e23acc32d02761d643d386e6a62f4c5c04853e1809a099c9efc1db04014f763f393db8d860242958c30f01224ac409d53d98506) (q (ReplayFast.packedGroup 6 0x395e383818b032e1b2407e80a9013a19a472b8e391b8237ac7488ebf0842019c04886c10fca1aa49338e550482076ca098e16a4cf03f46e080670842024436187e70e2a1b840558097013a19ac334830f03a208ac1219267027e1314753840506de3a6c1e192b51d6d395e38381970d9203f472b8e331d1e36f49468e51061e108c9468e5103a203f46de806701560274335866901221b0c36287e70faa1c543b782310b5e3a84202836506de15a49c98e98a51b03f46de8067015602a404e866b0cd2090401881cb080a3a8420f941a9caf1c1c0cb928d1cae4a740cb867d26d14a76212806728354a36383819701fa19f46d7526b86824c1272bc67d1c4535d62b493929a130f2421743f5a5e23a1a168c5af07e90b2616882c923b51c3633586691baa377c18785af098a2f2a383c6c90db203f46b18d6f1b1e019c38684210e0e506c6cb47078db203f46b186c91b1e02ac33480a91ade108438680670bca157c90046c98db206646b7819b1afa063c6b3860b015602a430986690e0e0d046ba86c91a11325620980908d931c3407e8d6300ce325438787a70d92108c0484c958652083a383c6d9033235bc38680ab015219a438382110abe17942b48d968e1b02a404e8669039607441208d728e0f1b640cc819b1afa03f46b18d6f0e1a1c1c3f28727192a0a6472b4c9583321b6407e8d6300ce35bc0cd8d7d0e1e1e9c36480910e161f5438b86bd015602a4309860b0cd232546b981d1061e08c42ea8d099b2e33dea1185e4992b03f40cc8d6300ce063c6b380a9013a19a411e93e5048633dc677470d80ce02ac054809d0cd619a497e870f0e161e9c3ea86c90eaa0244196830f1ae6090401884051b0a104c6c446d98c2e182c07d8c951a12502c36c8323059e0bfc94e926b0e1a0b3c19180fb01fa06749ae80c1059e02ac054809d0cd24a341878d2f0426083c2af81cb0bca0904a004d2f8cd61c3c3d386db020e13c469781b316f54dae1679284a6bb0c8c07e819d1cf2398c1ac8d2f274a2cd2935cc951a12502c36c82cf01f6185c305832305fe4a749ae926b0e1a4dac75f470d859e1c3494e536b80ce4dac728830f138d4dae05580a9013a19ac3348241047a00c4121840524e2107c750526b859e4d7494e806701fa02a404e928d0cfa19a493593eb048608f29aec0ab015219a42f2855f1b36084a94ec0fd015202749ae936b0e1e1c1c3d387e50d921ac4393867d1b824a7414c8da6a53b03f42f38db91b7e105c1ee80910002017a946c66b253a2cf236cc0fd0db236bc64a8d0926d203ec054941d2822502c94694211d2250946e68e56a84b02ac33480a90bca184c30594238bce15eaa10c0fd1b5e019c9b48425283715a4900d27b0421373605580a90cd217942af82111b37480414c46d9815203ec64a941d2822502c68480fd265a366c6e686d8a81f0a8c8f94dcd81fa366c03380ab015202743348dd1069e3734a0d8deb0bca157c14c872b0faa1c2c10892fb281d507e1208dcaa83737342128a790d16372aa05cc9501f603f4054940b283a506c6d7932d1b3550760c7819b1ba9506e05480fb192a502ca08833f1a121b649b48067015602a43348e8b082e024436287d50e1608442af85e50ad23a423e6c7ed0f9a17fa946d36925191b666848c9501f602a49968335058e1b62a08ce8f265a379aa05cd0901f6185c3058323059e0bfca0453a580ce02a404e8669061e04dc7288241047a4f940e582431a3e083c01b8077274a1c3aa04c327138d1c36167818f0db34f1436c87c50e1a50429fec24304554fe63ea86d727894d766de818f1b354a762788b3a9a13325407d80fd015602a404e866b0c2e182c3348da11b8e4cb40c782ff1c4638cc6848def098a38ac2028031091e090470d830f1c430ca459d4def8652502a684cc951b8e063c7198421015203ec9968e230c2e182c17f80fd1b42019c055809d0cd619a46848e1b048208f40188243080a38ac2628d2f054649c470e4d2f8cd62d3c1958b969a1332546e3818f1c6602a407d932d1c4603f46d0866b061e34245cb84f11729342664a8dc7031e38cc21081ab1a1238741ac8e209a1303f46d08067012e02749388243048e091467f93231bdd32566978c951a124a749ae82c7270638829aecd2f192a342407e8da1278a1b4c3f286f5034d4a7664a819b1a5e342405580a90cd217b42f285f11c66067c2c98e2f0a1e123c1e48c289a13066c68481a70df21bec3ea87c50d5a1b5c396805b0006040414c848f1cc537e61218c9c9a134a14163819b270639e46848df9282634de35687d50df2069a684c0fd1b56019c684929c992b32549428d36a5df0a8c1af4d37992a03f469780a91b42388c06093c525de4eac36b8cff02aa055c3ea8d370eaa32749fc8e1b1c4b0c3c1964c95833e03ec07e819d09da34bc0548e251b42388c03382d305964bbc67f935d02aa055c69b8c9d04864fe470d830f192a4e746f781cf275e08aa64ac0fd1b42388c70d830f0486019c64a86731c3a0d7c57082c10e7a1d944019271084619fa9fcc24327ca099c70e8def052700ec14993e380b64f5e9a1872aa6bb4bbc67f80fd1b4234bc054809d0cd206848f486fb061e1f1470d872d047a4f9412182931c394bbe07e8da100ce34bc054809d0cd205640d091e90df60c3c3e28e1b0d76) (ReplayFast.packedGroup 6 0x123c73c486d82aa0b2c9d285570e0e03f434e93d525b63a446ea815702b202446a28d0d0d864e7464e87e71bfa090c34687151c690b2e9d285570e0e03f434e93d525b6028c19180910d861f9c370871519f60b2c0c5818f1a2221b468f813b1a7a003c05e80c1045634a41218d2d25ae35ac1258cee9a3f1a749ea80fd27d60c3c94e4d11a5b634440a080c1272934469f5830f1cc521b60aa80fd0d3a4f5496d93a50aae024467d82cb031e062c36287d50ede1b0c3f387150dc21c1c09b8d3d1a2235246ab8d1f1abe090c115886d039e35aa6afc0ab012e02743358669269d355e9ce8d1f9a3e19f46924d4980ea057468f867d1abd344605180a9012e1a7407e93d525b61c1c9d28557012233ec165818b031e34f4a0286c50faa1dbc36187e70e2a0c8c055809d0cd619a46968d491aae21b41218c9d1a2250a4205486d81fa1a749ea92db045608bc0e78e171c2216bc4364d498d3a03f49ea92db274a024467d82cb006e35241e683c902423aaa6a4c0fd0d3a4f5496d93a5271534f67318e549a5b185c3059389023e0be267dd3a50aae1a7407e80ab0152028c04e866b0cd25084202941106de36ca165ccfb059603f434e93d525b64e9404886c30fce1c54370830f0276004400780c10456090ca1183cd07923aac6c48117017a354267dc0fd0d3a4f5496d93a501221b043f287810e1b342472542cb81fa1a749ea92db274a024436187e70e2a1b8438380970152028c04e815505961c346968c9b061e50140a0800f017a08ac6a48243009e023a64dcdcb02ae34ea386c2cb02aa03f434e93d525b64e942ab80910d861f9c38a86e10e0e025c04e8c9b061e509c0a0870d0022003c6ec822b0486023ca1183c91a31326e0aa80fd0d3a4f5496d93a501221b043f286a90e0e392c6e583c902b2340c9ce8df30c0700ec02e42cb82aa03f434e93d525b64e942ab80910d861f9c38a8707052204dca13870d0596001401d8d3d1be633ec6fc822a859703f434e93d525b64e9404886c10fca1aa4301850f0332326c1658de31b8b0f2402e42cb89ce04d407e869d27aa4b6c9d280910d8a1f5436b81571bd634a422082ca9937180c28781990d3a4f5407e92db0aae4e9404886c30fce1c5409b87070d8a1f54a13870d09ce04d40aa86d70d821f943c08d571b8a12341658d091bc50b2e07e869d27aa4b6c9d2855701221b143ea86d70d821f9437a86a9278a01740d382c7079248dc75b8e4b1936168c2d682ca8c0719ac27e86029bd7055c0808d289b8b03f434e93d525b604046abcd7319de35ac64e81cf27f91c360ac8dcb1b8a073c125822a8c07155c9d280fd0d3a4f5496d8091026e04d40aa86c30fce1c5434683230156028c04e86030cd619a430a819d0e1a055c0ac8d57018e376408b8deb08ee0e1c20280330816072c64e801504860dac1158e469bd7031c07c4d579abe19f46ab4dd98d3a4f549d2870701fa4b6c04b80a90146014c0258d03280a3442386c69d27aa155c19193a50e0e03f496d80ab012e02a4051809d0cd619a46f58dcb1bce50143868dd928530dbc202542782aa1a7407e80a90146184c30581d9273a0874696857500a2162c103542381fa1a749ea92db274a024436387c50eae1b143ea876f0e0e025c05480a307660cb62af822105520b1c19f832ca80b024436387c50eae1b143ea876f0d861f9c38a83c306ce0ecc2af821d0442072c163822b280a0cb268fcd8f1aae347c060815d0275508634e93d501fa507e42a88271b81506e19281a0a8231b143ea876f06ca00c41e1940307654ffe163821aa74b155c21184151d6d155e383869d27aa03f4055809d0c0619ac309866927fe4e94210841b082a3abc7258db91d663a7c0c7819b03320f3c2028de31d1636241b7830f07ce155c74a840f23d22ea40aa8545273a382a9d2c69d27fe03f49ea92db274a3acca05c3c92565500621a8eaea74b02ac34e93d501fa4b6c05486690bca157c16946cb8d9602429c9d2db256636e29b6d41d1d1e06346f35369a3ce0eca9aed2bf1af14c169a18784a5fb123c08091fd076d4bc62d783f2a5a30c3c008801302820fbc11842d3879e4c32165c2d30596476a94ec18f1cc719f47284e578842024436287d50ede4b44163848f267538d634e93d51c8603f496d80ab013a19ac334803b039e005411683650b5e4db2383c7070bd93876211841b1d4d371e74781991af91c1e34e93ff0be11b26048926f0d821f9439394171c8609146fe469d81fa02a404e86730cd21b24383819703161a746d08dc71c4638cc21080671c6a0d7c70e834124e2090c11e8e1b0a1e0c3c5cc4e358d3a03f46d080670d9238cc21080910d821f943c08e570bce38d471786d987ba10d234ec0a90cd2395c383818b0d92027436c869d1bce509473183411b9a072c0e882411ca11a7605580a90cd2395c2f2855f01fa0274335869d08424a34120803103961014900806b1b6d4a3696d8da524cf0744900469d815602a43348e570bca157c383818b00ce1a7493380a9013a19a40e581d1283d1a7605580a90cd2395c2f286130c161a742c0857a9b7f179c759469d80ce1b64210926b01fa395c6df80670d3a4a326dfcda70bce36fa946ce57284a342472f46d9815602a43348e570bca157c38381970d921b649bc93691d1e019c933c4212401)))) (q (q (ReplayFast.packedGroup 6 0x8c4007813a85970b242f682c90842019c165889101221b043f287811a123a2c364d2bf1ce50b2e16482cb0d92363c039866b0cd202b4202836f06ca108403380910d8a1f543b78d75050217b26bac2c91bce388c6ba8e809b1f01cc3358669015a10141b783650842019c6c780909bd719f475b4d8f8cfa1b143ea876f08423a6c1e184f107611b26164842100ce1b246c78de701221b143ea870b0d821f943c08d0901fa38bc74581d10ad20cf416382149b1f0b24448c0670cfa22426abc0b3081d224621080910d821f943c084211a123ada364c42100ce03f4364889127aa390c145833d058e0bbc9ac8d7291230b243648de7059601cc21080670cd619a46c78d57015a0a1c2028e2306de15a44488e809aaf363c16486c91bce0b2c3348073047a090c210806701221b043f286b51aad379e1148e908d931b2405682c90cd219ac1658073080a0dbc210806701221b043f286a90cfa3a6c01e83c300bd1b2616482cb0842019c04886c10fca1ad433e86c89aaf17b49f28d571b3700dc03d4d579a3233fc1e4856926191b2603980670cd2395411e82410486076c70b92bd007601ec69242cb898a108403382cb1aae391c3648e8705160a046cd46c9898a0b243644de385fe046417b4d5785920b2c2628ea7050e355a165c42100ce0b2c0484d578cfa3a1a165c2c9098a355c72380fd0d8a1f5436b870b0d923a1c19e82c724ea0b2c7154dc7823239ba6abc2c9098a3a9c21080671aad366e715868b1cb5360613f85ec9aaf19a40389397048238ac0e5932b24011b2633e8ea6859319ac33482c90d9201cc214840506de3a6401e83c31aae3aba6b5d3430e2d355e0338415271534b620d82d29a1b104c1b58c9987920eca364c2c90d923aba556cd9b24e91b261e482c90d923a82165c2ef278a0b2a364c41300ce4aca164c6c9051e35ac364828d050602b404f84bd0986131469680670cd619a468682c9080a0dbc68f8e95084200f41e1938a91230f0c98642c999323a7c72d8e2b082e074404892010d821b0c36287e50fce1f5439387150e160a54118820f0b96147416446c99a5a03f433586691b8e17943648073080a00941b780af081e02c4059850f0be2164c5d383c907863a52364c6691b8e179469686c91b02131407e8e871aae0ce416580c11bb24ab4556850f1121376607e833d058e17c42b7928b1c552ab6909834f1559371e36484c500ce03f420884291d0e355c19e82cb058e4d626c0c4c500ce36046a48d8f9a3e392a6c0c0fd0cd23a1c74f8e470672105c0389397047a38ac1518a791cb51b2619180fd0cd619a468682251b0201cc21484050bca00c4012801f06de02bc20780b1010a02cc2f8858b040a019c2108d1f1bc61b2472f4d81898a019c74f8d7d882e024436087e50f02105c6844d5f8396004c0e883b3280638aa696c1370272357c6968d81051e35f47474d819b1e03f46be8e8f067a0ce4163833f2756379c94a8e789a5b34b40338d81051e34447454d818cd23604039866b085210141b7840f003e00940188d491a5a357c09c80fd0bca02bc2af8085016617c42c582051b8e347c7058e8b1cbe375612284f29b8f392c6b9842107924bf26c0cd2d098a357c09c813701fa0b2c743828f067a0ce4163833f2756377c94a8e6e9abf04e46af8d7d1d1e0a3c9a98e789afb019c334830f1ca201c41448d4904823a840e581db1c2200ec75784131af3024436187e70d1a4d526afcd2d1abe0a3c6b5cd1f1d15357e33484c51aae01cc3358429080a0dbc207805701fa02bc0598d1f1d164d4c7004d579d0e0a3c9a98e6e9a9301c43348289048200c43358429080934b61878d0d88421314033866b0cd234340398429080a00c468f8e4b0512090268fc0671a230f2495a4d0d8cd2391c74f8071051209041e481db1c0e024401d926099f73afc2478d9699df3adc33e8eae90db09b496c4707800e017234ec67d2829155e69e8e4287eb19f475042cb9b1e13146c2413588263ada099d2d125e103f607e869d27aa4b6c9d2813319f60242099c2cb0aae1a749ea866b0cd23444099813517960fd40cd8e431d2233bc2d78e8687eb19ac68881330cd204d45e583f5274a155c07e869d27aa4b6c309860b033a08a404885d30e0e2f2443685750b2603045d283c91b1104d6688813307ea0b2c09a8d0d033650748f48d7c9a1b4e9407e869d27aa4b6c04881351a22343209acd11026a21b2688c3f50596155c34e93d50cd619a40cf818d26da390c7488cef1afa123c74385af098a31a2099c133274a03f434e93d525b63444048870787ea0b2c38380fd0d3a4f5496d86c30fce1b8409e80c126ba35f2688c133274a03f434e93d525b6024416586c10fca1bd468681a32839343636287d50dae1b043f286f507ea1c1c34e80fd033a4afc6e88d0d03424b349e24d0d87ea4e9434e80ab0152028c04e866b0cd2363c2628d85080a50441b78d8087eb0b2c9d2855701fa1a749ea92db01f6065c6e38e431d22024436187e70ef20fd4677c0fd0d3a4f5496d93a50596024405580a9014602743358669080a50441b78e8082670b2c2ab80fd0d3a4f5496d866b0cd204dc099886d033e062c0c6936d1afa390c748848f18d216bc72b486d90da066c43681970e0e1a7495f93a501fa4f5496d80910d8a1f5436b8d790202) (q (ReplayFast.packedGroup 6 0x840648e9b05924de46d7935f082210a42158e871d1e0dac748414f85060b2407e86730cd60fbc93083ef1c6610541e48cf705924f5402c80fd1cae484c05a82a5029e4e4a1f7c3ef059203f433580a1082210a49658db9257e3a7c939815300d64af46c452cb859210ac214841101420fbc14180fd0cd6382c7038db71d4201a493981531b0a4af605c848f177a0cac99d4e0b8822357a1f7c283059203f4339866b1c160fbc930cdb9246f01bc95281530042032474dce9b015d0fbe1f78eb780d23442705c2c9085610a420880a107de01a407e866b01221b143ea86d71d6e36e495f927302a6382c6c44eb7859203f43358d5f1b6e3a8493981531b0a382e05c93fa87df0a0c16480fd0ce619ac70593d51c96369420a806f254a054c06483ef1cae3a6e05980b5030d0fbe1648da524e635cc335806f01fa054c0648d3b00722154214842b1c0e39441f78e918792123c72fc05d0762388e95b86a89bf30b2407e866b0cd236bc721806f1bf1382e67b8283014210a47058e0700d6104416480910d8a1f543b78d5f1b724afc95e927325f23622705c2c901fa19ac3348da11bf2386a703c2c901fa19ac3348db71c8e37e697a81529abf01aca054d5780d64c4468642c98592355a68cc341172d1b262838e8e8593346436482c90822232c68f841b08423a7c6af8eae9a33355c1648e230e1b352470342c98d9217b41648d1f0d9203f4147833d0e1a0b1c0338e2f05de232c6c49359257d1c366fc870d01fa0b24147833d058e0ce419f8aac8e1b0b241478df91a3e03f419e82c706720cfc3348e4b00e24e5c8f982411c5e090c0e592ca8593355c68f80671bf21c3404886c30fce1c5437092611d16347c36482c900ce19ac187888d028204fc00780bd02aa08ac1218247048a354468c8e0b1196014404d808e9c6b4d0471c470d8e1a355e36485ec8e1b355c68f82c90cd61c347454d579bf2347c3348e2f1c963a2c0388289048208f40e582431aad37e668f86c91cbd37ae18782cf1679355e03380910d8a1f5438582c924e2083c1638dee919719a471a470d861e2792364c0fd11961b2420a84110836355c74f46c99d22232c3648e91119609fc033870d1bf23a2c75b8067119609fc748870d1bd637e633485e50bce157c74d8eb3079e4c2a386c067246e024436187e70ef23a4495f88cb0592019c3868df9084e38041688e9ea57f10ac75752379d220b2491b8e8b1d2237aa930d3d51c9548de03384291d3e3afe1b58091246e1b0a75bc0fd0cd6141c6fc4e3380da01cc2054dd18cd62f12386c6c10fca1e0438648cb919637442088cf7084608a2708c6230d3d37464658dd101fa0a0419c833f1c21374607e828106720d3c9568dd09c23019c9534d938cd619a42878c8398fa174c63d4bc9a5c20242465cd1f1d1603f433588cb0822141c5e4842108463afa5e4c41119ed232e4658d1f1b260b2433586130c1619a405080ad0856109c7008e2f1d3e15fc2b48c83179216bc1938e11181236fe151823c919736fc67b8e331b7e33dc68f82c901fa19ac309860b0afe3adc2b488cb17920c3c33e92611ca136fe68f8cef1a3e019c2148e9f1c5e0dac04886c50faa1dbc95e83b3079e36fa95ec5651b7d4a763f38778a52b01c413e80aea4c309f4930528b81221b043f286a900be001490052618cd201c411e9257854a02ba719ce330cfa38e267fce1b1aea33fa91bc7e70ef20fc28f4cd750815326e05386170c16326c088811d05ed326e05680a100ce19a401680b9018e09040a0813d061e326a196c09125c60402164c2c90cd603f419685069d57017400383b09d370d941b58e9f1d3319ac3348e9580e61012196c2c9085617b407e80ad065a3a547458339069e39ca74ac4111d23019ca054e81859e398e2d78b449caf016413f80ae99ef184c305866919ed04ce37087150ef204ca71ac28d1cad357e039866b0cd2109c202836f06ca019c7178e9503a200f41e1805f0d521f943448015017a03046a88d89022a39ca196c66b059203f495c832c9aaf01cc33586691a6f10141b7802504fe355c057432d859203f4335832d0822141a692c341173d1d5e69b8060865b0b2407e866b0a0e349403380910d861f9c37087150ef238d40998e6300b2174436287d50ede0c3c0568e9f0792357c11582430bda0f2404d80ad00b2019c04886c70f8a1d5c36287d50ede1b043f286a90e0e0cb464c4e639c6a349403380910d861f9c3bc87150dc204cc715932b24cd04ce03381329caf17942b785f099ef0a0c67b4e3580ce024436087e50f020b2468480fd0cd6141c700c42b1d6d34961648e011a49388e20a8e4a9c0319ac07e92b89a4b0b247008e1d00ce024436087e50f023494386d3d50e19364e07e92f69a4b34941648d931c21385e002805a9b27019c04880fd0cd6385c6c980ad0a0d364e03886c10fca1aa4334824103b6364a70bc07101fa19ac33485690a0e02b412081cb2401384603380910d8a1f543b78e471c3615a46868e4a9a4b0b247008e1d1caa019c04886c10fca1aa492b807101fa19ac334805f006e00ec2838d251c2e02b49804e078836105474f4e018cd603f46fec42b0a0d0b2e167933a85930b241658df980ce37e475f842301221b043f28781280137e61e48eae9be715fc6c7c56917b135d613e93e49123) (ReplayFast.packedGroup 6 0x24e2260c669059e365c6948d8e897f0c3c07e8669197632ac7408ce6880b053ca0f86170c160b2417f8e431c8e386c6b982cf061b395464b866b0c26182c334857f104e2d0c5bf8b8f061a131c25f86790b5616848ed414f8c2e182c16482ff080a36bc6db8da51b42358c16788550b6216a4649866b029e36f42478b3b16e219ec18584c0880b0b24202814f0aaf185c30582ff01fa19ac65d8cab199614046f544058c2e182c17f8e431c8e386c6b982cf1ae619ac0a78e51091e13145b842c985de0b24202941e82674f74099440581fa184c30586691976332c6698ce7061e16bc6f942c999ee03f4657842b059203f46e38cdf05920bbc262842b01fa19ac665830f178a046c28542c9859233da177c0fd197d0b26215841125b6024417782c887df131473c42ef8856143c07e8caf01fa332c07e830f059714046e842c98d8e1f143d286c30fce1b842088e431c8e369472884c509ee121464d8e4e829f10ac67b40fd85960b2467782c905de03f40a789cf05930b2c03980fd0cd619a41648153005e101405684111a990b2616583ef029e0b24309860b1b42369c69b82290afe108c2b4928d109e29e2165c14f0aae03f4145833d05c20ce402c86730cd60b2c03792a502a602e41778363037602bc2088695012201a40358e068d2b053c07e828b067a0b1c36287d50dae03fc0a780fd05160cf417082c926e90bbe335806f01fa054c05c802d254a05540a7828b067a0bbc1638339067e4f5402c92ad246e372c04d841100d24aa404886951acd273e145833d05c20b246d5468ba77e4fdc1a782fa8aaf053c07e866b0cd234ec0378153005a4bcc2ab814f0592215434585d504511a2e2ab84110cd634ec03780fd02a602e49528155029e49cc1f78669051e179419c833d265a0cfc1638dcb083637646c245579a76053c6a682870aae01a40358e468aaf0b2442a83ef029e34ec6a68287051e155c11480910d821f9435489cf0b5e1a2c7154d4d8cd601bc07e8153017200b4952815524e6053c3348339067a4cb4120833f058e372c03480910d821b143f287d50dea1b5c0d080ff1acd34ee1f782c91b4e36dc6d08d3b082636e269dc2c91b6e01ac0a780fd012229e436292bd1b4a1f54147870b264e0cf21f7c14f059203f430b860b05020ce419e834f26e60bea0a7c2c901fa19ac334814f1b5e01bc9398153005e02e41f78e87080a02b420884271bf201a469d80909a8b10ac46546c981221a5636287d50dae4ffc07f43ef829e0b246d7866b00de03f40a980c91a8a4cbc35487e50d8201ac0488411083a1b220a7c14f07de1a54677ccef0bd934ee36086c50fca1f543c086d71a1236249fd8eae99df10a4465469587de34dc334866b00e603f469d8153005e101434a842719dd34ee69b82c91b82368499284231a763a641b78db307861a6694586991a7b002c1084d3b884e3a6a69bc2c901fa10a46a48e99005e0dbc5628db325b600f41e1805f0d521f943608091082a36e209ac41f026934b612182949a5338d46cb45579cb638f42d78e6487df0fbc0a785ec8983130425d91da87df0fbc0a788cb07de0b2c93986170c160bfc2ab82891a5238ac9b58d849a530dac20d806b0cd601bc07e8153017249cc04886c10d861b143f287e70faa1aa434686d70e16273c6948d6f26720402694c66b00de03f40a980c9017249cc0e88015007234a467dc2cf24e9273e335806f01fa054c064932f1a75155e335806f01fa054c01692730cd21794120855f0a0e155c7158d851d42123c16789ce8aaf01ac20d8d571c96499c71742cb859236dc164841b05950fbe0568669014219ac07e83ef02a600b412080c9014e155c10e855f0ade49847598e4b1d3e01a46964557815a19a4050866b01fa0fbc0a9802d0482032405c92730822155c03480910d821f943548cfb1c164cbc6a64cfba65e35421f7c2c9082236dc165cd5f1b71053e164885501fa19ac334814f059636bc6f3806f02a64d7c01783ef00d216bc743840508223a2c34ec3c927150fbe1658df904fa390a165c14f01fa19ac33483ef05964f5413f9237257a01cc69b42cb87de03f43358507029e0fbc16480fd0cd619a41658073080a00bc5628e908597053c1f782c910aa03f470e8e9b246e09f469e80690d3a19ac03780fd02a602e49398d9719f60b2c71c52378ce619ac91b52bd8592507a700c0692675372e6b993ab1b950fbe1f792bd015a0284164885501fa19ac3348e01084e36e474f81530b5e00b41208e4aa57b053c1f78cee8aaf104405680a11c0e386c6b9806b059e0244971934687df02b405380a1029e03f433583ef02a600b40648695043a157c2ab842724c30f2420880ad0142355c7038d4d00d200e49c54557829e155c1f74695815a19a4050866b01fa054c0168241017249cc2ab84270d2938d62d78d728d2b104416488550d2a209c03480910d8a1f5436b8e350ad2365c679c2cf01fd1a5620880ad0142355c7538e2b1c0e1a546c24557815a19a4050866b01fa054c0168241079210442ab806925651a5603481d1059e1a52413ce550ad2386a1f7c3c908220fbc9ea92db25650fbe1648dc10792104442a8da10ad233cc413842707dd33ce1648d75262633ca74dc2c91d2337041f7c67d1b79053e16480fd0ce619ac141814f1b5e3a2c03792a502a6))) (q (ReplayFast.packedGroup 6 0x47c81640918eaa1df487890ed1e6a42048258069061e0304372814102760244854834102ae40649d7804b00d208c411781cb039e090c10090c88123139c0aa84b700d201d40cf80b114f21c5c38a87d50fce1ab436b86c3119602448868411020211048f584c90a121e5c88591090ff20f6c374805d007205aa53cc06900da08c411781cf04864c8c86448cb8e2e1c543ea87e70dae1b0c59a81008dcb0c3c03486e50f8a1c64118822f0396073c12192d921911df63be83ef059e40fc8298f03209e019c18781d104621c5c38a87d50fce1ab439488cb282e410a465c11f265e3fe23bec77d1e224a1481f475594f2232c1f7875521e243b479a90811f9601a41878037048e08bc38d87a70d7a01dc0ac815d21522dfe08f90188eab0b3c3aa903e9197232c53c80670efa43c4876904b1f960c3c123822f27f21c5a3bec0670efa0c3c0e882310e2e1f54385927496e3063c283477d8efa413a59ac4ef012129e687f9143212e44a47f0806703a2091c974822c919742048438fb321060194123931e904f1de4118477f831e14123bed2851e791de69d486e48eab019c1679053209e3e9418781d1048e4ba4118468b9c4a49d438587d50ea90fbe87a8229859e41620a7c1330c2e182c0a792730d15053e099814f066a503c0a783ef02660a0419e819b255a1de41148d930c261b7e305857e87df1b7c42a81330502053c1f7477982660a04a12833c8dbf04cc0a793831b56053c09992ad0dbe4e0c140833d03360cd4720850f054619ac6e8822715611b7e099828107df0cf40cd938307dd1b1e3ad877e829f155c8f482c7029e04cc140834f0672066c04b806b01fa32ec66f8cbf083a074435bc2a904864cfa0a7d1e9029d054e3f286de829f04cc140834f0672027407e8cbb197e16bc0a78ce68267054c09980fd0d8e334c0358189254a05b40aa929301fa330c6508ca7007e1de403b86b70fce1b0c64a8cd68ef303f4121824726c632fa363c0fd199603f46698153026601ac07e8cc319660d04363819519be107495346c781fa01ac33592a502aa068437d87c50d8e0244208841d0a0e337a3b7c0bb01fd1b4e07f8405a4821b4a0a9c1330262215420293d5026603f46698cbf02a616bc673415380d609fc02c806f0cd619a42f388270abe179410e80ab005a054a362c6692761155e07e8cc6880b0c34099813110aa49cc03780fd1976334c655806b059e053c673841f0b5e32fc9b193cf1aea090c202414f80d603f4334828319ae104c04886c50faa1c2c0a78215039607441208cbe829f03f42f3856519c504ce33c830d0aae0c3c099814f0cd617b44f280fd1a8a1402099c133029e1dbc2ab830f27aa4b6c07e8cd306d603f467385af083e02d413f87790552090c117871b0f4e1df41f9476f81fa334c0a781330ede155a0c5c18b015d1dbe20d840b06d603f466b85e719c60f1c18780b504fe4f5496d866b0cd21de415493a1048632dc0e793c30e2e1f543b783b30abe1794215850113c91de607e8359198d155e0a780fd27aa32fa099c5571d0e053c9ea92db026617b420d80910d861f9c3bc836b119610ac74784c507e1155e07e855719a519ee04b809b0a0d155e0a781330ce60d7c9ea80fd198619ec6a2855682670c3409982cb81fa334a099c14f27aa4b6c16593d501fa339c65f841f02650b2e0a785e727aa4b6c1658e9f1d4a273e20a83c725650b2e0a7827f0cd20b2c21585e50abe179c9ea92db104f03f466b8ce308260dac1e3930a8597053c9ea92db05963a1c74784c51d1e107475f47138e2608c2165c14f27aa03f465f830f0595053e0a786788e1b01c48ec414f829e0c32115c2890bc9053e0a7822b0bd9155e07e866919ce32fc65985af061e3492115c14f0456019c3868695051219a4038823d048649ba25fcc05064e2f12115c14f0c2e182c334822b015202ac2f2855f0aae38ac72388270316063c17f8d85097e3a82413ce4703a2396c6ef83411b99155e334822b015602a42f286170c16209c0c5818f05fe155c0c7818b0abe386c7288d73098a03041678def1a5e084a413c22b029e19cc30b860b06be209c0cc82ff05de0c3c07e8cbb198632cc6558341059e2cd2413c673029e0d7c33d422b81fa08ac669470f882e024234ac0fd198519ee07e866b197e330c6598501061e3462115c14f00ce03f465d8cd7197e330c209830f03a2024436187e70dc21c541158243048e09146508cb700da013433d92d70162329c04780bd02aa04ea33dc30f0cd637f4165414f829e19e607e8cae8b6307ac01945aba4f60852260d409139112fe16780c10cd60c3c0e88b3d042a13c4083c1070e1d0fd625785128597143c07e82ca829f053c186c0fd1995053e305814f015633dc309857f0152027430b8669061a38ac753932b07ea0bfc6c282cf16860c3c1938e471b7e2d521fac19907e90c360a780ab19ee182c309857f1c3a019c30b84bf05fe102c03a8d750b520c34260813319fd130616784c1061e35ca186c669061a0c3c73145a981fa339a25fc14f015633dc0cc80fd19ce19f466f414fa3d2053a202ccb719420104164d31700f5041e3d386db020d053e07e8ccb0c16053c309857f080a507c30b82c905fe0c3c25f8e2b1b0a3a9c99582cf168512fe202814f283e185c30582c905fe12fa263c9250652) (q (ReplayFast.packedGroup 6 0x3a43148cd30a3e10fa6c9d037260610648194d8fa65e018481a83db20651ab63f890d50fe202c40e88069023e3614356901302aa090c05e932f0072023c3548689009e0d9c86f4d898aaa10226c2c1d100d21ab412290131c0602f499780390d521aac96486910d121b3c10792fb0462147c07380e90c860c446baccd3087f10fc6b9c69b0e651ab60e88d37045a1ab48094d6786ce0eca6a8c1d71aa23c740e880691d9e091c990822d0e2e4fc497286bd1ace044c78180c102020ebc9bd4d679d9e1c546b38ee69adf091c3f74d67807e01da6a8cd511e39358e0e882450fdd35466a881d69abf013405882711aaf05ec0474d518162336c12182451e520134047817b19a20b2c33b4d4d851e0cea6a2c38f2422481a66dc1d10fdd1fe62aa839c83af1fe4854805f1e6a43d41918b8f2032045482581232216075c12182452192336c02d8061007a0f7c881910f1a7715541014cdb8d661e24884848387b610da0ebce2719b6075c3548cdf00c1075e06092d50d220404117822d0c8a120c18881d705ae1a942ff4d37839e00ec697c22d1a5335ac02d4d258efa016a35dc0770ed61aea68cc041039e344603b93a704591fe63fc8fcb048e3cd401b90f50232047c092904b2032442c060815d00ee1f2435c86d125ca33fe0748499020133be16382e3278a412a673c67119c71d8c1a24cdf87b644221b9c37306e2187a66dd2ed278a4fc48fd822d0d5e385a64cc05b16ff4a0c9e247f9a1ea3cd402f87f116fe432402680b11c5638a4191811920961fe40aa8827011d1fe601c80bd00b61aa435592d50d9e03fc08080e7055a191415f87f585ae1fce39f87328fe309140e787efa5d208b23f6c7030e2d0bf60ae82fc8fd71aac99480788fcf05f433b47e582f619da17ec0bd0f2d0bd617a861105f91f7608f90f48d93016436442c980ca0b223eac63924c51f4603493c28f9f105c21a42d180d60b423e4c06527910f2e2c083ca8f8f105464c47c580ca366a280c0fd0a011efe02882008a9b18942a6454f8c4a153a09dc067027501ee032807a845b01a4116413d80ce04f20a0c067028101de032807687e701ac1f9413f80ce04fa1f8c06b07e101e6032807880fb019403e42c38c520b0a160c62905810b1631482c488d3189c234446d8c4e11b2235c62708d5119e3138466857f18a415f423180d208c21fbc06b07ed195631186548cb3188c32c44658c4e1192117c069045d154631285508a9318942a4454b8c4a152a3d8c7dd0f9d1d0e3ee87428f571f743d847778fda1f4238fc7ed0e3d1bae3f686ea8d1f1f5434747038faa1c0a368c7d50da11a263f286888ecb1f943bb47638eca1d8a3a8c7650ea11cf63b2873c8e4b1d9439246f38eca1bca3cec7ab0f391e463d587908de31eac37847b98f921efa3d9c7c90f711d6e3e487b28d371fe434d45cf8eb6173a275c75b09d51ea63ad87c68f4f1d6c3d447898eb61e22382c7a70e091e963e287a48df71f1437d468d8fce1a32380c7e70e0119c63fa86708fa71fcc33847d18fd619c23e5c7f10ce11f0e3f786708bff1f4c2ff47a18fa217fa34dc7cb0bfd173e3e185ce89d71e8427540158d36005234bc69700291a4e34980148d1f1a3c00a468d8d1a0052344c6890029335e02c939099a718a49b34ccf80e24832665c071241d156631685588437016410d45c38cd2170a111c0590445087e02c821e843b016410e422180b20882120c071048108e60388238847701c411d423d80e208f2663c07123ad08fe038823e8cc318ac33044798c5e11e226ec66b09b9171e33485c689bf19ac26f44e18cd6138226dc66b09b5044602b8110811f01b4047455d8c5a15722adc62d0ab511fe317847e88f718bc23d44778c5e11da23ec62f08f9171633485c48b8319a42e046638c56198a332c62b0cc9330e03791c4829b01bc0a6414b80de052a0a8c06f02a1138e33584e2829f0fac0a746c580e21b1265fc647243d32ee02c91bc996f03f466f4cb381fa336a657c0fd19ad32ae07e8cce994f03f465d4ca181fa32da64dc0fd1965325e07e8caa992b03f46534c9381fa3282448c0fd19c5024688884192211017e048805f112242dc84b8f5d171e40b408a9156971f055c3be932e912304648ab471ba68a016a356c7170faa1ab499747159dce0574767405f8122017c84390f12232019c18781d104621c6c3d386e7227a04648578715022a408a38ac067017a055c09d405f8122017c8418f3d0e2a42ac1a08723203e045488f475787b61d5a394c53100651c8e0ab9345265d1c5608c911e8dc31f24391405f81222244370805f1e2241ec6499003022a423202fc1d100d20c3c02f82310e2a1f9c3948b8f022a505c85946e1a10242a418783410dc2406408a90f499274cbc385c6ad0faa1caca0b405f80d2074418782310e2e1f5438586ad0d1e02f43cb81571e3a00e497d80150746017a5c7d41720191b860ab86e10341224603480911122074408c8113171e1f5438b8231061e42325c7c6ad1e9e2cd6997902691970c6c13948918122046487a482784e219da3cbc069061e209c09d46e180d21bec37b87c50fce1c6437088908e1f0b3c9e240918122425c7ae80670e1d1df635687d50eab1be40d1470f9a224612372d20b01f11b5e1e480608d831c3c20b86c10fca1b0e3c0843282d7) (ReplayFast.packedGroup 6 0x12c047826f1c5638a433b4a79a1ea336c79a805f14f205e480c80392832420405e835921da4b540a98cff21fe0a040c68cef066533fe187813a99b7055487a8a7980be42048768a7921fe0d4c0c682811e6a4e74864803b0232412c6978c9894f33cd49ce90c9007602cc1878d2914f11fb61378676873f066c1cf47eb839e08b43f681f88da30d9c1d841df8bba02ba02fc1df00be44f235ec0c7022110fe0d1807926521bda02fc1df00be447a1d7c03702b21c6a1cfc28f23dd075e29285c680bf077c84681d703a2017c123822d27e21af421f815900f9017e0ef908d03be3f6421f81d703be017c7a7839f0132025c8b38d890dad0e7e188804b22ce336c121808f02aa1df436b4311971e409a0efc05f03be0ebc878908722323f4c03386d1215e3d1401b83112046045482980c11a3d0c460e88159006e33fc0338323017a366c18880e70d124c0c3f5839f00b933fe1258d188da3421c7e98f450da2047c81146d182ba02f401b8119024a414c8a586d10d7201e2368d3430da24b9467f805c8fdf057405e803703a2019c02d86a90d564b2434886890d9e49d497d822d0462190c28f824b062235d21d7c1df03ae1fbc1d78d3a8e3300dc02d43af8e320ebc7e78d11806e05643f5805a87bf0abc18943af83a20ebc01b8d10875f019c5c78f97022a3e9406087f11f8e0ebc01e8fe502460f7c2aa82030486336a1efcfe71f4a03041ef8fea9ac71e2421b43af80b61aa496a92c9260604041d792fa8e331c647e7815900ce44bc20a929a8e330744767824702b21c641164d1182b2091c68847ef83ae077c3f78d3ba1063ecc0e88d6e8fdf077c02f843f1f9e42ac79e87ef0232413a3f7c03700b61aa41a8818d00ce326498182c7225e10646a6913083af42040eb90ec83bf077c8438f450fde4522366c031040d039e36686f501ce068415f87350ebe0d0a68fc1d1075b016c35492c926061a241d692fa8fdf019c3f78039204649a4354806107b6048c8a547ef9b96016a349c10123f61a4a0efc1df1e7a44bc68f90828eaf0264372c0970671077e6b580b11b66074402f83231b0a1b946da8f110eae400c3f887ef20fe090c3df81df0b8e270c99b89ec8eaf025c04c81d106464cbc35486af25921a446a886fb041e08b4118833f04920acc18a93350fd2058c0d246e59ad602c46c28097013236cc02f8d630fe236f408a812319b6090c3728da70eae362402d8061007a0f6c8ca8d3b21c51d5e04b8099234e37646e887568dcb336c121804b0fe2438483591a101820f7c8d187bf040600b42aa86e52326055401e8d2487bf0f7c6c780609b7b3adc6de4dd1867e01846e6cd510d51372e93486a89b8f0b1c1844da7812e02641ee80611b131aa46d386b09b0b10fc83d4d6b9b66074402f83231ad63614788909d1b8e400c0258123213e0f6c3f7806104861abc04786fb280d36166b58db31ac63624025804d1b0936266e5812319b6090c04781551b9a37446c482029bb74c1421b4dd19ba237643be80609bb30f741ed91a69ba3468c8d0877d07be01826e6c7f121c2438c3be83db00c1372e0e88d850fde090c2048d3b0be136f65c790329ad736cc0e8805f064610fc788907b0fe2047c08c812520fe400c81f8d6b009a00e499780bb04861aa4355808f0d221b3c0aa8dbc9b8f074401c932f0fe21aa4355907f25921a44367804d041e4bec11682310c86090c99b82b3011e0c540aa874b01ce1d0c05d82d89b0b1fc46c28157202536fe31586769b7b08c499b80e69b67075c8404daf891e040a6b1c1d700be358c04c80971b660cf26b1c05f03ae10fc6b18cd10596012c66d82430fce023a6b1cd631dce055c6d74d63833e074477381571ac63ca40268719045a090c0478181063a36cc19a476b82024fcc09e47198ed61c626dcc19b09fd36be04b80991b660ccc19f8daf034136ce16382e3253e3c0a6d7c09701321bf437a8da78e5e4cf46a84b358046080221fc1d703a210fc59a8d6f1f81364e02d80371fb135460e892c9041e34be1638332966b10fc6a881d703a22cd408f8fd9048e00dc6974b35887e35440eb8b35023204946b582471f2e3e947f380bd265e363e35492d5091204026b5c1d1045a1c5c9a18d8e966b07447ec9027048e4cbc6b5822c89df1cbc14c443f887e35440eb805f1b2642cc3f890a7009a01a408a9043253e0b1c09190c11b4e090c6d78097217e2cd42774daf811e05f46ee8dab81fa19da277c0c107b6018435492d502a64c0c080813d082213ba6d3c1d1045a1c5c9a183cd00c113be27784b70a0e430a6cdc13b0ef208c26c9c43f1aa21fc4853804d1bb6075c0e8806900be403405e932f00721aa435592c90d221a24367820f25f608b4118851f058e190c12183111aea2cd60aa925f011d10fe6a881d7087e017a356cd5f0ced10fe0e8843f0d5a4b5c0908243045a1c5c9a1806122d20f6c8b346ad887e1ab419b86b116691ab621f86ad009a1fc405881d1041e4bec3218d929b2f0f6c9d14d9383a201a47359027017a4cbc01c86a90d561a2434886cf0a3e08b411882430622023c0aa8d7581ce35d4074443f8d5a01341a8811f024a10fc19b86b11b1d10fe3f880b1031a0744034820f25f60b1c3218d8f0d521aac34886cf045a08c41218311011e0ccc0aa828f1b2602f401c80e70d12))))) (q (q (q (ReplayFast.packedGroup 6 0xd126d3c1bd035a02ba6cdc4a50a15364e0cf850e9b1f03cc23c416981c605a26c4c49b1a75361609181809aeb14942ac4d6fa71a194a6b5c2a30bd9354615783189a7b01ac0348d289a774e3432b4d378fb6195a694c5190b71349621e84ce9a3f0a1c9b24d198ee64c2419b8d3d261d344603680b1015d33fe00d820099df3a541b7840e99bf01441034cdb86d60f3c3944cc3807e2e3c35ac76f25aa1ad25c7c16100ed21b631682068fdf14ac2e04797807a0f0c394c3b30e2b388c02e47138322033c0a544d589aa330a387c4af0a211b961a0871a82db03240c4816d0295010e021807a8d6f052c95180d509b50ebe354805c85ab14cc39442cd80d24ac2114c069061e1c4a0a9c3cf0aca044e02e92810421039e16792890e1d02461ab867680bf024402f80e70226054c114911e845f0a0405a8353055108a6841822f203e0b347e7803700b61aac994822900f10b3680f8115209e03041a7828100ce391405993a10096432c0e6803b2826326435486ab0d5e0b1c16a82cd25aa1a2438086fb0202110c1d78155011e090c0fb81f90582146c6b9422fa1060d3c140822f0d6e4fbc82746b78072016c35786fb19320b1c1d7c333031a068c855422f80720d3c140822f02ae413c8558c99031a34ba0a9c0e7223e039c048811302a6017a114c159023e42aa0a9d08322524dac82781531f9e00dc02d86ab265201e40ae822882a744a4841936b209e054c1144311839a504c940820e82a74dac827822f017a00e402d86a902a64b2409d8311064a083c0e581cd10da432a188c1190e4642aa117c1192156055c114c115203d044e79e80e78122017c11780e7022608a47d9803700b61aa484681d10d2208b41218281069e4a846a8422982264234140834f274241fc140806928261aa49818d510d6e066c850411386220ebc11481128d5b47dc16141139b261aac9948fd9022642ca1d7c31104520a041a9818d1aa21aa46c9422983a208a4116824305020d3c9f782a9012e354419986a9058e016c94f80371f490c461d786ad0d520744348822d04861abc37d92c901fa49d4163871521660c4414080b30096023c0aa81a1067e1b9419947158d5a1aa40e88691045a090c0598281069e0aa2372cc9d02fa055433b81a31bb91ab6a09828101fa018435690d504da4e841a586770c5a080a356c0b305020744034834f0552090c1169321263a0e9c9ed43af85020d4c0c68dcd01fa504c02d83af00724354356939d02f2352a1d7d41306a60a0402d80392742047c80940e7845e039c02f8091075e1b9221fc161087d1b9684b8fb3006e0744114936b00b608c481f86a9259249d4192908d023241ec38d81610e290ebe84b83af20f642349b5903f03a21b943cb86a90d5e4b2434886fb24ea506c118479780b600e438ac11520051b960348155273a41fca0986a92606105484e43ef86aa19da1d7d08d212e4dac08c903e875b0f6c1d5c05d02d71acc3c48434822700dc1d640e780be024411780e703a20eac1148231061e3f8401b805b0d564ca40b5902d022642dc1d6c15900f108a603482288757017c048822f01ce0eac8ab83ab0dca0eb485b8b8f022a40b21d6c1d100d24b5c81680bd00720eb21d5c1d100d20c3c11882298e2e4c749a1934927b601841d392fa82d7057403c40e783a2039c831830f1a3208c40aa87172686504c02d9047006e1c52073d285059e05ac85b80e71a223f82073c16b250a0b3c06083ab21b63a14166822901fa0a449d0939d050646243f38155216e01a4816803901ce108c981416ba50a0b3c8ab80c10756436c74183af1fc21fbc0b543af9d0a03f435643ab83a201a401d94130d524b54981868907560402114c33f03a20fbc831830f1a321a2c118815504521c5c1ac93432086504c1d790470e2b4e747d243efa50a0b3c8ab835507dd1b96121826d1a6e436a1f7ce851b5508be048805f07de08ba35bc41721390fbe1f7809705020ce41a78f4e87df3d3c1a7828103a201a435b84151ed90bf62929206845f02440e8805f05fa02cc05a8f111eba3c74767830f02b208bc6cd42fd9e2202440e883ef05fa1b947ae8797045f33fc001822e8dcb056478e42fd83a21c547ae82fd27ea1b9253cc28305511c5603a81d11eba1c5418782310e2e4b9438781131e051d4e20c92b28dcb3c0c0898ee687df02440e8806907de3d74767830f00da08c438b931d25ca4f6c38784111e06015c05781991ee2105c7b6418b80ae062a1f7c09103a2017c14180691eda3d741f78f728d77105421743ef861e1064389409180be024466d82810dca017c8408f3514f23f2c04887532152336c1f78281006e0aa412186ba99b70d3c87a475380be29e47e5809121021d4c79a47dd8a2e153a3a9c3ef031a0d4c05a8281006e0aa412180770d724b941998cef21e90fbe0ac815d21521f7480c40919e6a29e47e5803721da420487f809119fe08be35a8078812342048768f3514f23f2c01b805f02b205748549019012201740908cdf221502460ac90a9016a057480c90ff061e019c35486910ea64c0c117824301220aa419f83591c4a044c1f740918506024253cc05f1e6a42047158e2914f242a466d8d25007600e486490190fce4e7268cccff0d52016c00180050f2d33fe18781530d2233fc007823099b702cc0aa81572032) (ReplayFast.packedGroup 6 0x43dc1e78067018245c43fc90d700760734a0986a925aa1a241d081009dc70f248b14edfa21e4dc276dc3c921791df63be94129daf3d341de8f509947048c97c48d98792465a434c31f10d123162fb82c091871f6445cc7352211124e24983c9079e40f442183bb09260f0c97e83cd0792325402c8025002e40ec80d90312072142480784a50ff20e7480a86770a6a00ec0e694130d561abc38086fb03f2068c0d3824302aa0cfc190480b8ca61a7e34d87d689273b842498edb024a16ae77583c51dd1124e02c8edf00ae3b5c6528ee1192a0eec0128017033e04a424b8eed096212947748ee5259610541e383bd073a1fe42a98edd0cee073434f8ef10ad2124c2bf864b25c23b8c16788070b551a7e02b819f02523ba477284a507764b2c0128017073a0ef41e384150962125c76b869f0752162c249469f8ba2016476f80571dae328c40588c525ce1a7a249c8d91172230c246849308d24a0635186529ddb4a04776531f87823d92989c5190b92152a988c5230ab14c2e0918f50a603145c2a4528d84220b1c946457d8e6a0b122bcc57d0c1a15e297ec025002e18bc316839d1a8d4be61e191628ff3009400b87f8a5ef008400b817501f142be2aa90aea5eb469c32c52f38c6619fa978c4010b814ba613782a8a5cf0b3c75352e3864e491a970c0a501460d2419d52db8fb24b6639a82bea233446432c4ed99d8a3b6c76081591db13b167628ec702ba3c2a762c16102ae3b12968c1f30b9a1542966c06500d63b2c2038f4ea5970f1c7774729802600143944f0980ae0f1c78452bf878e3c8a95ec2a90be14ac618d82a306c53b961e483bd1dc94aa632483030cc53e061e483c71f014a9e21d84648f2f0d9c3cb52a58b360fa294fd10b057d4a4e9eb8294a51b028c02b906d059e15a48c58d4d23594a2e18e927aa513122441e5281814e028c2824107820e085293dc66b0ced49e6194923524e70d0c934c7631005498e18f808d04f53a6e18f8e9aa4c30ea441e5257a1824dc2920c5230af542be00b8023040d3aae33a90ae8ef71abc3b883c91d551da630c861d03d50fc60e68210870b0fc41c287690ef548de04d80990bc948ce0f1821aa43f13140a05217816205bc047520f86ee187a906c1731c151dae06081570ed547be2b485af03a2084438887a90bb147a66d3850ea3b31f2c3dc85b2a3af0fac2d951c580ae071409451bd80b2087401480aea34f1f643d78548a34717ec16151a18702432628c85488a9f17d42fb90c888bb17e422e854ea32b1004206458f8a46163a8c9c31f011a09da8c4c329068946162528e40a2cb45941e18f58a1e318a4878512f80e601c4897458f8b1e481a8a5c07300de137a8a4c6470cc5450e2588664a27b07141b147a18f4244c63c88464a25f18342e351298ba21a0270dc7771c35447e2ed85eaa0171ddc3ec8658a003402c80081591f2144663ec873526e14446160910f8e7a1f8c32b510d894211da885c75b0e71427e18d909ea2130ab416050df863a01b403790dea207485466950ffa00e05647c450f58c460cac34f50f1a3ee334a876c62d0ced438e3ec873519a5438628c854aa1bf06fc0c150db844e16d2865c43d08cd42fe039806f217d432623390c38582430639e8792a17f112427050b7803200a410050b389da48d2857c86d04f142ae3dc874ca1531ee42da4cdb8836336a853c279214300640148206a13f01b403893caa10f18e4843509da42e1ff2827c73d209d421e16c86570d4a1f8a841c2af2449420601b805d20ff4f1c3e2507b836e0d72831c63905660c9491950598f621ff26efcddf0f85414e7228464a09f1f8c32a4fc382ba3f0a825c28503c208721ebc3d70a8a282a823d28301fd410e13f903683cf079c0f4861ea07f01a49bd503783b2087281ac1cd0d1140b605a83590551409e060832ca04701ac20e9302a03f064c0a550198b3e08ea809c63b0d01403605a818d015d400e05a8ff9831e02ba7f5c27d04be076c11c47f78fee1f5a7f3d1d30ca93f9628c854e9fa7188c9c691c29f974df42654fc781623e627e0c5af07e53dce14083329ee30a041544f5d88260cb27a2c071050e02ba79ec28b04353cd605d80c11f093ca60698ac2827704ec9f981009e3b01542aa82069d9f01540194eb78c96187a759c4230ac20eca757c191019e0442753d2e702093a960c9828706653a8690a87609d3f0cac8e191c90d053a6e04681869d230a0419e4e8fa38e19fa745c5170a953a1e28b92789d0b12c42864e838c9216543314e818c32481a735c4490e89399622484769cc7128c7204e5b88ee185433b4e558f561ef2728c62b23c5393e30986769c97198430685589c8f0ab439e82be9c8b1e443e94e43833e1432720c44908f134f62e48d3c9c7b188c3bb44d189e2134271cc44908f938d619383169c5f19a433b4e2b8b2e481a714c08d081d389e224839508f9389605a850b031e47c2711c2ad06520b6270ec7cb0f7216e270dc7d91bb9385e1ca855a9c1703240a54e078e9648549b847e189361f842334e038a4a17026fcc1bf06b937ce20084da9bdf14a40194deb8ba217a23f0c7910fc2195a3cdc79b1bbf1e3c2334ddd8c66195a6ecc287067137463ec86569b9b0de42a44dcb81ee11f26dec5290a4e00ca6dac44909b536ce14e92569a4b13946924daba732)) (q (ReplayFast.packedGroup 6 0x1b0c9649261042100961dd81a119e6328c02b8c9700f20e840528059004a005c011803907920f3c837904d024a4114252839d0ff214d482481cd28261aa4355876526521c0498f81f91f4e090c64a840720aa41ac122841b06d60fcc80c905099e7015c80d83c3079241a2382c3bd1eed10fe272843d08c90cce33f91c90cad09960e6920083430eec0d08705074201e47b7843f0666102c1328ca3201e01ac0338f11264e19da59ac6a10cb11a3619b82108667049478f8f6d083601ac02c8f3701763ed496f82c7059e3d7c0d3833f066510fe1dd8705034200940538e9919463dbc03c8125074202ec2038b351d8e3b2421f8f1f02c24bdc9948cf2887f0e8401f83bb0342328c7b7870500f20494346843f257d1a3601f83ef014a028c04a80210cbe19dc1548243063e01ec184814b0d720b1c9728cc30d193b267b7900f1da13b1e1f780a5012a01a40328ec90cee3b1613082a8966b20140d084070e0a3dbc03c812507422cd478f8f171d8e105495f803f059209448578f14966b068420387051ede01e409283a10176028c0108b351da210541968fb5091e068c76a81551d8a135c0a64b358742202601f843e8d1b4f1478543558402156a14bc62b0969099605280a3269a04ca0d0cf6f0342099403280671d9a4c9c78983bd1e1d09960d08f6f20b60e8405d8cf3052e3d941328367008e4bf2132cf651e7e0d9c023868d039a3cac1328b3483433dbc82d835520461c1403c81251e360e8405d82971eca0d9c0238eed10123ed467981a125fa1a340aa81611e7e0734766930b1e552026034806710123cfc78983011a3e0d7a776c0a501460cfc1a083391ebd33ce36a8eed27b50a5e7b7905b06aa408c3828079024a3c6c1d080bb00420ef414b833f06823d6c88981a302aa055c80f8f0e852f008c0d386f90dfa3ed4972872f00d233cc14b8f3b1eb6090c6655121a7764fc481f511381761be47da92e500d2019c3b78f3b1e1e0b1c7524fb58df21bd497293031ddb0e9408043559ede1c1403c812507423c6c970865f22263bb433a835525d24c8c7da8ecca2273dbc7769113199a19da19dc34f0675444e7b78eed077a335433b505b80b240968128f329f6b090c9924f6f874200e402d86a9100a20f41d293029e73114c30f47058742036402c8705079a0f0c1e488430796444c8cb91c5265e1aa496490af21ca0c440e6928c9dff05840ab8fb48e0b4a243824ee38ec2201e3ed93808e0b0e8406c805702520e847ba83bd082a3d9c38280bb25be01940358ed3080e3dba382cf7500f20e8405d84150e0a016479c80a501460b1c167833b1ec11c1602c8f3906a23d8416792df0602201a249ccb30ced01e638280790742015c77f80bb1ea21054249848f06591c1603c8f51077a4b347a64493a65601e42498f550a12210a367c70503f101e61e783c900f24be48b89413215e435a03cc3cf079245c43558ee30d9e0e841e493290072028c01084071fb601e40aa815d0296423a367c3a10792015c82d80bb00b243dc35586cf0d5200e41dd916700d60dac81a92fd21ae44843fc845501d20554985840aa2d745f48b585af22493b8e1e18ee280ef094403b532d864e443a199c0a501460cca995c3a101b2015c0935327814600840bb814aa64b371c66152e9814a02549744b35802e2cd2991c0a5012a0fbc154531f82c201e2985c095002e099c04752fd80d2074434652f7807e01e27aec06b1eb940ce9038ed78c3211f2219c3950b550e8621983a11dae0e8421990329e373c6c1de8f1ea5c33b9c7b583bd1ef140ce9708ee4a04b0ef479b4ecd9da20ef476650239e860ef47a3501b80ae3c047fdc3bd1e093b9e1e3931e9dcb3b9477448bd89da029c0518057004a00843358c971d322b142478501117922fe128807a8b57148c903443387920e8497c85ab07420f0c1e4812320610e8645f85ab02460e821d3c76306850e8621983a100ae0e9c2478ffa874f10cc1d08421117e015c77483cf207a3fec1d38f99080e40cc0358f7c992b029404a83ef0fda0aa21d3cc950776328c01b83a7204a0fbc05280950552090c16443a7806e016480d801700460e9c1649015048615541024781824a061a219c3c907421084219878120464c0c7738065080e3b02973c1cd041d4b8609185aaa597089c8df52918d4619628d5c73d058922fe2d588bf08ea40a677083c9205122fe1d083bb00ae108445f8f5120b60f3c24791710ff2435c01d805b0d524b54080800925a522fe1d085ab09da0f2477081210a1e015c45f8efea2c718dc32b45ab874213b424985ab1086047c28850cb8caa42f692282c09efb4c0c19686a9252116ae2d583cd079240e2249d0bd079a0f248b643cb89260f2c7be83c51ef1124e1e68492917f123c45f4f7d87963df2249c3c9079e46aa1d0d163079a0f2424988430742432c8b651638742210c24990cb2179443e3fb9380a197047c28950bd9ea60f147a843a7839a0944164807b074e1ae49a48210a077413c8844ca3804a005c317862d07390e8624983a11946048c1de8f4d259a403e20a8ef1a6061b0a6eacdd505dd3bb60538059004a3a640a7c14f0595328e24983a126151a2627290ca8743124c1d083d306f2328a1d0c0fd1086124c1dd805900ae009400b8123094a3b8c1ce862d0cee4bdc1e4905b211e) (q (ReplayFast.packedGroup 6 0x4d8628b863526c150d615686430d35295e2e485cb14ad50ce31a8adc9bdf15742ac83991bdd50c62c085f0a85f17449a985eca85b1744a0b53d9a7b217c29f6d3ed0be1490e92185ea9d070c14741542b8936127c61450538c4e414aa14c5190c4e0ab431f94090e721ccc3ad869b08b23692a0ec64928393ee67dc91c2a5b718cc0f982ad25b6195aa13c1f30b9a509607182c509d247de31391f6a847067c1a354218b123c12a0fc591283b0c14331521b895a486aa0dc49b16e94f7631a93dca83317442f65417852217baa0ac5930bd150460e2850ca81f07cca04c2ad057d483e1ba920ea35746ac33854078b2a17a2764c58b27ca15e42f78ec9278150160f693e486ef00c400f8376a80702b404d93fca80314742e985b29c8f391c33853ff885202ba9fec2a923414fe68d3857e86ef0ddc1b78354a7ef038c970c54f25c14fce24d8b1aa7df174c57e4eff86523bfa9f5d1d30cb14f96291858b0ab14f762c186549e2b3c5423553d58c5234ea722ce4508d94f4e4e089c30ba6404a9e7c4290bc9338e6718802a79717243bb53c9893625da456c02511594f1e28c85c923b347e42a54fb9855a4b6a7dbc5190b9247627d8cfb11f7219f47db53c381363a529dfd37105820ab45a053b18b0e28f29d7c13712c94ea60778032a74f491432c53a58c7a13c43535397810a02da9cac267081d4e4e0178e949b970e5c6e54d378e9618cc69b5391863636fa598c6230c4a2cc29c6c49d18dd22be01288aea713009444d537d865236aa9bcc397081d4dd6016802f048202b474a530b815202ac985537383260ce29b6c1311aa14d9e0168ac2a6bf06dc1af535d81b20b029acc38f1c514d560cf8344a6a70a441a3534fa7a6195a9a6c49b18d534a62e48d28a68f0de471453458c7e0ca43405341835202ba99ec0d90262061299cc1b90a1d01e628e863500f14cbe91383dea10718a4841532b864e4e04910d22107bd4c9e9b89325a48a4e02991c42905124c2a98fc1e903b61562985c24100623a52403c8070ff930b624d849f185935ce1568d7322114bf688492f7a4521a022c7c38f0b1d4ba61bc9206a5c3195c78bc7d90e6a1e3478b52cda182119a95fd2db0cb13bfe39b91088f7b18cc77f87bc918b1ddc3e187d9242a231432a528d8b1a148c94645ab8b1a16aa94cce4508d53c6632f8f18a51b191c2ba52898afa1f62930c4f118d91f8621d87e0a47b172460751c5803e081a8d3c6010ced468621485ec8d7b1af409651979aa2489c66947f78fee195a889c5950ab116ee28e85d30b7542f61c09202a15f166c2f8506f895a142a3f0c0e30fc141b61c7855a8fc318dc3f0506b80aa103a82dc391081d415639e82c0a0a3126c82648c39186470a826c2ad01c642f48e150498c6618f459050458f721ffc3404dab9b56470a820c399204707fc2ad501b8b2e0e3c1f35019838a143a807c6230c4e2c5a806c189015d3f961cc840e9f871ddc7dac7d927013e9e19393369edf11b486082c4914b00944524f6d83c20a141204f3f8312072279dc5d317a13cde9d686809c3b18942e48e1c9e2f119c78ac5fd0581387628c8e1c9e270a242f64f11861239d274fc63f1d3d3c3e0cc81108747160c1d14ef5816a3bd245fc041117d3b9e1e78ee69e0b17248d04e8583723a126e0c281201904ee060813a971f00fc5c744d188821342168c41b05a11f2601b87c8903b065440e4db7807e4c7a6d2c5c91fc9368619492349a9b066c6a64d4980ce01ac6db80691b4a4f546d08d491b82184c3058f04917b19ac0a8802f0cd24a8c0558e95032604ca053c0a30cd6029c45e8507196d1b0e2b686c289ab065426a4cc7850a331a785c5690d313c2603380691aa13c1e2158289015d3c162b4857f109d3c0e0f9825a9dff1f6c32a4efd837e143a77dc1d904353be613f82209def00b400d82069aaf02c46ab4ef586b20722779c1d9043d1ca639482149ddb186c2bd4ed5a506017235ec6bd025d36e62158db89da3014407c4ecd9dfe3f0c83e4ec98c96148c2ba4ec7a50e0412761c44909b935e60ca8e0a859310641644cf38c3e0dcc667c52f0065328e319923d0cfd325e0f08cce992b035426c8ac290d34a649e2481d884e135c28147f98a620ffc2e0470391ba23c40f988de8d87183430286130c32078c13f821c83f7073410781fb0e021c2234fc04f011d0e8e31a8517234e19521d0c2ad23b5068628b858300f31a7c32a40778ad20842012c0570342009403b83cd079241b203bc0571e0e0f147824025804a015c0d08c97077601dc1e187030ced01de0d0805719521fe4012c1a1004a0de41e1901a804b01e4012812500ae06841d080771dea3c0478281a100ae016477c80790742105478490af1dee01140e683a31dfa20743618ec2903b0e840b0825110d220721d1c67500ae325c64a93231d860c7c0b0881c80ef049433a8057192e00e41e483cf19e641bc8579049208a504c35486ab265201dc82a8c9526463e9c1218b8e80ef4b2402b8059209a073410883a300ee3e9c993904100ce02f481a407782c201da3fccc970ced1c0e02b8ca31afd1ae635c870303f11b0e3618057264e3bcc20380bd1af23c0a361c0a500ae008c03480651df63b0c1348238804b015c0d080251e0a33cc78483bb00ae12943fc8ef700ae016477c81cd082a) (ReplayFast.packedGroup 6 0x1ac20d940aa363201c5488a7f14ba0abcaa05191a36a464433e91b0a24b0ae40195093a24a43ec82f909327ea4572ab4c3290656277241bc025106d559e146821ca397494c09950fd8c66472a84ad095224e43f48b093f520c1559633f86850c762f6c1938c1a866718cc1995561a2da45a487c8f532ac245e2ab1cc130ba630429f7c3270d064eb418b51b3aaae04ba8c3cca3221e461c1958b9ea30f2d5c2e98b54973f2e7c2e98b9c95ff4fbc57f502fa702443c3eb83270652471c5a2944b16853cee79d8bd297bb2f742e98bda9ebb461c8c590651eba40ba8d2d1b3234a44547bd91a92ac3107c2b4951caabf05140d48180aaab5554340555d8b0e26d2aadc187030a06a4561555989da201aaabc309021a04a2aaad345064e2cfa646d013191906760d4819caaa702342054f37864e3cdc18b5551974a13c45d14e21864e3882066c659019a4952aa7c6590fb21e3421f8b4f21ea2e5aaa6c49f1745552e8ad9141068242d2aa4c3270625315662584f118a90aee15d8372aa8f11442704b9397260cac5a5554586520c9c5a35543828a1382aa0c32706264eb434255258e861ff2066d5250fb20c9c3c68b39087e2cf2065c0cb019a187aa9fc4b30cc14d063198b788f031e0423c41b5836a4d02a9ec18d06714cbe6698327265d54ee15782ad167d54e63169536a9a7534c9a25537863e38baa9ac50509b954ce1939012aa6345748b790fb2126449420a822983a208a2a97cbe518220ea45fe5325a64a334aa96c081030554ae22884dcaa530c9c4d8552795ee13c457a4807900e4bcaa92c32924a9117e319862528b2117c7e15509aa12102a616cc2d184a1274628552397be12745f65521870247e2834c2bd08d53c0683483c91e01547e0f9949090cb0094432551b844a546aa8ec3c90d31546e1f585b8aa3314642d9551788ca545621d8a20aa270ca41a15511887a10ec5fd550f83e6267aa86c7fd2689542e1ee8cb4a2a7454c7fa825121d5486e324921a96f318f431f8b78aa13109c6775507a4d21a02671c32919c64d12a82c4ad0a25540e2768d92aa031e4495354ff83720fd2a2bc43d28ad53f6635849d293e30e29a6d34d18b11d6605e8758a9f7106492d548fa91e152a667c52d199d53e61c68408a9d7172431281f30f8648543d594eaa9ef285c24d8a22a9eb13c4555549d86f25272a79c38708f950a62fe84ca8dff1e2437f47f78c661fda94fc5c90c4a386a6d2d29f1b4943862e490e09c8f50a472354f187d61022a77c2ad0c7e1ec2565c5cd0b922b2aa76c583146d374631c8dd0a9d7369423082c4954f17342e48aa6a1c3194c8e990e0a9d3191c2c88662a9cf430423554e5a4b61e9427b54e383e626f27e5c63d088213c47e58682a9c302240c354df8b365282a6ec4ed0d4d536e0988180a9b30c1c83d54d78a2e1f32a0fc647283d53566d094d3a4525022822d04529a12a362e98a8ca9a314642da472583e64b4412d87250f6d533e0f994cda53e4382854c7cb0a3242a2750cea10581527e1c6949ea41f10a49078e94a78f18949e35233851a48caa65d20700aa08028e5d1cb0cad53261f583790811528625994a0a98f00b401884529b0b04946c254c581361412a61c7fb0cfd4a0631b9281240553060e7868f0e2e4eea6c4c6371b113ade31685231d6d52de50d85871405525632c9291292a52daa5fc6390c6a2daaa5ec52904013f960448fe4a5234a4423454bb855a18e416b54b989ca31faa5bc7d90fc61e343b1846509ca0d1460254b5965e2c1c24f8b10a967139460254b1987e31c41d48c8ca95f0fe420454ada1b23d4c18890f8a95752b4a1594aaa95b312c62e849d184152ae61f849918e10d56018801f0a4e0d52a54c18d0301402e311900aa94f01bc03681849ebb123c05d8f5ca94b42e43be8f60a4fb18e431b8b4ca44b18a491240e981d249f40d154a3895652861838666a93f03cc254847ea8a303cca28535d887217f49ae53d58c6e12749ea5273a4e61a02a4ec43908ed526e27892f2a9334d141949272a6bb4d7423e54978956521aa4ac0d9033e0602a49c63927a952469c091d50fb217ec96c548f8bee4a7aa46c04b011d522e2cd83e2a33346641e18f76a9134a2432c548781e611faa42d10b1d1551ee2e6947aa90726442e6890ca903128c285547f8b024fb69f685e8a8fb07cc4d24c0d8c9212ac91f4b8197020ca4606547b83e6391aa3cc64b0a5e187aa3bc4f118e151d60449378a8e7247c2738b229a77188c69d54718b1227c2a37c1f3134551b6079847c9adf188c6b75447a88e31e2a35c37928b151a68e986528f7b161c3de9400a8cf188c70d5465a5ae103aa31c5230b16481aa30c49d18d5242e2e485cb12152a2e2e48a8aa8bf10a42f74cf38c9633ca723c6291c8d49fe2e9940124fe404a350c6a10ca951762e59454a8b717449a554598b923f9c86454238522508aa2bc44118a55156a00927f289544c62e687768f6b0e0478291310f69514e0f9899aa3f347e48645451836e061aa27c21b0afd14e629c91daa89b01541ce544b8ba618ec33f5449887a414a6e8c2ad0f9a3742a23c4f118d551160db8180a887139459154418b36199a545c5cb151550fe30086050ae950f69ec93cea8773a5421485e8a873166c2598666a187430c23652cd893210ec966543783e6)))) (q (q (ReplayFast.packedGroup 6 0x55486385ed0ba21b9c8c5925511a61b02373c32720fa29dc09f86e727e22e9c5ea93810fb21eec892823117a2172ca00507da1120d0483e5125a25a0ef48994f3b8cd6449270dc3eb03b207b433584ed09a647d425a864d0a0a48bc1638199236a386c5cf91791521386e19394b11e760cca1aac0cd115a276c1aa806d0c5a156c30c85290112386c1fc80330c32051c26e861b0a0a066407580d69c3719ac87584e099072e742c38b9095ff44e433e913494f746bc54049db991a0d5404680cd13b5296e60a938115fe38424edc083265912ee4ed8aa880bf4e0470887d90e6a12ec02f85d3165a16866698f3a8977384488786230b42386c25d8c828b434e043f1876306861f5c8e387d90e6a38442d08a5b04924f4c99589ec94b729ec6698a5a9c4718fc7115027891e409a996c4091d2a02b49fe51418166450295ec19b0a0602b419c5253a41e1022646c08d019a518c31685250ab6481c701808307f632328f6c327068932362c0804d03da19a4036820127c2008c2e185d10bbe179c33b80af02ee05f46af91ed0646384464687fb0e6a27146698bd4a3db12d4aab94ab1e1d380e2928e030b8e076c8d84355811a03341aa45b38a3a172c2d951b5a2023d849429064a22b44d48a78aad2229461e2e587bca2f33074a2e8c1aa18f431c8c78341229d451e3199381239255527a3cf470786451a86ed15b21b345d433e9178a16b182c6c2811d252e2b1417f80a9206d1fcea0487f31c452f76341832717b942460a284dc973f19641998aff8fb22bfc39a8cd3173d3c3e81590911ea642d4aa587229d931fec3fe878d0fb6377488b4c99a35e26725fcc5691489276e5fc8bbb18c62c5c4e4c227265d033604680cd0b16020c95e85e31d912196307857a83f7192c82e861e819b033412181fb0be24f649e845b18982377461f44c18fb21f8c38f876304ba172c5f493b317550bce1938b3685bf00e402e41fb819a090c027806d0c5a154c2aa81fb0166179c1548407072a0e2405280a9015a09f413f814f0cee05dc0be8d5705be143c4328309024e141caa38f0e85bf013c03684b529565584184812905be042c2d841fb880e033412181fb0bda17442aa85530b02013c036862d1e2605dc6ab850f0a2613b4215849719460bcc0eb85e5014a02a4146828f071221941848c99097f55a44ed42f3819a090c28984970a1e10ac27691cb0ba20de4036862d097e0a24011802d00620e5404180af09f6114c0f386310cfe1fec3c6911683f7101c1ca81fa85b755a426041fb85b60c2419a85550b02033429a94ab096a0bcc86c8f5322b60894825803b21f255a40fd89c9138e4cac4ed502fa05e461a64cd11d21a2091489d44bf847e46c470142db872a154c027806d0c5a0b6c02c838920ba12fc17891b50516187c9b98339043a066c01684df08a512fe099804f019a090c16d838900da016482e8cc703ae0b1c2aa855306f218b425a94ab05e6437417482e70c3e10e425f8bd5064e305225fc581234a4a4406c812902de05ec78984bf193146964f99169864e278286ed14521ba09148954f5d97f20c9c5dd44bf9e760c9cab142e58cb21f643c68e11142e10fc25f42db9eba01b402780cd0aa615541218389236a12d491794ab064616041bc862d22d20bcc45682db05ca07ac30f8033087211448f680d527ea05ec78991a518aa5254a5851698c5a3764104818d22d2380c0be8f12a36b494c2f65117946610fc50f4f5d809e033425a8389010615542a9824300da4cb47ae88ad20ba07ac01980eb02164fd417f816f0c1e035a7aed4ab058e52b4121823d015a02a414482c702aa445c28291a5236a19f408f81191eb94cb6036862d1c0617742ef8f13236205f46ab802322d202ba8a0d2370bd90bce8a090d9048a448a066c08d05e602cc1548283019a17a28d7d32d13590e9e7c091ae819b023402782f30166101c154827f029e09f40eb80ad015202941c4839505220de4036862d0b02154c2aa867702ee05f46ab83a70a1e144c432849709da4eac019876909c20334548927914d9219682e81eb275600ca1d3c4070a0a137c027837900da550401981eb056e0c240978497158203365469381019a1f8c432867d074d0bce17985f0a65b161c4d451b18b8e177c11c42f3880e0bca892c4dd21d705dc33b4a8d951a0cca839c28d03d5417615b91249e27472c33b42f385e617b264cd0eb1efe4294839803b19312a36432932d14f729ec2e98a7c90cb2a3454742f3811a219478991b10aaa154c2c0804f00da18b42e88e1707120bcc8e5867702ee355c287842b0bca02a414693ab006607ac15b905ca757551c283505d9332265c87a89ac85e7013c0aa94a5015a02ac2158339026619dc0bb817d1aae137caa7802d096a52ac229956b0442078c16382f305d24174815954b216a02ec9d5556b896a07ac15b8309025d553e432804f00da00ccaa0c4b5025e4fd418454a5809e219403685e5051a0a3c099867702fa355c25a8129025e0c2416f85b127eb042c09440cd819a553c5414f13a3620234789823ca36b0c2416391170cfa529486e5117a1d63dfc188911680f3188c03c51b18aaa154c2c0808d009e01b431686691c06171c2ee85df0472008c70b80830cee02bc0be8d57044a17448b4850f09da46c28b4c4b52956555c7a9916922da) (q (ReplayFast.packedGroup 6 0x3f748158f53007e054a52dccf3061212d48bb417180be102c3df8ddd0fb21eec52d8dd517b24e247878bcd17b6300c02f83eb00e60ddc5ee8a7b1cb602d472b866b0c5a103c7f286770aaa05c42828f1309ba1da40194a7b990629ec4ff89fd044e16ea72dc505232204948bd917f0cfa457a5eec7bf14b619ac6ea8bd90bd2296c6ea87bf00be18b42c0858b0bce102c2078fe506ee0de42a985550cb21f643c6807327123c3c5e68bdb1806055472d82c720ba12d42828f13006607ac86e82e905ce187c0948439192a03645ee846923493c4e0a3952a9e1f09f411e4e5b9732558c87a8b5094b71efc5e68dd500be296c2054e4f8cee4edc0c14e1b8a0a137a5e6c0ad1799375602f840b081e0de42008c9b052237743ec87e30f1a1d8c1a1832713c210fc5e24dc784fa0a0c2e14cff8a4a4f942ed8feb0b85326e3df89f8991b089c1894c85a2763f5c12890d098ff01549034c1d8b16447a60dd42b296d300e05492a097bb42e4832886921312f6e3ab8f7097b348dc53c4bcd81360aa25cfd1a114b70ddc74a44f3a3e613cc12382ee8f7f0c7402f862d14b619dc3df82a325864d7a3dfc1b70f7d2e060ed823e8f7f0c740c1818702f61efa0eec61b03ba532a5bcc19315852ae61139196955b00b467f4a5b863a017c31686770c26156c0db80a7814e060c0c3806f02f603249a880530266276e1b780328d174224147933289b302ec080425d854609ea02fc05f063a18b412e86770c26385c02f825d0c5a0c7433b93e105de01a46578395082a1a2c655425d80be097426c46fd850e090226cc31d067e055431686770c26155c650855b080e04cc1a783510d2a326c0d286fd0e5e4e7c104c6690412375212ec05f063a18b426c81bf0cee155c12e87e58246144a373c5af0459136602f831d0c5a136433b8557024652ac65944d980be0976026831d0c5a19dc12e808d0401097618e944502f700c4016866b15864a5c05580cd9d3204ca02fc25d01e6017c12e80cd094a11fa0bbc2bf19a60ab45a3405f84ba033402f817b02ee1874a36417b8c5a393c2ad4177811a4f84026805f04ba0334a31862d040200b4018852903b2481c0bb817b09b2170c37344d982de05cc561847d08fe064c0c8860f09b2049a373c62d019a0974026820102f6518c02f8529240e07b43738323257a276c2c094630c5a296c3f29477196e19da4edc58127021f8c3b1832301e606049aa952e8dcf1b9c026820102f607649f0815509fa396c0798d850e6e060408d90928dcf0134100817b006205dc2c081d927c24e043f1876302aa13f4a4380f31b0a06040cf811b212a424c33e83452a5d05ee224946c82ef179c789867723423a6202fc25d019a518c316867302ee05f40bd831f08fa11fc30786190c3a1124225844d092e156c903804d04024f842c081d900be167c2e185d10dce0c8c92a8a3a8dcf13f426c953105ee1b9c39bd47718fd1b9e8a3952e80bf1604929805f0dce1d5c39b84088fcb2ca455c8bcd1392321239bce950bda02b415446e7809a08040ec93e109fa136409382f7022202ac74a86e717025514a3b916b18391b9e8b090f3223a45748ab842523dd017e0f6849700be0c8c32c87e30ec6296c9a5834280bf125c026820103b24f840f684d9024e0bdc08880ab1d2a40bca9786e700bd136626c830886ab1cdc15f425d86aa0974229c497270d09761aa808d019a518c31684530ab6157430985270a52149433b817702fa05ec12e87e489871d243e684c3062922be55b85d315691f9628787598aee1022229c08d009a080401884528e4718a480746e78cfa0c9c8b2955084bb18640aa84dd09da022428985810c36186403680750dce22bc01980d7023a042c19a8b7904ba12fc7a5877d21611b9e2c0860d0c3640bc8878807064617442f686c30d830bdc26cc11d05fd114e1aa808d019a518c316804d040200b429481dd240e160426c8723009a357c28784ed0ce6080401693e103da114c37391f50b8618c42e88ca30d811c8e33b8557196642d418446e7809a08040f680750ce6357c8fa850f0c6213b412e44d9809a160410081ed00ea19ac33b81771abe143c27684d90c1e1b9a26cc66b09b247d2373c4e10c62100412e46c18d8219fa12ec25d173e2fac60d83a91805097612e86c117ba19fa360c7fb0e6a1b0466989c48d832f0c5ed84c187522eb212ed381151a443c19987d9064e174438f85ed0522130412e85cb178216c61d48bd889b3134c2044355a95632344ed866b011a0334a31862d06aa07b4026820127c214a49038581010610241fc84d90522179c154867701520a040bb953509a612d437386c115fe16c48d4919d173e0ef45f545b1896a19f42d8830f21491b9e37390c706851b9e25a832715fe01a42d891a925764672345c3bd256516c625a80750cfa29dc8d68f7f233e0f4c2d844d987d61604026820103b2072c9f0866b096e386c79d84d9096a1b9c34583232ac64954500468b8d16456c8a2912b22020c241638aac8d171c8c3f2868a8e4745d46e391148d83462c8c183bd17c91a2e0aa867702fa3c3c18482c70d163d0484290210e4642b2345c0690d161d6436090a28eb30c3c3ac468ba03a1a2c80246e7896a1b9c84485eca18f1d843ed8ddd2961422614785e4a0fb4e04a4487d7238e4f4a373c5810fca) (ReplayFast.packedGroup 6 0x1cc614a84310f121cc264dc039017a055c09e8c9b00b936de20d836b076107a611e823903d217021a6c34d0ced1ad635a8db6a22b14942e150dda1ba1d7a880c76f00723b5287cc38d07c943a698387490ebe47b2873d22926e1111605d8445092943763a490d8a1b7038c88450d9855e0c52867c3c3233543361c98e2aa19313a423650c7a68a549490250b980b2015c30d860d05f542d6157869aa1631cd4157935d0d3542b62b48f2ea14b00ec81a83aea147123c3bd509985660c9416b5095a04207b41128272a1270a8c2f85085854617aa83ec64b00be186c17f4ed79dae156a839c19b067940be046840ca0571724a8c50218b92534280ec5bd2645403e2e490c8966318a459850058c920c148a143a18c520e820d0c62503413fce033929a9cbf0f4c01e805c8ef71dec1e491fb020200440018e5e9fe318948984e458c4e39127efc2a1053602ba7eec0e326e13f5625284789fa30a0c8014fc9894a5042750cea123d93dc62e18cc70afd06b62858513035a47c27a0c06d00e6103279dc06f00e61382764c32506853ade2f185ee9cb7183c30880d69bab149c1c592069b8f1394a244cf3a55a04ca64dd2c50d5532662b9861e990b10f42354c8389da14325eec19b0671017e325857a807f017c456803e889b11242268ac297b714a40fe8558973f4c7c1204b818bb6178c1204ae7896a04b23dfc31f21d9124e0c48ac2807f017c207803f00be0c7c31684930372029c33b4493863e12d4a5584928f7b09e413d829d0481168628e90da89770c9c97b8cd288a7089c71a415385d6187a01fc15308a600fa234c5df1b8e17b2127c5df0b850776113825682ff13b4721834482ef548c24d849f17c1054e02f88ad295600fe3df805f0c5a00fc12785a128c64f942c5852306f201540f68e33072a0e2420585e90be24f64a0185d102a6369c6778e990a1e2ab410081dd09da134c26b81d90af633cc0bf863101b20ccc25d94c30e6a1e340bb846908762c82127c03f0f7e017c127840f08160de41ca83eb280633bc99c84ed09ae1ef44d68ae70b96291a573ca4528aa291a3dec6330cae0ccc3eb87e30ba2471c3b185e90bda491c2c082910f7a0d1c193819f02fe03644f092910bfa10ec8888ae695ff2f642f844f38d2a13cc64948a5855e29ea127c05f115a017c207803f0a4a1efc02f83790816100412789c5140227bc1938a451d92445c809878b0ba24cd4452424f88160fec2008e330c66195c3ec878d049e2e0457f85ec970317442ef83331b4e497257fc40b07f6100471985251806371c6d38ab58a0e143a546c43f150d297e122834294b70e2c225847c93b7176c2e149cf848a0f7a457c5d109da1a1201fc03f00be22b61ca840e914b170c432c22507bd16ce33490ec8b4314942c585db0b86331c2bc437795fe44aa01fc03f14750b969b3823882eb01cc4ed403f8b660b9401f87bf00be05d49f28b8108164f94a31839904020764014802303ba2ab4291862d14be19ac4328a5b1d6e0c2425a912322da01a44e7417582ea32643df8ddd0fb21cd42d982e5007e017c25a88a503da16841bb8af919a6320a2d0cddd0fae471c3ec87350b410dde1938bd10b0e2e9a0bac7bf05ca16cc01f805f02ea13b45cf8a8c82eb22bc3df8ddd0fc61d8c2d982e5007e017c0ba84db096a18647f98ab50ab22a2453b81ed064e47b4404907c82eb0b942d9803f00be2e7c4578f130f7e22b48a585b306ee37bc0f68ddd0fb21cd401f81750bde174492a832714ed22be2d982e5007e017c52f840d06f222bc6ee87d90f1a52dc21f8c990e6a12d445281ed17b611942fe843b057e2c625edd44319a62f12452c8a50ab122be01f82e50b66297c02f840d06f21efc4578b9f896a2ad68a88ff304a2091c8748b81226d22be6ee87d90f1a22bc5cf8a8694bf0ddca2f8e94914b14a411f88a522363f5412590ce8b6700fc2d984ed28320cca2d9c05f0816017c2d9840e8b4343f42d093d2914b229412282511fa122967e48247219916ce45283f90b160ddc1f58f132296326c3df82e5115a160401f805f0732154c2aa803314be16cc82e84b5156a2f6c33e9153045641cc2f24bdba1ce3fc4128914e956b506487e45b38cb21f643dd8335205e0c246428329064e19f45a285b31685297e2c085ed0ba208ac2f29255051a297c82e81ea94bf0ca41938a5e914b017c452840a915f19643eb91c70fb21e345cf8a75156a22bca994b9f887e2a8253dc32706292296172803f173d1ef654689ff13fa461c4f842098d2a04cc1048ca085cb00fc2f8805f081610043df8581007e017c2f685d1081e0de4172424f914a009421f88aa82eb29bc6698a4c82e3024c04f82a882a7025405282a8807f1efc6ea805f02a6518c9f283990402008c01f415380be102c0a987bf1baa2f642f441538f7e2f341bb8e991baa3a5403983eb17b2054c7878c030522017c3168581081e3f941bc85530aaa19643f18763068e067c1a187d90f1a22b4a89832702e241742828f13096a436401981eb05ce0ba4094861f01b210e4234916882e340bc1848a5f16862cdc5a2867d1fbe449c12787bc82a71efc6ea805f271205c401fc40b27ca518c1cc820103b2072c014858b03ba2ab41c48523179a18b474a8e990af21744199867709da219426e8cf314b605d418484b521f2))) (q (ReplayFast.packedGroup 6 0x32b42448cdd02de3cfc2848cd8971f006c017862d0c5e2e3a37dc01b0c5a00bc31786fb171f0eec1ce83bd19991bee1518787058e02e437d80c7195203fc6b186dc8f0f18ac1848cc48df732c43168ef7196a0a8c152829d0df652442f38ce508321e1c3c184308f0f3394652802f0042009c30286090c0e090c98e9329171e327c13185c3197a073c11685af19a2109c2bb80af09ae042406b46fb994a32c466e87cf0f0a1e1c97286fb0172068c0ab948f1b52033c9fd8d76a91f18ac18482c702161dbc65454038c5a3bdca01803b291d524601080270c12181c8f88199032a035aa47c0391a614c7e98f8a02a8d351a475883cf19a95226825904304f13aae018801f1d55521e99487c4a8d30f1c76a545f8c5a18bc02a840b28ab0dbc1ce54539df2458c4ed50a3882e428a3cdc1b10a21132621e879b09912a362e68381151944be1938329167d3b162818e1b015d22a6069814a85e70ca417944ff9366514c4fd4025804a17a42ee93d90be213fc330912f2006183c28984fd0a0a06548a744ff896213fc90484fc903b2c1c9b88ba689ff17a42ee93d90be2009427f88a9032a02bc0598ec5103a102a762c8a9032a13fc2f485dd1d8a141a454c5e928aa100425885dd27b217c433488a91b7d51761e483bd1ed513fe00c802b26aa13fc1ce5455896213f2762c5f1004a13ec8f880b31157100420548a989c214143078619012e198c2e383071d89220600e803107390096012888091370f3c7bb48818be222a4421866909620a4431586610cce19241f7888124f2226a454c843115212c433048a989da183c6f98025115213c445554498876126c23352ef81c64bba740c3931d02443287fc3951e8140268048da09c37028404e807300de386a7dbc6251f6d41d6308861b0ae9401e25783e89d430abc7504ffda1fe3ff27ddcfbb20ea057480344ff8142027485f84a309fd132e22084ca9f7b05747de54458e6a5022776c6111dd950ae1838662a82301cc03885c688eb11d41ce53f58142027c65f85e4a5134e742f85055a5124e0276bc3951dad1ede80794590f6e17dc82a4941928213a45d953d7805e113c8b5c4e122d6136a9dbd469201d4e7e1fc84f909b54e263358bcaa6ab01c403981d6a0470e6c8114c7d8a5207f470b498d931a139c63e52d9864e541c8f640db8562036c16046c3a0961b0c2e150dda1ba47b28e9c62d27e93b5667083c91d61312e14785c28a9b474c2a6497b89da37ca43ac3fb0b8120fe07188e090331e5c6bf48158f5e115e96c85fb0a99101626b91ea81bb037451141d3a7ae0a620d6c1cd03a60afa06ec0dd092e21d40dc8815035a4d54625846108ae127c071883f2712257c40c939f12f5038631c904f2811037643a81c5092e036431593b701ba0c2409540dd858e4edc43a81b90c5618bc5868b211236127c07080dd080a500c6c38ed50205101666a8ca9082a101408153b790ea06e43158119276e2c8448d849f01c233147389403882a0eaa43ac875092e144c58d46cd80aa1b341ce53fda8fa28d243acc4b01c64ff49aa849f12be0fd443a53fd81b2125c0d693fd0c5a3a6c289947d18d54ff624b85130c5a18ac6358c71228a173474d8aaaa7eb09b410153d38bf60afa9dbc62f16194eae3178a16a73f164c71253898a2e18d432a81a10fb20af43d7854c8f5b1eb42a4536787aa0f6c749491795c6245c09b8b04a6ab18ac9aa483f8c5a20fc58e424f8c0a093a9afc0e312d147e62e491f8a6ab2c84315862f18a6038c4bf5351931e038c62e532f893e3162996c0ab23e12cce0718b32907f038c4bc483d9fa217a20d6c581092e312c41e89b9107e038c4758a23116606b2712c5f11c4a144a991c0e311dd4c7e4da80e311cd312e3178a129167070c28948758c5e25dc58d80e31895205631788b3102a038c43a4319855e089c18c52f7a2963be42f552ef89d24892269c62f23c50dd61ba84d31d294af606c9371092e4e9a6bcc4e11af2136a795c3cd1e554aee1ca84769fa310ac7e852ab8856109c3f752a18ce609cc10452978c661734a8f52538c5e49ea914c0bb01d147d6066836f026546d60298476a0f30cac159831293b714ac4ed4fafa36a41e47d7472b8e560a528f7c5db0fdd46d60b08fae9f5b05840ab8faca2af15948794b9d8aca455a5aacb9d06562d52785c4231e1546be14482408e8f46fc1928746a01349a48c44fff8c4e13a43bb4fbf894619820accf8b1ffe05648044faf9f7e055c7d7507982ba41e28cfca41138a07cc4d6472d8df61cb28cec221043a0ba40f14101818204028c8c31d030540f61e4903c8cf322f433c51878c7218dc5ad517f87d6136a8bcc2b3062945ae0ca814aa2d3129428946f7a58a1bda15dc031005e0aea8b2c5230b1a15628b1c1e1050a086a8abcd190766454e0068013240145461e2842e8d1f4b94347844309b1453e20084e0a2970a34110514789f2142a8a2d4910be6523a8a1c0e3227313a49705137a5260172351c6a322c537463148dd0a26b10ec3148dd10a763ee2899c4ed24f144c631a85d30cfd416682c8682a25b19ac6df512ba34217742e05127835e0cc41b051258ba235aa891c4e70eed425628c875b0f7242542a5511f86364bba88ec05502e942a631290a88fe718fc3f9509d8c7e427491a511b8312052a88bc18d2555) (q (ReplayFast.packedGroup 6 0x49418482c7029a098c0bc82a5048630ac7268d8b039e02ec07f86d5263a023477a8f3f031a36ec3e88e8c859b0f24754418b82f205341318e3f039e00ec121805b0d561acc380878903f2062c73484071cda39c42098d088317151473d85e71ce239f41e993a2829b05e401d81ed008619d415282a304f2062c02e86a925aa0b34683862b06120eb41638ce9029a04743b78cec829b0eb46748d1b01ba1dc428981b90c560c241638119029a33b49e28cf0875b18ac18482c70246045408f8d1b19da06262898188859b062c21b41898ee204120a6c071203e062479f814d0c0218243158309024a046417f91471cad062e33a817903da09e4021862d0c56090c1dd94690b3a157c1e48d17031638b402c81e122c60b1c1e183cd1d263aa4205817500a6353c73882e7024a361c35a8de083170fc4a43870882f305e416683ad07aa05e421b818b1a1e376c72f418b82f20b341ea84370c5a015410381d919fa062c691841908621e142b493092686097e38387c6831705e4166862d00aa081c0ec8cfd0816008c850825f054a0a74214818b1b8233b49b58d0a87ab0f540bc8d17086f090c84042cd82f2090c67c908102f233e4032824328d2179c7048e1508324c5c3e24179890609b4021862f07921e0c2f38b7f07ce05e41668d310097012c07c42cd8c5e4c7a0bcc26d053a097c241841504c637c40aa816f02f2367469880bd059a10da5bfc3c9082a09b4027862f011a10c407c87851a624d0c16f4783890609b41e4841504c637c470a8783080e38142d7836b0efb1df4218478384da098c6f88483079210540348dff007a4e2a3bec783253a0fca241c26d1c1110de88b8dfa84bf097c1eac43704da0f5221bc3ad07ab0f2470443ad8776517c207425f853a0a8c121825f1c124e848408d1684bf0eb4021862f04860f5421b825f1bae343c3e4815502c23b446a3425f8486102c12f908119e9097e3168055040e072c011862f04be3aac02182430efa3b448408d0119d200e402e86a90d661a443c4822d0f9e120c2cf8d1d19e215dc25b8c9a8efb19d4121815503061f24241878526860182241c7cf08623474208819501cd10de3178dc31bfe33e43e4815502c234c41ebc05301f10f561d6826d1bfe101c1d6826d1bfe013c021862f1c0a0f5402e80391a62023407c43d5882605aa1d6c03d075a09b470483d300ba1acc1368d631c110eb61bc840e81cf18b433a82a51b664a5403690a6808718b431582a31dee010c1d680c70192039c1848123058e0f547068d691b3a4f1436e8789090638221eac62f0c5a0f5400d802f073a0eb431582a301ce048c08f851307760c2416380c7008602e41eb86030ee21aa435992d50f12040c21b8d8687ab010c151862b01ce0c2416383ad0192031c1eb83d51b6235fc9e291fb0d5e4d9c30143d5854618ac0738309058e0eb4091811f018e010c05c862d07ae0f5430186a90d664b543c485130ee2040c1ed8d910a8a28d21edc5e71b0e365c6ca43d7854618ac0738309058e0eb409180c9018e010c6dd8e971b162dfc30140e7808618b477b8df701ce00840138db3082200bc00d862f1ce23c441ce8e6907ae0f4c0b540e7875a031c6bb80c91b5218b477b8df7008600b414e80e7033639dc8518e7087af397c73840e79aee180430482f91cce086c70f81cd01cd0eb6021862d1dee0f5c698803907590f5e021803b075b0f5c30486070212035c151862b008606240938309058e06541d680b90c5e143c25a83bb07b601748238d8687b7010c1dd940287af0eb4021862d1dee0f5c08d811d019e373c6d48df71a7e055c3be43d78c5a3bdc0218021004e36cc208802f00360f5c7048d3100720f6c208862d0c5e0e746ff83d3103305ac72f43d7817218b4021829d0042009c6d98411005e006c016862f00760f5c788839d103251a41d54819882218b431585e70b3a206480186a92825400e315862d0b3a4b543028601289e0b1c07f48198abe2062788c043007610441edc3bb07550f5e021803b01720a7401080271b6600bc00d802d054a361c1ed86a925aa0f5c9fd8ead2922109c2c98e9d043a01ac1b590351c590f5e208862d0c5618bc1ce8e9307ae3ac42ce855f0f2d0f6ea098042875b0eb4021862d1dee02e41518e0d00760f6c163810b1b1603fc8fd86af00ba3a5e021802f003618b431783bb073a3a5c1e98ea887b718ac78843ad80860a7424b862d1dee00840138b8f0a26142c801842708220f6c08c93291a62353c01d83aca65300e406e83ad0912361a1edc4970c5a3bdc05c802d0256042c067821b1b5239c46fb8e6d1c3e019c1ed836b214930ae3b880dc971f288c3b8c62b2756126c51d476d8aca37b237dc5650ac238da021c04319a91b4e24d8c2a80870a8c00d8787021632a4017802d0c5a1804304862f053a1bec021839d0da6164c1f0821d19b20bec244811f01ba3292369cb8f0df60a8c3c3810b19520b1c05c8021004e17a47e88cdd082e1b4a021cb8f0df60a8c1528787021632a4163862d1dee32d405c829d04863334024876d19c2151407f86d526521c040218c9f04c632f40e781f88edb33343c3810b005a180430485e719ca10643b68593043a0bec09283e48edb1e1c0858ca9058e02e4316862b0b3a157c1b383b30eda1dc499491fb00864f1408193fb193e) (ReplayFast.packedGroup 6 0x452c10d916300b6157c2b981cb1f1a1aa49a181e311b21a4466d84211f2e3e741ba81950b3e03747c244ef9d820f3c2b080611f3a1aa40ca92d50da90a4e1698fa11d823e4c0548f8f06820a4c16384ef25d90a4e7608f9306823bec7c4803b0526090c1228f8d03c232ec11d855f0b7a336c7cb42d39f260b4c7c281950cfa3e7264dd16300d23e322b0c48f08421dec7cc42d39d82019c2b0842305a52e76163821a8db3104436c8f9896ab07645aa8f888e53065c08846d7858e105436b86a926864adc9648b9d0e523e2c82588d91f191ca61e785650e512e7620a8ec10abe0f243e38007075508562af8f99050a3e34034828d1f4202b405484190d964f6c3d492c50bb216bc33e8f971f3a141c25b84d71f0a3cd4083c30f0281002e167800b261e4cec9a4800f0429002e004800b020d2e6e14583b31f152dfe122926e96ab3e6420a8ec11f320f240b586028f07123c3c14b438b7a138428348d980d24c3a434c1191f211f461b98ece8f8b3e441738f828f0f179c7d047859f8e3b043b886028f0704447c1477187923b023b7c24505291c5e1738f908e0f109c1ba470185c23e4236ad3c51f09004e36592010d8e004c1fb46b580d2499a355cf8d1d4a3e1234ecf990767188476040778ad2108c98493490766004c03b462187923c2a248c4191f31044e000800b0225120e0308ec0886f4dac7c14431a0963e321f8c561078e10549b483c7082a0fc43c2843087e3001c1e3934300ba3b021edcf9107ab047476083cd1f350eb620a8f988617381c86c4081863e02040c341f988f2363c70541f783ee23647b341f7877a0f0c7ba418b9f5e40020c4cbf3064e2ed20b7c16f16a60cac5cd416f86520c9c5a0414d96aa0ca41938b4282772d441958b9881bb0c3c11840438276010c658814d023e049408c8ca519b20374654414d82763312073c59d0bd1010e09d82a300860b1c3c3404b86ce3aca021c19f02760a8c121814d00b206243c38cd51952010c0938ca505c2330c05d876f1992327c36a826304da4c7465e8cb5039e0fc43e88411082e32b4073819519b9010e300860903120a8c09d878702de048c17c8ca9029a010c33a804b2912085c0c5805110d9062e0a682a302761e1c33a9489042e05bc02c819f04f22e042f485930316066c07392ab1ed9012e317804b02e605544348cac831718ac317850f096906260b7813b02f105be0cf813b19b2144c5c7414d8276053465c40dd891203720a6c13b029a05bc0bcc11d198905be09d819f19b2144c6628115185632920a6c14d0276180430482a304861e1c6548c9f05f6330c652812319b2122408286dd0f12335420a9150829b0534a34813b19c2335420a8b9c829b053409d86010c120a8c17d8786829b0534131813b033e32a465e8cd502de01a420c81231d4e120c66c416f995232f466a8ca500d2106405d92de829b179c672813b808618ac1518179029a098c0c58309058e04ec17082e30312179c1888e1902de38b471b806923f653ea0c4c18b054618ac184813b05c60b84163814d02f2010ca3486030d524b54188816f8c5e35b43b793c51a6a367c0b9804a82770624034818b027604740bc803b02de07dc2f38d871b2a106434e41f78312062c31582a3027604740b78d7b02f2073c03486090c020c2417f8059029a00ec12194691b22180c35486ab27161a4438084110fa207e40738d610a8a06546bf8d8d080e10746c1416f82f206240e780690c121804151862b03160c2409d811d05fe016409182c7029a00ec3108243075a350c0b78d2b07aa51a46ac86030d521aac969869125aa1c0420893bb01fe04140fb81f901ce0c2c06193710a7606543998d5509221a6a1eac0690bce353c6ae841927b64c3c98e9343045a397c2d78d47080e352a1d6c17903120a8c315818b06120b1c01d80bb0ede47ec357805d28d2179c1e48eb508460fc20c4c2a30c56062c184813b023a048c163814d04c605e401d8d711a721dbc8fd86af00ba0f24724413b82760a8c315818b06120b1c0a6826302f2010c31783ad086e04a4025815502e606246d18d7110d237220c4c14d0c560a8c0c5813b02f20c241d68437025218bc021804b02e60b1c12181cf0312374c6b283d51b3106260a6862b0546062c09d817906120eb421b81290c5e010c025817302aa0b1c0c48d7b10d236b20c4c179039e053431582a3031604ec094862f0086012c0b98309058e090c0c48d8b1b760f561ea93c4831305e40e7814d027604a43178043009605cc01d8243031235843e887170e3a4d0c3c4805d07b651a20c4c14d0c560a8c0c5813b025218bc021804b02aa0c2416381a30df24b940c444838a261dc221bc2c7022a0b9c1888d34875b04ec151862b03160c24163817901b204a417383ad0a2630aa1d6c3111c6104ee151862b03160c24163814d04c601b40bc80430c021824152829d0486047c0928119027606c40dc83ad222e0bfc72b84112652362c05d8e4d07e301a496f43ad9a72349c0b7911b1a5505be0e782c7278a1b5436d931d066e1f4421b413b831618ac1518119024a047c18482c7029a098c0bc82a504860eb46a98d391a4e1dc40e783f102aa05bc69593c502761b6c1878337086f350c17092751a690fc677a8f3f031a34ac0828d4307ab1b5498e87d0875b062c31582a30232)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109c95b8f9d076e0dd43e28782828304147d08ec1084605020d3cec105da07447c68feb039a3e220a0c3cf0d3104167198ec1013a0a0c7cc8105015d041e7cb8d0d0eea1acc241410588523e5c68687750d660f7424140d5882a0ef46b340d39f161044005809d07663e84214842b1f2e3e74035836b0ee24dec981930f066e1aa498483b10f060b1c1188ec0817310440ec81e11f120a4c7c640139df23e64008cf91058e0b9c0088f82801b14942ad400b875a002c05c8fa10482003400982e31f0502e60698f8b0ad200340a0400b801a034c7c580131f0602e47d0856900163e4c5cd8f98817300340698f8b00263e0c05c828f05123e4c7c682cf1c0100360698f8b020a3e4c006828f00ef1a747d0400d801a035416381051f264c3c9a1810701a63e2c03b8f85005a1ad49008f8d039a332c7528f891fd6090c19f92711f1d041e1d48482820b004c7c180d31f160b3c06ac0d500263e0c05c92df001b00347ce80771f0a0084013809d00d63e5c21384d70cf602ba06ac00d1f3a01dc7c2809d015a03540358f9709ae141a06ac013259e3e0a069c0d301aa004c7c1828b042a3e4a06ac0d3050a3e34034827f1f1e0a2c7c993030dea03547c38341034d035606982851f1a01a40098f830d961b1c1468fa1015a00347ce80771f0a04142448f9b0a1203548f58f97096e0b42082c0d300263e0c1428f8d00d202e4016810681a73b040098f831f3202e401680d30d910356213840481a70f2400083aa801b00b419d8f8b020a0a2c5ce833b1f16041414580131f06123c03b8f8501aa034c05c802d19d633a46d786dd0eea4cec034806b001a3e347cb83b90abe3db411185bf05e2187a082cf930172004c7c183b51b5e4b9419d8f8b091e4cec46c8f8d050a090408243b586763e2c16380131f0600b410f821504350906016806900d63e341208f968677004c7c1848f01721a747d0832d005a01a40358f8d1f2e0a24120c5bd04810b8e05c832c828334648a983b8819f1084813407780263e0c0678f8b02820b3c7c982c700ee027419e4141875a0f5203bc2e31f42033c7c580131f0602e404e80ad051e0a247c98f8d059e0c3c03b83d50282108425b83b485c7033c34e8f8a8453027419d40cf826208a4171802d019e0f52171c0130042009c016809d0822108c2108fa11f3a0a3411180af0572035c228867a845300b4114828b0e02086a114cf9304523e7c2b6856f05c63e8421183d580263e0c03392ce85c73e842118067017200bc016809d058e086c8b193db015a3e34962830f028212dc2e18e951f2e487c1da4229875a004c098858105c60a342b88f8300ce02e4017801b0042009c016809d19d633a492d91fb045236bc7ce842b0a0e11440fd821a85c7396c83a85750c32035a118c05d000a083a089c113179108a60168b9c820f4cec067c2c7043d01de371934919f5004e00980771f420a0c7c7828f1f263e4476083d5023201843858f8680ef01dc7c58ec108463e440678f8500ce00b4173821f0abe0f5498640778922033c7c28067261e0f6c03b401380263e4c04e833d05c63e42068c4c51d7d004e0678f8500ce02e401685610ae639fc0098411085610a43658f9d1f2e1b1c34840138ae639fc2b080cf1f0a10dc7c5806701a200b404e81070abe08c47c682410452167c2de8f9d1f2e10842628012846302e401781d1061e1ad497d814108361c2425b8f97263a3a542cf823084532d0c12041078ae639fc2b080cf1f0a10dc7c580b9005e00b41d686030da23e5c11482410aee3e3425b81068da3158430180cf1f0a019c1d686cb0d8e0dac2f2809d0b3e0fdc357c4b70a0d180e2b080cf1f0a019c21b8f8b005e03441d686cb0d8e15cc73f80b9005a3e743018f970d23131490f830f1f1a09042cf836b07ed180e7c2822909ba3a52114c59f0b7a08a47c64573819e3e1403383ad24b515867d084231f2210dc7c58569019e3e14033930f26864c241ea92dd1d8113be7c684910d6910de38b802d0435040e08191fd1b6d10c62b88c98876b141c7ce42ed8ac6084438887890db100461768dc50d524d0c95b92d501fe004420a87c711b2157c21842ed800e000c01d80ff1f121b7482187750abe1f1a169c419261d054e15c80d102a5097e1e4842300d24c0c35482d304be15a47c590430c063e2212fc06908461b2c3ba93030d520f2412f42d38d961dd498186a90792157c12f429380d22dfa109c2cf1d8e084a087c7871f3d02767cc809d1f0606440cc8f851f3a019c6be8ec081bb0ef4368409d9f32105404e8f8b01ba123c7ce819b032a3e4c7c28f35059e0a4a06ecf99082a1dec76040a3886e3e4a04ecec1013a03740cc8f9d00b64d0c05191631f1a236420b8f9881471c5c06e409d81ba02a4051809d19d633a401d803d1f123e540ec821d0436192c176810f0fa1037606e8f82820b19f47d040dd820a3e845aa80dc820b3b0424882d3020a0004a06410585a64b1c02d8009208d0376054821d0ade3e7c054821b021a3e0c082848f1f3a066c0c780dd1f0d0416054821b021a3e0c7cf82c7043a157c08286dd23f61dd43578ec1079e017400383b486eb123c1db42d3858e458c7c680690152086c0ec8f891d82108c969429380ce4b7a06ec29305a63e847608f93015602a46758ce909de0b1c9e08f890076) (ReplayFast.packedGroup 6 0x7720b4c4e902d1037620a80dc89e74b0c2794b438cd23942465c2a31195258601b805c916712bc45948d98602449a434c669271106460c8927688bf172422f483da5e65592402c6271b111e8631387a08fa3172482247c78b9253320d0c63503411f16252939a814f19cc053478181e61e023c3c5cb299d1e1631494ee8e4b173439247838b9a3c0a12ec31b04b91dee15b94788ef316249d8477580fe416a3b9c05124711dc60c98f448ed7135c2bb404b8782012a0fbc1f7079a0f141df8f648e2f03dc0778cce8b3316641c792070c1a54fa38ac3951baa481c30c852908fa372c9d447118b2a4aa2387c21d208614a42ac41db83b646ba385c2a327d20972384c647251a4904988828d1df51c0618e925286770c7419d46f5842e07aa371c63d064e4ecc93486828dbb0364a6d46d98c463f0a36bc647249d1b56192917902ae36aa368c19f05224d3a364d39923d91aae24b833282270c6c089469d8b1a4aa234cc0e321911a461ce804f081518861d1837927ba1f6485887d6881b0ff41c4840c8c0717242e68a8e8aeb18943138c228ae746bc13a45718a4a00fc2b6c38f1c55158641e85f089df01a499f447580a611d2248caad1da1120e15782c288f70be417d828b03c511b609b9178886f189c6ef4423a4620b5a210c6390823188c9c7440585661f321f8c78d0c5241a43e643db8c521f2c338875b0e7a0f6a1eec5cd03e61ebc39a83dba7a6152a1eac5150be644a42e143d3802618648a743b9a13a1fec40187350e921d8c9b891ed0ed629ea1dbd0e31bb90ed6909800480b30b542e34023851e066c1da8023076e19ec26b840a8047066c2158505051e066c1da83b9063a061c01185e70a26048c1b14023833610ac283805900460c740cd828f0856135c19e830106c642e402f9089054646c21dcc28f17b90ede0cd828f073e01bc1dad19106710ece28b86410bfd0eb622484011af211f2133c5c92a4100462928013001a46540ed804d04ce00421d5c38f0ab90dd62c1863526610c5692387fb0e921e64a148314869b109c10a4003883e000a19dc30120f50cde2da90ab06250bc618d925285db38845a642e989f64242173c031047208fc14487f885c714cc00942d1805a006c10242938f5e1cd48d1854a850b18a48f241df8bbe077a12fc39708f909062ed941484630c7c0c0422984ea40742054223881e102c10ac36f1d2908460e1870e83c313a44b041d380e6016414693fe834f01cc2138ff882d7183c30e82f882830c746fc411385460d6a052c0590149043e098830f09c20fac93f410789d2038c92b846c820b0e3423f4103872611ec30c8e2a81ab174488a40d38ba2421205cc2d9090e48d2051d079260e08b43bc813c813b089c83c40958ba2490a040c58f007d01de2c4855080b7066c28240138802171a008c08f0132482411d400ba9723172004d1df0551001e9ce91df2741001618e835e80070da47e04001875a00440028f8b000201dc7c18ec1258e000c01d92df1f120b1c051400180ee3e0c00380991d82002c04e8ceb19d201a4033800100123e347c2805b03c2407c3548ccb25aa03fc040834d1a5d00160098f8f012a0cfc0e98ec100b6000400240958022001c04c809d0671001603b8f831d824c0c98792c71efa1aa49a4800500c20ea41084013802201dc7c18ec1250a3e44163834f002601a403386aa8027004c7cc40119d8201dc7c18f9300224dac7c5401180223b0404a803b1f12028e0ec80070132086a04acec1258e004403b8f831f2602547c582cf1055025664d801181463e2c00880b91f2a002c0348f8d03c201ac7cb8007012a44747c48009058e01dc7c18ec101fe4a0ca0940b98022002400082c700ee3e0c7608f9907a6411c02e40119d824c0c3548f990022397c7ca4011800e4c0c35480950126002c6758ce9002202dc7c882dd05d202943c28f88814b07643e8401180223b02051c0771f063e4c9b58ec080ef01dc005809d02220eb416380a31f1602942b48565021d02967608f990792044a051c00b013a1c5c08840779f1e001c1488869016d001e7cc80071f163b0404e862101a60f2420a8fa100ee3e340388289015e2014936407780d21054009d40b1d81001e0098007051a4d2a003cf9900b2004c760809d000e3e7c71983dd015e01dc1f88fa1017210ac21482231f3a3e5c16387c5091e040c6db80030eea1acc6e240779f3e157c76083dd07e23e842148106800f004c03b855f01463b046e28035000e00f401d87c71f2a3e243b9855503b21cbc69682048147105476083c902d501de009809d043a02e48de40139f1e004c7608f990792105403b80d51f2d01de052809d00e6395c7c580a31f3e179c03b40d5a3ce3432052cceb19d203540528bcc81ab028c7cf8ec119d633a42f38fa11f3219dc130825f1f1902961f78f908027004c7c580a31f3e179c2b48fa08027157c00940a39d82028c2af80a50461004e0098ec0814b1594051c0a31d821b5c7cc40a39f22035405180a50451028e76080591f16015c05140d5820a3e8404e80d51f16069c94a84ee81ab05040828e330b02027472b90751f323b041e78e33001633ac67482151f124f040ec864b0fa23e5406a803d0e29050676081410463004c7c541e383c6087210acec1079e00ec208800b013a336c02e8f970d52)) (q (ReplayFast.packedGroup 6 0x45e27cdd00921d213b47ccc1311d853e5e19581371f1e150c99b453ba0b214eca6a4f8f826e139c7c74f95a2c615e22bac32b056618fc6208c270aea10f427291db0eee1fa428c87fb266a311c83c822507a93e4e07190ca9f230cac15986330cae421c3ec87d70e921cfc89a831329751ad619582b30c6636648e187d90fae3a7c3a4873f084a41e435a82d69f1f1fa499a930698674ebc61941e183c2257427484e7183d08fe1798b4905e60cac5c841e783ce08fa7c6c2a70bd93e2e18d924a8c43145c31a86230c413e261138d28974b24ec2738ba49f0f0abc3c34f759eea26d27c2cbad1e6a4cda7c1d409221207b47b3c0d91ecd3df61bc935d1ba13dd60f9899c9ee32cdc53892db15c53d9e74d942324c53cd679a8b0a9e8b0c7c9de4f3f8c3215fa79ac1f315393cce0c994a89e2312949c34dc98c6e104200bc0171b91367e00b8d9e9b83005c6e04db7802e36da3b9c0170ee52e6e00b8b9a9af7005c6bd4717802e1c5a3b8c0170ee1158600b85608e2b005c38a4059802e01620d3c017034d3c1e00b91e8999f005c66743b5802e0ed20efc01703bd07ee00b81fa9b7b005c6de4ec5802e3b12781c0172659389600b8e249df7005c7ef4ef5802e3f420dac017036905d600b81749dc7005c82e4def802e37ba767c017252936ce00b8db29a23005c6884da7802e369a1cfc017073d3b1e00b92129adf005c8f840af802e02ba019c017006514f600b91c08a6f1adc26f40578c6e10ec159853d00ae14dc2a087a08a7b18dc21d8d6f0ca61f643c684050a7a4a9a760c343044a0a448c94ebf863a36fa75ac4b1270d3aaea55849727353a9e1f591ee9d4b47bc2ce4e979d2e023a6abc50b0a2654240588d5715963a5e00f8576974714ac7b841e189ca078252fc4970a25215e24d8b5a909b160c506484789362e8a421c69124110b5600b82d4906f4d7c6134831892e39040bb40d5844a0352249c4011be6137c8f0845102950a961c3847680df005c0469263053a0a9474d818500de554c1fd83f90f7a00b424947b38ad23cca1d8c3c32209005e00b8843038a0fd441b4375855e0dd21b6c31d2635037606e83b106da1192351c4ed237515ae0e283f4875f4b241d743b1882a0ec2192c32514be46fa00bc0171d2e20da00bc843002e1a8c18288571d4e213475588470b0620c49ee87e30ec61f7c3d985170c6a20dc1fa819f068e0a442f685d10a1615ac2768ea49d670c7c1394eaba03620da753c8370b26401c42146a38d4620da72ac48920cd34e61568d388d47005c18484b3254914e624d86a309d2395202bc53920a5005e4218057106e12bc09681b9002e43e441b4ea58ad215944034e97895e210a73ec4e9289139b63238664901710ec4054e5ba5e218646f94e5589364a9a71fc48920c938de0dd952c96ff284452085851489185e5bf90cf1ef1184630d86110c2e18742bd923320e938b62c0909297032e042ce4e2b872a40ca70fd1f7058217f494c4e0b8b2a12ac72541038952040a703c2af0e6a334c3e681ed0a2a1562555caab09362a82700d00f1caa40aa6ffd3fd1379377e6ef8ffc9bf726046fcc4f112ed01be037900c9bbf3eec0b081571f5536766ce8b229bb74c441ce4dd7929604dc5f14dd380ca01ac7d94dcf826e3f2a6e4d1c108f9033e03380ce8913123c244918e9b8b11045f74dc18cd6187c6dbc4511b6d08c60dc82309b6f113c019476b86de1daa6d8c513031e142a6d7ced107ae156a6d6c04d040d368e0e8822c8a6714cc11b85c287b3519c1ec86d881af114406b4d9f80e23c1a6cec4f1163536668e191c92689365e47b858311e5365624f8a9698970a1c6254d8d885617b26c4c5f1081602cc5654c91832a109c562802f1d312b2e205869f08112b1e5658ac70b9632426c1c6750ce6209c135840f0aaa17c26bed3e50b1609ac2f84d7b895e38926b8c1ed19a51fbe20087ee9adb0c7c47b4d67a576186470b4d65826243726b0c4a90209108e21183449abb089418b4d5595ee245409b8ae09a9718948fc4d4384d209c42ad84070b8d34e631c90ca9a6f258c2738c30917f22fc9759314918b188c4624d35845217b2697d55d13811b6e193812a842b10a410a44d9864a0acc31c87410ebe0b641a186db09b134b6285851309da34b2641c75f0ff60d1464192e28db74bfc36d4d2d833e4022695c06d04e90ce69bf83389a4f0a3c19c412b9dc60d1207cc21d209609fc13a4021805e007c07c4017802e00840954d23a8e227ea68dc63321950c5609b84e706292496566892501c62ce2263cd1b098d04ae07c812a9a370c9c68d4d1d839e07348774d1b8656249a641c19f1905346692b8688959f2b849838ace9a1b4b8c9d688a49a174cd42fb8a7a99fb33f487e4d09864a45e267eccf5064e250267dd1c7202511ee30d847a99eb2fc4274895299e3168c1164ced8702041a675cbf50ba62fda674cd371149336e4f485c913d91b263648ddc999748f46094cc99992270a1dcc32505660ee46d04cc9928e038c5dc4cc3976a436c4a14cb1845609d22dfc5bf0c3d32b687392e2993707b47d3495b820e256a64cc15723d9317686082c297bb0c9c3fb4bc981c62f22189d1790626040494392fa97930cac97e4b9d865648d25cdc0ed01ea00ca264c4e509912dfe1e3945c96ab0ff49eb41dd8b96) (q (ReplayFast.packedGroup 6 0x13a42728982849f128473540d7828e035a124c331015d08c621d80e318ba119a105d34528b6544a0add2632aa638a402a94548173015c5b080b902b630fc5d68c410f8a25a41598625184e13a4585883704162a7479a85cd0d59082e1188c37063619ac33b86050c02181c58582b30c4a0cac31f90db0e661cf48e3873f266a0b5c983820b0262137461784ed08760ecc3438c450ba215fa118c2b30c4a18fc09b843d260e1d2c3a787b10f3a145c28c82311a49056e02b815b187d08c66228ea7188d056e05c8057188208c4788815a84632eb40a08b0b037e0c745b0832b04623e1409887e5030108c63358bad161606fc5b082b3223e478c30382e9067a0a3c14390851196093c2c081ed0f8e311a0adc057184e2eb405c8b0b037e30dc0ad8a5f1a31056e02b8c41175a02e458581bf063a2d8419580d9030204c47c2911f16f2347c77b88ca8173015c05c8c3e820319a426940b980ae2fac5b080b9092e34b205cc05717d62d8458580b9175a0acc08084a51a5904064b48c41184e20dc97781071a3217241bc8c372412311a05cc05718822d845d6832b066a02e47888100817317242e68c47153a02e43348e6723c5040602b8b0b17d62eb419a8b61065631044588575186e19ac05c8e6722b2478c79a875329a502e65858beb16c206e499c851309da048ca6a8e9b1e69015e11880b91396015c080849702b609245d38c39062a3e647208733090d0c565038623026e3e3c2e485cd10aa3e2c54b4249846202e44e58057020238cc4ef832b092e3f242768513221e16042b0415b8462239a080cddd0fb21f5c3a4810102b60cac8bc8f99026e14ec619415b9752056c1788f7082b737743ec862f174a3fc4538831b1c5e4a7c5d5410192763a7c2768fc912c5015e05c8eab139602e4118810102b637743ec874920f20894983813702620acc3eb873f0c720cac16b820b1d3e43f421284ed238e188c124805709ba10e43078619080a473c28b851907aa310a02bc6390c46078460f8d3b1fe2015c2e48da309ee1e9c38e42498e6a308c86d8b0882b708c405c89cb020237743ec87351742436c57141019bba1f644b2893b065643f42e88d6b0e9224049839079044e3fc4098822512ce0f4c0f040c1863638ba05cc231047e0304080815b04922e9c24b863912c602e427683150d0630c43fd8e410e6a121e06c881c81730acc31c8487260e1d2c3a88743100602e46144487826204dc7618c30849337745d387d90fae1d247cc917912c604dc618415b820218e411f8249092e2a640ad894b0a1613b418a868317c61fec418873501b24424578415b8566125c31c8847090e1e8c0cf850d09da443c34185830ff61ff43a4874320f245e416b815b0b463fc42e49320890f0acc24b8639090e067c28684ed221e1a0c2c187fb0ffa1d243a181a320f20b5c58286f8890f4024831848712bd211e42b90e91f3630ca124cddd0fee1f643eb84ed0e9209247cc9179108e375a124cb9126fa12947214101847e2cdc5a48101236e040424b824910ae47b2124c75d238e092497141018fee1b24276819f16ba129428640c18462030408094ab092e08fc54c895d0da605dc24b88570f452d6e212926e8f470acc31c83450256402496c906321d2108c3af8583084a121c09b874909ee41e43d18b05a6924bea369c6d31845257624b895d12ca252c24d8857056618e41a2812b20c6108c3af85830e920c4a54ccd2d1721215e0cf85128b47188c36c877723ca16043fd829107734dbc9a2424989da142a080c0c110ae2d62060c231047e2a6431c85a30cae1f643eb87490f1a1cfc3fb90fd084a2e9c159930720f2421c16b806701820744124810126fa0ee40ab815b065a512461041018c72195c3ec862319ea2f7c69d8ff100ae33c49bb81008b472a6431c823f1bba1fdc87e87d90fae13b421287490e7e2c14159930720f20b5c0e882490b464df41dc815b207e34ec7f893f119e1168e311894b17be13a402b8be0849337743f187630fee43f421287d9184625945f38fff0686168c12484ee960b2e446c9937c953308fc59b8b490fee1b24276819f0a1e2d720a0c1bf06da0504748819b0a1d2a5630a924a8a770cac6ee87d90e922c141db92db07be07b429d8a94846308c450444d98b924252118c231037e272c4ef8a5f09b114ee11288ca89b306fc7cf4231847e2d6c11884d915322f9415986390c4630e4656849701e6363c7208439160e33a429d910e99d330c42788c28995b05541dc4a999e2208c2423ce9f2a061b2226cc2311e222e9a118ca09108e08fc5ad823109b206e40bb8f9e89b30acc0aa84d9160606e41dc84970a1a13b484e9009195a53540fa922889b30acc31c815503720ee424b849b0a1a13b48878683213a160c3fd87fd0e921d0c189909887730acc8e18e9f1b321b243ec84250e923fcc53d423198462f9c58481b90772136424b850d09da32b468694d524f20364098825304622a6226cc639238633a47dc8edf0fb21f8c09880d90e921d8c118832515310ee626c8f9f092e126c28684ed07713e7e92e8e9e89b30acc31184e5274a19c48788777244a1d8c3a8832509b1211e11f8b5b17422e9c5c8884726fa540c3fb4f9d811a060a5adcb5d166e3c445a48b5d03722d645ad849b24ba2f727ccc32b238e4cd491a84ed1f32) (ReplayFast.packedGroup 6 0x23842e584e91c8a038c4d7481d92be20746198e2d0abe30c461740578c9e015a61fc04b139530c66188d229867012c327858900ad30c66ee87d7238e36846cc842506521cfc3ec8735137e2124a048265297530be02589d4903b012c3278057103a30a6025864f00ae16241118c29137e28fc4d3832b044e48846ee4c298096272c2c489d498470484091835c98430e542ae4c1f8c6e18d458f4beb954213945584be58712481a5f1c085081501460268051030d06d60da81868b47168c588439b87160e6a576c395240d1aae28a92e88a475004276917e86930d2433b439b8a460e6c03f42838a4a15b2025c04b20362bb40258e330b020a0c6ea87c70d562f6c5f0c53d17363f52355caed0b0217a42e893d90be20a0c3e2921d0a1e144c27686aa97b302442874b0989f6143a3e3c01b07362c242c08dd50c5a38cc90386190c2618343e34bc5879e0f1c7744283809616044e78282975306c409349cf8c5a17a42f889cf174a10a49f68d7504d638ba5d2c2a30816472c3f649cf8be20a8c2f4862d28c64f942f08d7d071219dc4e780cc8507012c576864f007e2e942c085e90fc217c44808d890ba2125c1418d750bba10043878bc517b212445d44bd9821a141c3d14bc5a05a49741994ba985ea08bc0934ba5a7ca4734a3193e500aa148c325862d1c6616042bd8ee3042e17a42f88d891b82176c2f0939d19dd2e461808331021a0bd2576caed2036012a5b0cbfd09362fc24b6d3c912d92d260c98d26961338cc2c0855d0ab20e6c6de4b058aba0e246f74aed8096193c573803f0c9e12d42c083cb140a280c473848713692b9e71985811baa0e54715920715c714a45cd4a5f813602ac0e449cf9d320ce42f8840b04da300a426c5e9109a36224aecddd0fc61d8c3ec8749064e0edc4e793b2920317a4a1e8d88909b17448eb48478b9a1724564479b892a2b2a3cac4970fc11dd671985810bd217c40ef804317b1012e02582ab0eea1de625787e08eeb012c2bcd4ed14690f4618e9450857306ac1ae42ab8ef221343bc8a0a83d307a42e2422392ba277a025c04b0b02088c19887748447160402587a7212638cc2f8833b054e0aac0e285e90a1e10ac6b784fb0af2088a155c04b060216041e885f1054e0a7c3278e3305720aac05781af021a2b9a15cc04b07a20aac1808e330b0217c4763810d0c960be415c833b0f2a0f5c1f347958b02012c15583011c6617c476381af021a049a239d323142d0f46025830108e606bc08683d1024d1dd69dc8e330b023b1c2f844739c6611cc02546f99c6611ce2c085e90be2178476343d18b0217a42f085f1054e1be419890931c6611cc2078c9d02e649346578cab1a920f4495a44738c5e192c0298473070e47d477183ef08620bda385c4491af11be671985811d8e3adc05745799d2e3622296c5c9135513cea3789ba892b025ca62444586361c2a216c49d14490ff6317866b0892187a02fc14f09e5012e02f804b07c712a42c08219871a0f8a0c4ce330b0236cc2f840ff906200ca03fc62f0a7a07ea025c1890432012c276805f1c66169c2e885e100fe03fc108c4af1b610626025805f1c6616042bc8189033608442f1807e8423012c0c4819b0b02017c2bc8e330bde0a0403f41898b02017c2bc804b1c6617a42f1807f033241f207fd4f7066501fe28288b3015d012e02f879b0df203fc025852b0bb64bc2025c0ff00be0844296821704321e6c31982c71c660ff403f84950522195c3f187630fae1e543ec878d0e6a1dd421689b313ea11144238d3b1202334c3fb804b0a8606223bac42d19e912562c085ef0ba2111667e8494885b4ecc423407f888a01fa1fec3f9085901fe78980af00fe1dd41fe80329203195c3f187630cfa34ec1a18cca888b043422242ab8bc2169a07fc05f0f3608442d385d1055603fc19947a78bb617a2216c5e1085908462c08210892b43f44239467064e332a222c145033903fe2788a2c8097512421d92a7088a125407f91fd00951e6e2c094f704234ee4108452d80be16042bc821129ee14b437cc3230b0237ac87e452d80be192c2c08eed0d820fa226fcc5525e508467198581095e08442f4879b0df10aae4fa90fd064e278a02fc4df1202169c2e885e10a5a187415c82b700be13b427e85050666065424b883108ee05d4270405f8a5a0adc15c82ab0c3a169c31985d11202137c691805f092e0ccc87e8a5f064e36d43d3911101b211f41cb81748a5b169c2e8890109be18bc325805f092e0ccc87e8a5f064619ac22484310d81017e26f8e330b0214b402f8217153b2a6423c8477070e2e6a54cc44b153214f2296ce330a592a665cd839708fd14b6297852c952f14140ca84e094e3186438b84788a5b18642968b9b08f1240626f86d1894a1f8226fc95f0b4e1744368890080ff137c0a2807f015d297e6748a578b1228d203fc40b09b601fc6db46d18b4e17444af833309da18cc69185810be21b44287496584e636b413b495f903a281424d8a0292bb16244f449019a4643f419389e6916313945e248578086300a423c94119b6519a41bca57138520c68da8478903b16243f2c49f14311f8671985811c491f1e3b9847c8f4f2b8c2c48aec8f47046c28746f98bc602ba2bcc5e10af11ab62c494608b4713a448f457589e24b8a29dc4e71b9d121e27487e0862b)))) (q (q (ReplayFast.packedGroup 6 0x19543ec8735186644245428afb0876146457087cc986718e439a87bb22122bec57a849b18652ff602d822329fe2ff4788817697fb18e45fe8c3f0ca61f643d78c40987f06e474d4bfd8c720364079903b15e5088e1118c3f0b1f193c01f4223987e016c31c822316c2194c3eb8bf117fa10ec2c78c110a3a2f2457c4c3f8446016c31c8b610ca61f643118bf117fa303c21d8519080a2e62111c223293e46e2111cc3f01e63b5c0f68222987f016c31c86530fb21eec39a87af181e332c28c900f26260de40f68ba7187d2e960f68d6692ef25dc2738c64950b2bd45428ba517fd348e8848afa9a33165c7404d0d8caa1f643dd85c90a32516461891d495c30ab45704c5d8caa1f64311851928b21f341bc8c5c99fb0eec9594325a81226ac19289ec99ef27544cb9297135d33c64e68fff11c133be9ac803e995b30c48074c5d8872443262dc1ed1dad315639a9409185e4422624c597075503be07b80ef1b79310e31c86530b921f5c156949312c627ca620c9fb09fe4c4a570c2b315c130fe57c940f151130ce2e490e10a324edc618c1ed06f22e9a617c1ed01b23b5a614c4a524312f9631490b480df0c7c0374b7f863638da155c2ab16fd2e3604d8b8c8a4f149c5f24c2580ce374a60bc44b29e52f8631490b08d1f030c347470f8b92391a384c58d0e111b9613f870e889b00ec37243b38c4a0eca0fcc44d03f12f26314943496cb2d945604715a1fe1c525c6c0a11e0529ae02d8b8d252e29aa5d3cf452a3640ba1bec37d0a3615225d2c2ad0f0d2d9e32c87d90e6a1ebc28c8f7d201d2d966ca8aa09607369c0c04ae79c6638924b1c6230a32516422c869a925325ac2738c489217242c27484e51259242e5b284e712511dd64aa84e7180d1ca647e84e714e91b265b48fff12611afe5f68fff129d0f8e4a384e9177107666e28bec833b188c3e184110f5617cc31b86390a922dd2096c19b1d21031e09680c70e51062662d84e91315050e0719448825f506c5b440c7825e031c096405b80b60f8c0ec407d833e1b2202dc1d90312016c046804b0b02424c19a890b02aa090c1dd864f061245647eb807d1ac61afa084c1430212067237cccd328122d020c4c05b0df2025c04d81888df3258c055805b0b02424c37c8775286217a42148ba4959f010c33b4963a8fe1be60ec858f03b21de456794f70b02242c87e85d1282e242ca7b804b0c66195c3f187630df20d0c6658962959f38b402d46118c1218420e0c1c1054e02da4a0c43f2a2d05660ac8fad1f7a41da37cc6f919ea3b244a04a938c7250ca3cad26118f5016e02d879503b216041d58fe5297a15b202dc79503b253fc02d85788f2b160402d89008d5b35545674433871a0f9a127c58313f9088e7dc8af880b7093c02d949f03b1016e0ec858f00b5025631691de80b7093c0ec94ff29ee076412794ff00b6242c2c090fd1bba1f643f187490ec6025402589dd134a2d4404e8c1280b738cc127822303b21604a0a85f123c217442f08ec703560c74219866b2122051433b805b06ba361426fc2031bfe3832219c6330cae1f5c8e384df21fa22c419584328447088c0ec94ff049d06ee04c8097013606ec19e83b4844707642c794150ba253dc11187951fa5088e02582230d5a295c8548b828df31be45b34a8b83662c2252bca5714d217245354a578b9617345c64963a9ee519a368c6031516305a356c6ad0446089c368490b80960b6a3e3c90b29051e5687e832b19b51ab602589c6885b2a9c55185cb18c1093e0ec858f03b21ab412788dd09d2267c4d284a10fc1093e0ec842d0f2a23c427484e7143228d41278a2e8f2b07643ca849725b6237c27489b7094226f23cac5810fc20864248c491142d10b60ec804b0b022384274842d13a6128410c46ad8d5a1e5429689a68f2b172c2e68a3e8d5b1ab4368863903b2160469d84970fc20864a7b46d18096265a356c1d90b02519c24b87e104321ab44de947b055a489447880e314311ab6111842d009626bca7589d48867012c4e9442d80962732111c04b13b107660ec8ae70865076635681d9085a088ca5b442d83b234ba111c6d10f2a10b41118c3e8da310b450446b589d2038c861442d885a1ab6327803f08670764155442d83b234bc0ec94b703b2012c2c3849f13ae18e432b87d90e6a436c4794223a09a239a0ecc2230da20762111ca0903b238cc2c086ad0866088c5ed8dd50f8e2f82111c6ad0abe38b42c48c2f0446348c21686b4886716042198a5692bf0f1c1e78f508d5b1604356843388660762356cc29092e1f84356481d8c661a0227dc4fb14051946399873f2409076640e8581139e0762248c4e911dd095e16d868083b30764327881d007e4f94025858109222ab418485e90bc617c4601921d0222049a0ecc81d27ca07b402582571c5a07645ac8c25152619445ac9409160519463999335013a2e820ecc257103a193c01f804b0b0217a42e881d9092e19443f08963160e2d745e48ba684af38b412b44fb893a284a12bc4fb103a4f94025858103da273450e899f13c218cc195809d0b96089c3a687510dc2200c12b942d0d0113ee71684fa8df313a449744fb893e0766025881d0c9e00fca31837927ca07b44af80550c5a16041008c3103b236242f485f10df2101c2f08cef19ee13ec5ec4c319f7226f24afc9d9132e) (q (ReplayFast.packedGroup 6 0xe5452d840f009a005c63e808f01363a5490548278a1610246d892b88ed7142c28985930ac11b56242944a8d931b2448e84e512311b2627484e7161d121e47684e511d1118e4a684e717dd10463d787bb201e532481543ab862a315c273896e870b3134274897886d3262c2738c7a833b2d5477141479a5240841b4841f070904be0a3803280fb229464c937080f301e4097819d16ae0eac49a89c300b64e043f1876300fa125c289850b033e13b41a3945b100d01f68a18b6d094a144c03e8b448757193c0ce8775033a06e403c812f138629ac18f808d0a1e103c0c1876b2aa5057e24f9142825f0eac0af8079025e19bc02d86330caa33c43ec412f8c66016c03c815f07561b642e5812f11f6298c524848714c904be03c815f0756016c32a87d90f1a1cd43eb812f0c9e0c244e785970b1610442318ad512563f7459d44638c5a126c21d9449254e24941bc840f0aae209c2ad851517ca26ba208cb6316d60ea45ac43ab833a2ff409742679696099c93e89270ca6038c3ec878d169651245a6415f8c9e067425283ab025f104403c8adb16a6057c337819d00b62dd431b86550fb21cd4231812f0d9206e436a875994d225745a046d59d3603649df446388221b540ce441180f2016c67b86330822057c03c805b0eb2090c28c866f0caa51648ea87d90fae0de402487350f762734274846306fe258c4889371100b0ac43f5d4f111451d663198d0c882318cc02d819d094a51641bc84771cca112c3ac850a84cf2d2c24d8b4c82bf016c03c815f04ce1b642e48adb12622da409793f684cf016c03c819d02be06e41338adb16ea2da409792e1100a036474d8a5684cf172420894ff0c6e188c8c3826716c5057e03c805b033a12940af85c90dab1294289819f00f22d4c02d816f0255057e208863715aa231406c815f08fd0c9649784e716f503b687f8ed71c2e03b407a8dbc833b01e44e9415f86f2067203cc07902be270c31c805b0caa1f6439a87e30ec61d2419289fe82bf255c12180790c72016c4e182ad02be14d436a89592196332431c86550fb21d2407082ad219601143f591be92b301e44e1895702be1b54156863900b62b3c4ac46d5855a18e402d8103092e432c6178fb882bf01e44e182ad12ae18e402d89ff2196057c47a80e31439057e31c805b0caa1f643a489c3055a432c06c80e10c9e188c6b088f515c212948c28fd508fe10e41bc87cd0172057c54c853f18ea2f5c24e86d482bf139c0af8d0917952b864e182ad0c72016c32a87d90e92432c32780b9271a1b545e94acf9f262fda54cc05b0339255e03c863900b6255c32a87d90fc61cd43b18f831385255e327895703721dd4a7f808d081e3a6c289955306de11d24abc0791825088e2748222929f1464a2c8c31262524e6a328512917331642728c78914734f4a608d28906b31e427389888757040c788839506120eac23f47e5974212745d74775a9fe00fa3b3c03f0ada31242948fe519de08021d5c3ab081d1d1631c86550fb21cd488480d918b60382369d3f31621056e3f286d280f318e403c805b0caa1f8c3b187d7238e082a053c08d02b638a40538ace8d4703cc61f422389ca2542081d0ff18fa2a6495d40798d46040c111863900b619543ec873500f21d143b385cb13e63ffc4724767949a23fc86d8a828e8b088c02d81030d4601e425287670c2a11246ab924a80f318e432a87d90e6a193c184807913e61d1441a8af48e8b18e432a807913e61f64311843b09361dd44a784e9122a1d1449c858b1c0d1dd6257859722ed01e631c86550fb21cd42528d19114601e424e877515e9228e39a8af10eeb2e94a04407995c212948bb858b0ece10e430c80792046228c63e853c8ecf129495d46bf895e0fd4204850b0d7b109c5b841d9aa220762351c6a30446016c31c86550fb21ebc39a86bf0d7a1d9c6198af28ecf05dc62146bf95f6255486d8bf28d7b0eec31c86550fb21724a2c86bd0d7e2bd4579849b08c634ea35fc63928b219543ec87af262601243dd8d3d0a3217243eb8623055a07bc21087cd0d7e258c05f84430ecd1af63c688b9122a2bd473e8af28d47040c11186a28d5714642a4949d0d351a8e02d86ab0c7219543ec8799094a1af406c918508f211fc21c837928b22ffc57d8be7180e1dd424e94931ba21694351850a8d7b18e432a87d90e6a188c69191090b92516448a877706f2139c7328af68d57016c6b086390caa1f6439a80d91a462b8462e41038206088c02d91b90d561af467a894f8c72194c3ec878d129e2bd45788af31882480a4a7c6390ca61f6439a940903da4f943a290db12972f7c5f683a917e91d164a5894f0752255a35ec6ab1366016c31c91b90ca631543ec46ab80b618e48dc86530fb2349c57c805b23722d9c60743ab993a4b5c35e4103844618e402d86230e8a165c0818b610ca61f6467a83ab03da511457a8af315c21aaa41ad0db129d040e08190cd01ea03b441a8dbc8e8b088c31c805b0e8a2d8432987d91a4f33d4607862327951d1602d84a90e8a086421c859315c201e46084ccb8b921042542c4d7032a4ae2111c22317fa2a12355c78d08764a9c35587cc98830de41d4946315f92ff6a7f858e950b2ff402d822303722a14a7f863908aa05dc32987d90f5e3a6c6204a8581b22a12619cf0515e12a1631c805b0c46) (ReplayFast.packedGroup 6 0x108456c491d880249ec303860509b61384978819517c6077a0e3d09f1ad6071c2ef911f20e6143a488c44908020eb48b58379005a2a7c2a443578c4a244c488891d1242246c1598a1480ef0d5c289401da702007403b831b09b21f7a545c31b09b30a8c26c401d951600744e1807727021f643a48b8701c207b4465822520f227b2545c0771ad617447088323121b071488f438d871a36f203bc01d1516243429a8c2f189a01dc55d86d8921b2a2c00e890d27021f6439a87d7185e31345538fff14ce3e645504aa78a6a20dc52b90db1f322a9a626d3810fb21d2494b89c3013a2b62617ca77252e2baa486c01d27021f643d7890c951700749c087d90f5e2a2c2e888fb121a4e043ec87490c4a14d46178cf7224604dc9838a56985f4e043ec874919ee139c7f886d90b9229f2486c5350e064c4c4e1929712192a2e40384ed203123ee5458e331f1a17b456583f91d8d06ce0098dd7046e36da0a8c08b0722465203bcab109ce242200ec077063619a4925801d27021f643a48735137a274c07081ed1196089483c89e121b6238a03bc01d27021f6431280770eee0544a3e914482a34e043ec87af28e6168c2248dd7189a0eb203bd3810fb21d2429a85cd00ee265c0708dc10e0501de2e68a55003b007403b85db1ad501de00e85351c66193c15185f11a4e12bc2ce401d8cd24e043ec87af0a6a373447d82410a56176c4ed91ef08d23e343fc92f10bda0fec02b82391d9e007401681b31b62023c0a8840f185e0de423a862f00ee0fbc0c5870291f74e043ec86251b9a1ddc327853511f6139c69d89bb28de451269dc401081648246c48acb016234ec2ce48fb9b9a14d447d8703252e4d844904dd7a5e237cc6e9c5d12ab11dae3b586c89b9b14d42e688fb132e4e043ec87491b8203844ca4dc19b8226626e2c4271d8d370683c9307044a04c409b83d309e523ee47d88f90e060382678c38119e1071e0d981c69b7b12841f24dad89e23f2c0ab90089b4f1f643f187350e921d8c03e4da3a6e2334c06c853f17ca10e47ea4d9581c60b142a38f149b2714ac0fd4d8f844a5522143c0a9050e0b9a6b9c0e311891dae94b89028deb38cc3b5452f8a5e1bd2225c62f1c5d0a9622582a486270acc1894d438c5235ca3d6c6250f59320e1938c82836b529c0da4ac98a4a350a118c4e90461296620a951c800f474c0034a49893e153a1baca7d06ea2b224e3c2ad055e271a405ca49149629645288a4f0566145c311849b10150ba686f939f05d136368928e1089b335ac2e884d8987b174487a435786ae349a5f6d10b25a12d961e18f26954b160c4e0947b13ad11864d3858313510a4e6ff85511d162cb49c087d9252e0a4c2308aa48f9f193ca5a929716c900160db80048dff1bfc3e74baf893e4a023f2c7e50936553248cc31f12310e6e316866b217e1124732877b07352b8e316861f15c611e2586d38d187925ae5f687e30ec61f643a48735161a25ac03e8bae9afb11045f2447b815a4942077c61901de11f2188c6190c2611ea07bc01b01ee556a065c0cb1b5d05666ef8ed90622056237ac2b70de9079e3258c970e1a3cfc0f34d639b1a14126abc3012279355627e917522da3d4c1e48ce89a770f842894d2f87c2142a2a7c0e30a9e3c5c3294d2981c6539c86d4d278bda144c6d881c7838e077a691d3a721b51c6683f871896370bb411f83a902992c1e58d849d160d34660d881c303bd34361f084b49a1341b401f4cf793a228c44d1809d13c933d621d88ea99e3127c21f4cef8b0235d402d4abf8b2e157255dcabf0b922aea664c52b0afd327611283eb03ad326614e85ec98fb146428e8a3c98ef10f4a8a4a158882535a476ce2711d9121e24384e709d2285262ed4f71475316e2c082fd00b531662f6939d1fd6103c02a8ace92df3d1c1e4896e86e7156c1b98f3898ab45040474c4d8a2a3732173c1df0b850b5616a82e700652f5e6269410953f14545eb4903920613a42738a9e989b186479d4b3b9672126c59d4c439a1230e48df4c4187c24822481c90309ca241a09dd12f027530fe435926e9873089409883d2951b40f47774a83951a2a0a619cf1b07863b6a618c4ed0ba2396a174c2e9015d131e2638b9305da14e425f4b6d96da3b4a617c40f28aa2b2a4bac4e509d225d2616cb710a25309e2108b8288bb1f2c72290530eb611725d2c53105cf0b9c5d24b95929a08fa176c2ed065638845ca4bfd98724cbc645489b9f02226a5f9d255184d118e7b183c92319088e111846297272e4c193832916712f9e8c583c91ec12f7e31291d897af46c42e04bd38ade170a5d2c3ff0b8d2e8e8fa840e96db0f247f74b4596da0f0c5a24b6da3020f247ad4b6787920f0c8184b63805e0e725b0cf49079245325acc5db1f2a276a5abc5db17452d36294855a968b0ef47af4ae195c23cba587cf0107863fea57ac9db222a1672570c3c921ed1c163828f68959f170c2e2807305a92a6666b8f3d06bd29ae79683c921c9014e029839c94cb4f8c14c4a6399d2457482f82cf21f5296e6168c7718c6126462343b187624092063c0c706b90ec61e483b092df0ef47a146179dce185a4afccaf077a32aa4acc95f12b125364a692f91ea125667ab83c922e1255e2c69148929b0f241de8f4c926b02b499949279e463c6479049198cd643b2476ced721fe))) (q (ReplayFast.packedGroup 6 0x12dc945955f028a53dc6118dbb1bca3a34726830f027e1bdc0d2424f803a008c0f585351c664e1418e81ab23c2193c1ae8005076a1784a0a8057049e096466b802d00622b0c1ce8d8503ed096636f93f8849f0fe420584e11d5e12d40b9812883d7008c03a824f0a6a07ac2e68aba849f18cc32987d90f5e093c98989c3252e0dd2127c5351bfd07ae29a86331fce0a4a0d5c0f129c10506200808308150426281935710e901d600e9211282206ec03a8141000a0a7c08481a71dea1702084c01d0046484403a8141282206ec8f0824f032a453c27e4075803a14d40118203063a38bc03a8dff1bed01d603a801d242250440dd8287067a064c18e80231c5e14d46c2826709bd01d600e9211282206ec00282e5003a48440d58023000a514c148808900ea50440dd853504060c74717860923c205541ae824f02120b540f5822504b21f3c1dd8dff1c1e370c70486ff0345096600e853509be361412c81310cb21f643a483dd1aa229da12cc6590fb218cc6f9853504060964120880b1b3a538c70742598f1a1c7c29a80570842173412c424fa42250440ef8875076906ae00e9211282206ec1278287067a06ac0c99190849f0074908941103760c747178005049e0b960d581df10ea3b1a127c5350406008c00e831d067e05540c38c23049e099e55592970da5093e7068de519b200ec38d41418336312c19e4023803a06fc289850f092e13b401181410cb21f640d9c3dd036507866698a7c8367266474f89968047023488f80231ad5050600e81bf0a26125c31986530fb21ebc28790df063a06cc4e181410822403c6c285d106f206542f68dc5081106ce0df851323c24844287846921be0c740dd814105d236140ca82e505cd062601891c482a34a5c53941498636247200ec1490b1214d402b801d00f2090400e81490b1214d402b807904ce05440d98583049e06243bc8bd10b0618947cb8c7a8313160c32786250a6a1004a7c81e103122f44621874b0ea24854338854319a5078602c8432836705242c4853500ae00742c181e10365099e0a8814903c2162429a8057003a01e447785830fc209041c68497128a3e444b841e1803a160c2c4853500ae078403c826708020bb41928b3f02762dec6e78b7285db1f84120838d092e450c5b542678b0601e48f789d683c301e4120893282a300740a485890b0614d402b81b302a201e42c4853500ae07842c1858104ce2be459685db0bde3674148927884cf162429a80570b0601e43f085a70482125c2e88d9915f907862c1840123de53e42048b1506f214e458f41b380f2090456e415180f209044904149803a07840a481510366090c9c087e30ec61f6439a801d00f2167c09d953b221e384415f842504ce0d0c3f8829526561c9c447930284cf2e645a88953180a04dc3ea41b38c6619543ec8749164604ec56c891f08da2baa0a8c01d029201e420081511b6a13b409d910e82a30074327814900f2078470d853102a248241bc84c70366443c30c897a84174d146188da08293099c1c681e1003a01e431980590caa052400e8079150218cc32a87d7238e016432785350416039c2e8949b05da3842105c6330caa1f8c3b187d7238e1f643a48735003a0d5c1058c09172e368c310435792222d3a0a4c7e30ec61f5c8e387d90e920524356820b159a15d456a42678c66007403c81e11502016432a8a530fb21f5c3f187350e92471c3b183571212099c10586550fae471c00e890b0db20f4c4b5857516710f4e3ec83d309362cec6d3892a87a71e34344843f124a151c1db42678caa1f5c3ec801d0c4a088c0ec877714c2099c07085470a7e0fc21abc7e30ec61f5c8e387d90e92007403c8a8100b20f4c1ab86ad0d7e14e41058ad48d7f0de435f4a818cd2176c4ed85ed14cf010c130867694a7007403c81e100b219543b587e30ec61f5c8e387d90f1a14d402b8a5319e22e4c4b5844114c20d0c14885ed0ba2526a530cbf51696295628b8bc894a719543f187630fae471c3ec87490e6a242600e890904162442496c59d0be1244659e807d125924265f78b4f21b625423b5c7e30ec61f5c8e387d90f1a05241e98cf115a2082c57843d38fc61d8c3eb91c715e6082c56941498fc61d8c3eb91c715ae082c57b40599c66100448e92090816013c042826f04d217b41e980590292077a210ca4f19e2294a0f0c421003a18cc0f086550fb201e43b5801d0caa1f8c3b187d7238e299c5448da12a264d142128c3e8ed71ebc2e692971fe22444a3944218c66078432a87d90e6a1084533890914aa436c5504531803a01e429a85308843173494b842083c3078400e80790642112a0f0c1e127021f8c3b187d9003a14d4327807908661dac7f884af0a26142c0cf84ed100e17442f68291068e266a219c2411a75078600e807903c210cc50ac5db0a5647bc2f6846925e20fec601921d1569078600e80790a6a19543ec87d70fc6471c3b1853103c23fc4530820b150114c620092090d2214c42278dd68867007403c84330caa1dac3ec86d9142a1e347f885e90be21744148880709da142c2878497033e4d3c5414a158a6a193c2ce44338c9e14d469d401d803a1604849801d0b12160429a8a150866015a50ac01d142a007402d8581080217c41538aca942b016c2c085350f4e11842438aa48b47174420844218b46) (q (ReplayFast.packedGroup 6 0x387a053c7bf29fe029a077c03f0b2e03ba222c6290f8501460df831d04ba0144222468b8c521dda281d17d091e4182237c4bf011205ba1abcbe7079a1e82187c56f051a40da11fc93701c62dba10dc7b51c7d0746237839c82eb05d478f83c51e4105d61e483cd218902e625b84fc80af140c52e402f8406467c709402b80a20802001c02b006219a402b80b9194e00bc09982cb029e0cd492f86fd00d61a5419f82ef254207440c491cd0486000c1cf8cb7083a49c2001c24305de16a42f586e70aaa1c7465586c7000500be00f802f006205d44af40b999ae086c14685ec80af155c4ef803100ae160405c8ca70c26182c1ab93830d8a0c34177823f061e15ec2b282a310aa089c54d4357a862015a05cccd7279a086a02bc05706ae02e44488591139628344ef8669141e174c1958de70d160c321abc66b0fce30dc01f896906ae19e23f3c5951121015e335864f00ae00fc33c891700ae193c01f866900b6242459b893b0fce34e40f680e301da2e82484c64f00ae00fc484813711cd24263358a068fcf4e0499287d9288a2cda3c0c78d0e6a3ffc38bc4e91b29160e1938583252e38448878b5b0d411aee02592968c2b29ac1e28f2a80fb1d8c39e875100f918468aa8f4b227600f41e191368a9b25b44c7453d9fd617aa218c3271eba256c580438794020c9c4f742e1a1ee2fe48b94217948a28441d48a2a841331142e98c46840b0a348ce84310ade0b7430840d78f121aea043c905010e079c32580d683f718cca3541e7800a01e206bc0870c5e079c33584490e0242fc6e5807903f6079c85f80870e0201e42248dcb0c36333c38b80d683cf079c30c85151c6629c438b849708fa0de4102806f03da153432c4205892e021c10285cd25e9081624b93eb201e26aa0f3c1e71b96021c29a8089042e0e1c29e81332aa608142ab820905c2053a1c3ce3303ce372c044862f03f707ec1c38c170fce103a29ec67328da101c3c08556842f18bc018877b042e14f474a85e10afd14f6099955323e624220f3c0870c5e14d430a861d28ea38cc044853d042e079c907857e83cf51d4719853d0c2a18bcaa981e71213080c2974087810e0222149c64b16ad021e29594110bb647bc4ed92f107fe021c66389090c5e372c14940878a5619a4299831f010e01fa484c60f19912416025808891373d3c7aa84c51e19223e8798f4b1e16458243ac05b0db1210e1cf85ec906316049ad480b8b162d621eac5fb1b1e0f521c7c38f007d1f7619a81328b4717c42f685810b451f560f987dc8f9f18a48d544a18942041235dc3bd0d751ed62428e548f430f147af477980362d8a3b5caff280d1c9e78683c9211d1c6e76583c91fb51c165b290d287671cf41d946ffa09e0b1237bc04b1c211b7e2de85e48da7164c2bd43938646044a188c60d062103be1c980ef240d1afe35f91988907489c24141ff97b600cc0ff8b048d7f0f2438246ad8cd64e421b0c50f1202315400f839908120d842bb414389d2050a344c43b09d21fec3c6846707522cca0f4c5e703d10f4e48384f112090d8647d83d30bce42241b041e9853e1b0c0f48b911d8d17be200916a874f226c1d3438b88923994418838b1dc62b8a2efc52b198e2f4a10ec21d298e078a2d3c38907323b8a053c31f1e2206e4053458983be17a22bcc99301c6318a298c0e3143d140e55480e3121d13ee50b84e51459137e18f912c898f18ec31e8a26892b13f465b445d8c4a1172192c66f137a285c5118a3713ce0abc192446d938607cc4d544619dba405452c9010886704dc594442196ce3b92198c4f907f214da15cc31d06620ae21e9c4f90a1d0f4624c8374876b10ec24c87b4864b10ec1924375887619043d04357826e2eb2009cdf325e2004c8a78495032a367a192c64105d9035e08580d6828b4bc48a78df30bba177c0a284951d890bb63128e8683d30fec0f442e9897a4b8a172d4b317e10b5627d849b093e2812149c6691b2503de0f680d900dd021e04380f6850f0de47004019803200ac1ce8f4084cf02a405585e484b33cec9cf80ae836701c46954089800a06cc00e80790cd214d412c808d063e498c04493e884b3010c8f1424f8b022d6415541b3800a01e429a81b30b02160c12c87e10f4e270424b846125b6275a0d9c5350c9e001403c8267003a09641848057049e18cc78881b92672144c27684970ca61f640d9876a84cf0964a7f801c84b314d400283350c9e0c241018dff02764342127c40123de16744ac4241873a014ca704089811241aa11ac235232507ae2008842835704940918e9a834b510c5884005800a162429a81a50ad6015a0d2c00500b6162429a8057048215e209fc31d030e46440758b7880eb4e4c5614023a51e0d72002c023000a007418e924b23c204cc07983d1080e11f2011c01d063a00140798f332709001600e81b7003a001404691910546447c68f9192800b007401192110009008e0db801c800b001419180230ba23842011c01d049e4784002819b21220c74055807503d606ac29a94150046099c79e4023863a0962002c01d063a06940118075049e02a411e80ab03d606ac29a8203000a04fc14385e70af6335c01880cd1d2a19dc2048eb11ca63a8c6ed8069082633f2143c1a50a6a50542bf8cd704cf00c474a839d0811069630591a6827f007418e833f02aa) (ReplayFast.packedGroup 6 0x103c04793c3081110be11381da881b505c9d943b992fe0ea44b443a394024b644f74389979a300c767435b82b615ac9a6420b863e02341058f44864b42b47ac42e5826e4c1a15cc3270ded0ace2c590928537016c6e441fd935a291c4f7919f157227120eed15722bd06a62159088818b031472f41a5952e13f20a2c5bd0e19043e15686512211035e2ca9407004a10ac4ab93ec80c32b8479780610d661e2487b841515c210ba062c0d70d65027620b8818812b356c6ac8676801703144f3810f0016051496582270e8e02543a88803013a0a442ca83b8828317449a2410f821e050204ac0c5058e02540d281a780f228ea04ec9e7018a002c0a282270e8e0a44965874d0f721d2c3d5810f0cde2cac28c90210ba217ac2c0809d0a95051608781a51385043e0d281a7021e03144f382b3012a06940058145181e089c0f9940f0f0e1ce42c086e10f720774a169020834f28e408789e7018a002c965874b242a0274669410f812a27e400589e7034a13ec51c810f1392501451b41a589f603144f38401065606a42e88e5b0b8a13b41129235275a41e2062c0c513a5051604a8c12818b13ec062814528390316062804b147505160a28581018906162cb803e818b124400584b7012a055451d89e713f20c9c9c083370dee1f6427684250ba21d244228e5b1472496c11384531cfe5524062813c828b16042c88595013a0c9451a414195f2025627d8491063a002c1218095034a49ec101809d060237da04ec00b048637fa04ac145000a025424884fb0016193c335831d21da2f3c5c181a70ba21fbc02d8c89013a4cd4a0a87d717fa196204ac4fb0922386c90891e1012a10040a092f12a86077a04ac49109f605140c2866b012a279c51b81fd0ba6002c33786350caa1f643dd85a103fb002c3378c89286e270a0d3c4fb00162f3c1958145103a06a43fd8c890e9202720c2d1e1030a016a0d2c49109f619ac04a4145828a06945974145892213ec3358095028a322c0d2c49109f619ac75f414589220c7427d866b1b7e002c5ea81f3242247840a285811f0e004c6474185a422004a0a2c4fb09224784908814509220c7427d866b1b7e49ec005824317aa323c11381a50bd63c3c0c241a58016090c5ea8c8f044e1c340c2c2031be1034e0ee91030e41002e27d80d30922002c0d289a51c360c04046831d0572052477d83f92aa50526960835a81a706940a489a4801726940d2800b01a6052670d81488017069424889a50f6a07f400580051171034e4d281fd034a0b940028b890c7e323c5ea832b034e16040c28131260e1d4440180d30d01069e3378491134a069c0fe81a5000a2e2483c82250f7d069e28c874b0e9a1eac3dc8cad262506160fe8b890922269404681a5063a3e745bf818501b20e240d3829b2326498c11281ed17aa2cbc2419078834f069caa942e5834a12444d287b503fa322c5c1805b05c90e260d2849123c21372172c1fd034a12444d287b5191606dc74d80d91a722caa0fec2e5034a18ac248831d03f90b960d284912722023417281330546044c85791a10606000c74c42e585464b0a105c185044a4db20d2c1a5134a0e240d289a5081a1244046820b0cde148c172863327021f643d787bb129e304c200919523de0de41d18c108a47279c0d28523134916a606c92908a471244105851d863e4e0436d83270fb21f8c0cf87490ec63e7428e8342881b124403a820b181e322c5e7840d1655147614881311aba464a206c49100ea4d34157865922324afc37e87e28417082c1c4cc1509220c7c59786c717a9082e248805b04160b9404688aa8417012c248820b00ea022445c420b80b6012c248807501122e0c1058bcf0ff61d2462143378096443a087c2af064e19bc336863b0ba6147480983370ff61d243e688a50872043a177c63d0c662aba0edc5190cde1f442fb8336839f498c0ed9192834b18ac24881cf03fa394433581a511622eca0d2c4911ca219ac0d284911ca219ac1728279864e1b9a0fed27b17d5073e248831f134906a631f832b0d021fec3a4907918724c1a0a7c1ed19dd04d63378523226104be323866081d713843b48db681a3314c5e181071641033e1fd840a8193415c84580cf22b901c602f862d0fda102a02fc61300ea01c42938559251219ac334943b0266017c92c855680e303240388555272901c633480c91eda01d445e8d490ce619ac30982430ab619e4650807104f6324c0a78041203a32bc16485a880e301c4203808504c604cc1658caf082650642d4839f01a232da064c6130ce6090c06482790ab609cc203813305de0b2c65083230bce073c09a8de70b5e13ba064c0750aaa22f46a4895f256a32ba03ac62d063e023403a8e9b1f3a03248f189191c9e2de40558ba280eb54e4046831f03523f942058e3301d6061403781fd00ea10a4a03876681d738a41c48e3301d622440ff407580ea103409747b58f6a22462ca87668fcf4c2c562425d811a09723dac7b50f7f0a8c8c947b5aa722e7c14490848f433f743999223266a349464e8d508dfb07b43b18f6687bf18a4338875121e207b414283df0522089475946e78dce03649b887330e6a4cd43af8ec107bd1b9e046831f1d3606140cf8d648d8f0c9c04686c70ebe1cd43a49371267a4362363d1ed2766067c1488f9d24c604c464d46c58c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x282a0f4c9b514224e044f881e911ce369c4ef41e9941227c450881b91e22143c16a84ed17ba277a0eec5c9129d074e50889b503a61604025805b139600145ac8a0b0012316c677839503da306c7dc41d383a6282c0048a0883a728444da93810fb24a5c4ce82a30a6a17c42d185ed0b3a176c507419b80760ebc9734141941600245ae4051811a0142081c5990e1207a40c289bd03a60774184819b02062e146368c11028212ac70581ed066a12243f94141970a074c6368645030a30444f389bd0c52285c21d8e070ebe1fec0a0840c8207074c0c289bd03ba0c240cd81e90206002c50b81ff0c82190c5b941ff93ce2824a9d89d3066a07fc10442178a7a35d20ffc6290a2a17e488992071c0e07b41bc874119a607fc39d84972a02288a104ca2308760f445f283790e6635c42ae4103830a074c0ee83090956040a102c5d3097507fe16c84891445066e504818503a6066c0f48462833735340cd8f730bd507a60c2813a83bb2f6c10f83350276077451b41d3830a26f42c085950b16074c51d8079001a07b40708b850c6a19543ec87352a760afa0e9c5970b2a16042a9855503a601d447741d39476282470b8176830b424c2ca8a3b0566424c0c2889111dd06c624f8a16830b424c4de81850b2e160431a831b00be492c50b817701c640ec5ae4185a12606144c585970b1d06162cb8c3b0b0226f45c2874502ef002c5248a1682e7012c1808113064636320b8c13713cd05ae2c887a6825f06146a2803e8243112471c9195075a05cc8a7404783e614642e582af044e334c8cb8da50e72011c37087b90f0616d42dc815d083e4c62075c52703fd035e0718a1681a3012c9c040a58b1a04ba047c07d0ce101ce07186c480e331fc2ac404d8b9621d201acdfd0bd9007e0bb83270fc9002602685130a1e38cc004862d003e1654a82940701ae17c49ec842b0cba179492091650b561c2492c82dd01422ab48fa80a4803f1dd4026850f001218b403893e5003e49ec33b861300be156c1a682a4803f0024026850f00e24f9406882a50e0e01cc8a08427011e007c74a8b0904b23124a468ed70a260e644808581006a19cc24b84ed0c5a0c8419f8361053e23ec1808349023a08142e88ca3142225bc5a283b1161e29941678ee5047e2b7a068c00900e24f9403991410ce6312402685130a1e125c2768e330c5a090c8ff826f011609a44e785ed0b02174421585e504ce0e7c283828d02420de41ca84070aa603ac26a88a90c3e18c46518a451ada0344260843102d61a1c5858689162d05ae218810707522fca090c55b0c36183436083090b8901ce03893e5009a143c7198009081654242138b0900e636cc65885ec80e701c4624804d0a1e0024a8493e50816109c9f68581161213b471981210bda1744403821680e301342878e33001201cc038840b081e54242138555161217c405081219d8e0c82038c073001209c40384073809a143c004862d24f619dca84805f00e34e742d085f0809b0024316804d00e201cc2cb8555081e357c33b803f00be1682067c1f7024a2532039c0730bd24f642f88509009a18b4050921d037e2f649ce80cf081d0286135809180be43b2039c04d0c5a142c2b085f100e633cc048867704d605c2038c59500e2481c00494070be2033c05093f50ac2142a067d2ad026610a48fa40a18b2a14242f880b5280e01343168dbf17b209ac53c40718b2a0134309860d0cc617c49ec8dbf04d640b2026c04d0b2a12c4725404d809a01c4285409f8c7649ca038c1c500e201340d881b9033e125c092811b094a04842ab90ed0bd2165c2c085ed05224f94004862d1c660c8414e8db304de0ce4198840f25460de404f82f5043a18c40508659269e1f6411181d90f1a11944a540a19ada034405080ce813f01e404f8a4480e301340e281b1038606e40cf850b024a046c25280710aae032619090ec80e34f942858497001218b44e783390b0201c403c865906220bd40b587d90ab6074c14682590f1a0de435b80c9090e25048d240718ba207a4522404da7ca07140388009009a15842c08dd3148a17440cf81e98c760e8a038c1c50bda06c40dc862d00e249ec27c8321036238cc6d940718a0e2f342138070819f082428140a18e361c9c0ae9028813f3be425f82e1064a0f24447404d813e02842f24009a6aa002402680af9a3217b2026c0cf001219a431680910a4a11a490e4009809a1494234862d1c5e19a4057826f000e02cc004855b0732023a057c04d0a4a11a431693550cd2194406782a907de16f4057822103d21b92067c62d1c5e14944e782610bce170a057c50f019e4d5429284690ca202bc0cc819b081e0e542b686690c5a035c17a8571101619340658ba88ca3102c200867b0a1d0136292804d1c2e15b42f88595030a156c28785130bda30741bc85d10b0213b424b865119462842328c4ed092e19443368ca307520342336cca31489194665188f6809b17c42ca81850a1e18b471785552412103c138804d0cf6023a308c1370f41171619a8b950c2114f629e91148b7b33fc60e45af94fe0c9c54845a18aaa162c207804d18a9153e4d7899703e62752291c4b10a2513ee8cf8df6854b102c8a08aca81ff0a9407f449189d2153a241cca518563362231c463078e0f3c7af445380b6516207ac8ed072a129407a82a50206) (q (ReplayFast.packedGroup 6 0x34f43e0875106610cde0b4887a86632264784887a865f0cbc033806b11a6232406388c1088226f4255800b099e1e7c3a88f0913cd0cbe469832f0d5a18ac94584011596025c3cd8492865f01ac03489bd13ce2344784874d0f7216ec69e884f119e1a74384432580ce01940b486e9266a3c2444c40ef81de002a189c905062504861bc812086274a5c4de4249865e092210cc21913790c462008d7885e710cc577427ba7ce09ea161d1011b210a6e17989bc841334fc6a08676818f0c1c06341ff952a11e20e1cbed281d06361ce804f04f5031e09a86670b2a051c51a81470cce070c063923b031a16044e982ad28fa269416185cd2909063608992b1031a082419e41fb863a53620e1c1471cda28da09ac1471379031e33280d90c1e11e409a80c7028f071429140c7937a038c91d88ef063a06dc0634135a736285a07acadb01c624c2024c59d0bb62bd2013c049004e1f1400fc01f00b61b6401380f500f2125c09a8c0101a21f5c28591c709da4b8c5e04135804e0124788800901ea01e42e48bff12f2034458e8da7177d03fe0e1916881eb007c14d849d0c6e0124013805b0caa03d42e4838d03fd03d6024802701ea0e345f440f59386009c024838d1e22259c6d38baa8093009c24b805b01ea126c31b80ff00922fdc32a87e30ec6144c0cf942f0661012602480f5003e172414d4049804e03d424d8049092e016c0ad8c610dea0d2462f40ff80920d6c07a8637003e016c66580270c9e04d207ac0270c9e03d407f81358ad6296a07fc04901ea03fc00f887481ff17241ad40f58c9e01e40248027003e016c07a8c7514b631444e180d10fb253fc3c0897c81eb125c36c80d10b921f5c0ad850b238e1bd4276913118e501260048027a9ee009c24b90f8804f009c06c801f092e016c5868b07118a17241818d6703da4152013c497003e016c0138d61161a0c0c6a5837908fd009e24b839508fd007e0fd8497270e007c24380f5003e07ec24b80270c6e127402480ff08a60de441340ff80b6259c25080d913864c9c4a34049893a016c2738049186a128406c89c3264e2f2a024c4e700b618dc32a87d90f761ebc24e845508a64c4c0248147044a007424b863708a60de402d86550fb21ebc98981ed0fae14648e38f41153a14bc07f86d5164d03fe5f089e4804f03d400f805b004e146447584e70c66114c32a83790fb21f5c58c8be1177903d600f81fb01fe04d418880f512f10c4609a84e701ea319a09ac975125103fe00f81fb093a03fc07a838d141503fe00483aa804f25f42738c68803f125c3278311003e296c732802701fe12741ca8c7481ff0e545054027803a125c3278311003e296c73283791c820364337805b0c6603443ec87af0a9217ec86589c2803f0c440fd8497004e0074319845306f2399424b850b09da4e6c00f8336804f125c18883131cca112485f862f0cd60c9403c80d10fb21f5c3dd91c7026a0d341cd877b004e03fa1a6c395141612746394325892e4e6c0fd431383f600240ad4311892e39ac188831309360c940fd8497069a002437a8c5e869b016c1a4c5d306631214403432583f6002463043138622126c00e8a1d01a21f5c8e387d903f618dc24d849700b6114c36a83791c66142c37a85a31b6252bc20884ed176e0a4476386e319d50c460fd866f092e016c7358311070a007431980d10fb21eec189845f08a60de420486f507d65004627431392fa13a46284311801207ee0fd800b092e016c18889770c6e12744de8d37020a036486582af13cd0c46005849700b619ac85f8e411cca03641bc8311161a26f469c91b70f6e0c0c6b3838b03da18c437f43119cd6002a0fdc00b092e07ec0798e408607518450541fb83f6527c0054219a6e2279a0fdc1fb0016125c58680f308fe18cc1bc845300160e54a7e41fb83f6125c4bb849d1a6e016c403898d0016174c10c41fb8016125c02d81fb131a25dc319849d0caa33a43eb91c70daa086610c859306d107ee181800b00b601d4046831329fa103c0fd8c6e8607016c7da83030622279c00587490626319463784bd063226f2189c49d293e33a2188c00b092e25dc24e90f919d10c0ea7a8ab085e7334c4f342ed9386016c9894027805a009c54e877885cf0ab43fa9108842f165410b414f8c7248543ed9409029e1952170c3030aad0a16314828521e219c414881ed0ea2219413942dd8b9221d216cc401034a37ca16ac65d12b10b3e2928aec8567192491f84b3038e507c1d48a36854b3a0c384428d87de2562134c66b0fcd07461b881d084b317343ea423fa2263422103d41105cd02862728c84805722f4339817b00564ed40508206844718b41b9421d8b921aaa109c213062508261478c9883a713a469441bb812606ea0e3ca09038e3ad40e941c79412071c4f888e703a620e480289cb05e626d41048a0321b61ccc39a91c70ebe48d49a28343084a49bca1381fe841326d40e389f103a6401417989cb0962082477f9109033e1ccc28691c7216508260e990051396071c4f882f30962239c06c8e41140e28142738dac838f074c0e384b11411071e4da81d32476272c156863f060e1b5c3338a05141a16042ca8a0b141207140e392b11eea0bb421d87c51405071e0048a0b0b9a17244ce81c7141d07a619383d483a7074c5048a1103d2012c04481ff8012) (ReplayFast.packedGroup 6 0x10ce2f3857288630c6c04844298512468436f441fa68a368421282ad0e7a1a94a048265240908c61568a170462262a10bc1f3042d0f6e2588cbe87ab48942fe843687a326544cc88dd020e267a1dfc9bd191e2b0406989e68763034471e87d882a3054457243af93d20c4c4cc40cb8c5a032a031c0630ea50eb6031926a8747018c349439b80c6160a1ccc06325350e4e03194e485a7018c169438b80c61a3a1c2c063255d0dce03190a484cb018c132437180c63bc2196c06306590da603192b2802b018c00a436180c61b2a1adc06324b50d3603193da8693018c987433780c61a5a198c06324dd0cbe0319270864b276c6ba82aa854b00242ce425b9086143a100c70b1c7101c6a74862b0b2a198c849928b0c1e18348898071155a08049ef82e322d60fe49f642478956031a10bc5cd07b5085686d80e32599082e0f9845c839f038c68d41bd837a092c1288e3a837b37c41238df483230f140e34169877e071a0b3c3bd038d059629889c4828b15948bd40a5a2d618642e3404780c6011a035ce292aa608542f440698ba2039a033c0d9041501961518d6b1c5e073a031c06300ce1f64068882b00ce1fec3ec875f00c601948e184971b4213b48c4819f0a222112033c0670e920a92033c74900ca019c0348e3510dd0196419806b00ca018c002884880d70024422406580ca0344031406590661f6410b806b0e92051417881670e921c7c032806902ca02920a2c74902ce05144438f0910e5051603180050e921eec69e8145009605a494586070c0a375c031416980c600143a4806700d205a4437880f09d23fc418b8301072621720b4c7490dd6019c0328f0902d101ae3ec87bb0e92018c03581671a7a05140c8800482cf21e4784889280d71e643a4806700d6059c12d8f0903790646334924d0896018c02587490e3e0194034831b014a1e0c2e681910db1096e3cc8749110e3c240b3421784b600243ec87491e1226f20decd251115059e033806b02cd05a60b4881082cf21cc6928876828b270c7848894814b2184784885c80c7018c052882480c701940348145033e211403186ef0dc2002442481658f0620a2031c06300ce01948b4883b02d220a20a2c063028a019c03281bd02ce059442284e709d203644208e63107506f60de882b0dda485410b81ed281220a210bc6ed242a06f44158063028a20a486d940f1076382c42441bd828a3a0c0de882903e621220dec829014a06f410181450c92018c0358065181a0c1491690d51f8a101c38288a7284e282a0dece830289018e031880c832321dc273880e814b029410b81bd1192139c197889f00ce279c1938fcb1181029610b8841037a0cbc033806b0322029444e874f0f3a13420c8c4e7028a0cbc0338069064a1e7c3ce8751100238d444484f11f9640146d08190864b0514033806b1a4a134426684ed290222d20dec3250f3a06f2192c21700c6206c033806b09a2205a0dec74f0379085e02c8853065e085c192806700d221bc71a8870864b085c152cf09105d096e00489e6842f085c0a2806b00d21d343a787b90de234f42dd884f064a096c1528892864b21e4134c0091379096e0a2864700ce01940b4825b116e16447df88ce84b70514033806922ca07b48cb4217828a018c033806b00d2204441081bd0e9a1ee469e85bb103e213c8b281ed232e203a0dec063065e019c03488111c6a204a052c32f01490516469800911ae0cc40de88bb0c5e0cbc0318e2f0642051402c88cc837b018c411832510f50516031882300ce019427381450f3e1bcc0b3819f22d20cdc45d406380c621620a2c06700d613444634063865e018c10b8145060a019c03580651cde3f640de908c842f0514033806b00ca1f7419a889f04b621f4194821684b7051444f83350fba019c0358065064e085e84b81bd1fc1064643f832710f905160c8825b028a064412d82171e1e17b210bc191042e0d2212dc26904b644540c8834980ce0194034889f13ce21ac4678e350e9a1b843c189bc84b701a4033819100ca227c4f3886b11a238d42e5874d0dc2501c6ff825a84d317440c8826900ce01a444f89e71e6e18ec0b5884e84d31744033806b00d2227c4f3886b11a238d42e590ab0b6d06f631590ea83230d2404681bd184a019403580691f9e06447f087570ee1064603581bd00ca02340c88fed069a19f47f44191811a019403581bd184a2d247f084df03223e941a682691fd10d2626f808d037a0d34032806b015a30940c88fa51fd24dcc1348fe0837b02340de806500d2340c7284269891e0d220dec34d09be0234032901d037a19243238335109e32ec1b4826903220d6a0dec4df203a18ac1b08dd906d23ca464a81bd0cd216fa1b4c34d011a019c0328fb086c3137c5a1930a86b70d6c1a480650cfa123c7d4435b80ca3f8c7d1848f11810d3626f84fc869322741938888814b220c784887080c7018c5a180a51ca109a67e685691fed06f6985937515850296035806500d219ac6a4808d1a0609a468a4063865e029425680630a2641bc6d881bd0b3635ba052c8290962019403490051e223a14276835b0692221c442834d0c8e029433088930b020e04392435b80ce01a4431886710c2217c32293ee869b221444483a9109d0d260338069232e07cc0048848865f0cbc0a3885884d34dd4134433191b6))) (q (ReplayFast.packedGroup 6 0x2ce3158095003e17c42c0862d0c5e289451589b914261244475929724c6268204ac62b0c5e125c2858c5c80c303d45b4404381c2083c9c09245035900be00f81bd1a0a33e41228d00803f018404a802f003e18b431582ab0086176c02d89ac80c302542f3806119c1025605d8061803e071c316862f07920f341e783c31d623aa4749804304060254059840b06de39c402981251a9e20246f0402f8c5a090c1018243005e02cc03085e701773354672841906e102ce030801f038e02541e48d16812b007c316862b0bce167404a8e710166007c0e3862d0c0a180433a862f0afe0f0c13f8e9327a240b434f834f067609040188a98812b007c031c3c9038d018600f81c71daa007c0e3862d0c56018c192805b233e542c704402f805e090c030801f0c5a18ac2f3859d0c0a18042bf85df192d00be121806100c609f400f81c70cea18bc709802f1d62095473d83d9205a002c2898de90246202404a4063803e18b430286010c56160415587a7192e15ea030c01f038e01841e48e4904963822030ccbd049632d200fce33003e0184316856b0086080c2f383bb047238240318e1480c301841fa862f0016007c05d827f0c5616041dd82910c5a010c2c985e704064f4436180dd171e13fc8cf8b3520160c9c66d40dd996a382467c8e1512c24d0c16940bb808602ec42b8061077618b4101823305524f4445982c70c02182433a862b0c5e1d5c17b86c105fe042c08a81870906052c0cd81590a9902ee03083bb0c5a180430482810086080c11982c705ee1b0417f83f5022a120c5c7819a80c3018406e828104fe08d430086091bc501861ac8cc5036e0d641dd862d0cea18bc0308df723a6080c77b8ed11a0e090c88d82090f9205746d44061838a0d4c1ac801f0776180430486750c5618bc5c78e751a1a308c08d8e691ce208246bb82f906ce105405d83730f2e01842af8ef881bb010c90e401f8776007c06e83e9054e08d416380430c5a18ac101919f047a32d4091811d0461037600f862d0c0a18043158275053a03740218203233e099c0d794530af609ea06ec01f01b90a7613a801f052218b431580430ad6467c1df427b8c56291497b876c84eb007c315885701ba010c5e68a791cae50fc37d8a4481bb010c017401f877619d406e827b058e012c13a8e7b053a007c091811d19c20b0c04a429d90ae162213dcd7b0c5a022451a40dd877602cc45983e907ce125c1bc80dd0c66022432b87d90f1a18bc005862d142e4a9c63540dd8c5e002c02580d119c2348475887d912c2285c3c686a9254e4adc06e41af8cea0c0411e82a11df609240d7835c84eb0c0473d42678156026c2c4401f803e016c75d42618c5a18ac2378e66833738c40cd8e0c847b18b4315820309f508e63168dfe846b010c119c8570c560c2431682031bee13fc2a78f730652399a017c62d0c5600ba118cd69220234c2117c32719cd08b625786f484471fec6d084f5073108163bb86710ff6107a0ecc6250ce21cf43bb87fb0e8218ec28b83a1268a44247118da1017e175c245832c839701f440141c9855e258a0dac2a50bd1063e54091691a32039a078c31f011a54dc0c780430c0a498c13d912b036a03c4436418f853a08d20c6c633073501ce274807283170c6c1518d5682eb2f14546415399862492048c0890121051648186c9252e0eaa0a0c5210a3e1b3c19b41038c7218d4a5f8a9312662d7c24f849081f337fc14d40eda89a0632064c05b106e295c3e38d23085902460058c2680e308e411e802d0bdd009633580c8800f3a0c2cc80710b2a001c01280910e121daa038c307000e002403884fc800f040c06380f902361c442ca8eaf2946024418386630c1a444c55692070c163afc1eb80ed053e001c0f680710e124bdc24b800900c2062c6fd8145144e2484118893281f3040c2ca94a30122528418386630c1a444c55692070c163afc1eb80710e221c2497b80ed018e002429a8127045e03e2081c595283a03b404885950b32300c7b9810308c6071a081c009027503e616a8a63028103b62ca85f081230024741810280f701ec004862d24f613f203dc0291b064f945c693ec80530244014855500bf09c420740418c760812014c597008200c42c5859502a603b40048437169a05d403d84310bce0de429481cb005a00a403a85810a6a017c2058daf01f20fe40ec40f9848652ac0e48291001636cc8d9819f255a063c07c8a450c664d3c60841c99fea3dfc8d683c9210103e607c901720723bac000803b059103e61bb85d3045a270c2bc871d0b9e402a02fc0410b16054c0ba807b00be0984876407b84ea08cc2f693cf081501062ca815301da165c00494ab086e162c07c8535048605d43de81c904c2071c5b686150082347435c807a83b352ac0058e950aee02ac52f847b254611740e38387234a07645d78ecd11d507661c391a518ee4a420e4c15302ea10cc2f641758b2e165420584010b6634d42f3826115e9054e0a985970b2a002421b81f7038d054e2cb845308960214036807500be16542c58581086200241bc85a70aa60e54203809104de17b421b94ab04ce358c19c81c90a6e11740ba8d550c5a0bac0a9822282eb52ac0e38b6102ea0d0409489f303b216a460a445da31e0d5c674445380be18b45648676889716540d3c4310012069a21bc0ed0969) (q (ReplayFast.packedGroup 6 0x7b411f40bb945e04bc01a40b7863a38ba041d3810fb21d2499386dd0631013619487330e6a471c3af817f1b4100d601a804d13ed00d601a8a33145a12c48028d2d13a1010e1c081c6806b00d404180b70176034406e8da700862f1c06887d90f022ec206ec043010602ec05b863313061aec48380dd150226141cd893e81bb00d40218983130e121c16e40bb81a21f643c680b7006a01344a889f302862fea041ca2d0012020a05bca2d016e013457b8a2d003a03443eb87e3238e1d8c57491ed0167540c9714035817602cc00e804d01a21f8c3b18a2d172e12948b4850b1b62067c9a98034817728b405d80b3003a03443ec873526e2036466982af00960f743d787d70c66188c2528fd5043a10e45f28517009a03145438c091502302a062c7e30ec61f643a493b30fe2552205dc0b3003a012c516804d15ee1294289819f0db62ba2059ca2d016e28b40598a2d0012020c06887e3009a301c03e8bc6816f002459240b38012260a04ec2b3144102560ec82048107013401c801d16f901766778d67257a3b5a026c04d145901560048bc6809b26ec02e80551466013400489a30d7628ba038cab70d76320202ec04d00aa05cc519405580aa26f402a824729be071c06384971302285c4f3800719da31e202ad005009b013402e804300aa00745be898318ae0c5415680e325c2073c24b87e118f10176021804d003a1f1463c404d809a28ca02ac04d165200741348b24809b031c25882470016537c0e389bd13022dec50b821518c9010e0048a2c807b167c0264039858e00740178039181d00ee299832080730b1c017801d12aa2ffc57d905113e601e44508039221203647ea84a501fe45a48c286190a1636c40ef86bd0b8100e6163802f003a25545ff905113e618e439e87e3071a195c24e81c6806f1ea41b0402f865200dc148802f2832384201bc3290c721a84017c5810bd217442c083290c724d6c939401f990e0c4c55e4019806e181c0178095003e17b4215801907ea069201bc607006e00bc2708095003e17b42158b70805f00ec00f85ed0032181430080bb0da602540178401035100be01b801f0bda0064302860101761b4c214803b07d617442f88581012a18b433a8607007a453c01c850907ca0de4203839104ee4fa401789a71c0226aa01ec095003e17b421580bb0c02182433a862b0efe358c1af819905fe0c24130403b812a007c2f6842b09fa2dc401cc3f5003100de04a803709ae065400f8034806f102401c809d007a02ec01c80190c0a18043698095003e17b4215822b003e00642cf8095032a00e42f68d9f051210ac02183e10c0a181c01b8d110a2604249cb808300e100de00c83bb012a015401b836b00b900de01b803b19f1017620d805d0d521d9433d84b707ed015600c83bb003e39647028d130076094489b4043807200641dd8cd108360dac021859f0efa3352021c0bb0032181430086d3012a007c2f6842b045500f69f0840a807300641dd803919a2106c1b48cd4807300f433a8605012a171c06285d1032a13b400f85f10b0201541398039016637d201cc095032a00e402180b6807300e401b803b19f248346984043803e19d413980190be20f842c0813107760254276862d0c56017489b86a9005e4b2402792170a2602cc0fe8043137902de05d8019077638646f6803b048a44da02ac675003e18b4303805504063bdc9f4808d22d62b0a01ec0190c0a180405d86d3012a171c06281a9032a04c401e83e5016e02ec00c83bb0c5a1804304862b226e017412186b10e5e0a6419f81fd0d8201e205bc0190776007c05b8e5c807b00e401e80371a8e483468740c5803e17b205dc01907760254276801f0cea17c42f685810b260c3c2e8904b04e602cc70480b7882a0da2059c62d0c56201c8cf409d803e17c200cc019038e0f3400c81c7078a335200cc019038e027466683bd19a9027600c809d0c5a18ac155859d19c1027600c809d0abe18b4317801f009e101c2f885ed19aa0e74668856f0826062465c826519690276317862d00321b3464f801f198222fc65a4019838e00641e180bb038d0066316862f0032071c04a801f07923aa404e85090bda02cc3488e9d00620d9420d80c5016e3822062c62d031102de6f0801f1cba0254a0983ad0d521ac474487650e5e0e7c14783f30ede4e5c2cf823b1c9102ce6f0801f1cba0254316862f06de101c029944d1a2e02dc6a78e09073e05842268e88813b18bc0e383c9052e3aa204ac0b3012a007c2f880dd01c202746c38d8b07c203146bf409d81c2007c2f880dd077603d41f0811d1cd239dc04e8e7081eb038406e83bb012a3aa473a8eb9082e04546a98435260a0b7a070c0b3012a32a40bc8cd881bb02cc04a862b0c5e03746548cd90f4612d206ec1c70c5618bc16684b50a1e046c1e48d8681773a4c1e48ccc8167025405981ed017618ac51589b9076e278a05dc01f0c5a02cc1018243091e3ab466e8e610792105439840b3812a02cc06e862b01f602ec00f85f10c5a16742f68675091e3ae470783e1233e1024214827281bb007c2f685d1091e0cca05dc01f0bda17442f885810c5a18ac31785db0bc2164c2f1856f038e02ec4258a41143226fc2488a351e0e23c205dc62b0c5e02ec50f885b148e0ed400584e91e0e23da05dc6010c12079c17f832321f9) (ReplayFast.packedGroup 6 0x19e007866b01750196669937103da019a00cc01900c903de00c87ec81eb00640f140ef803249ea067c0190575018600c877a80b700641f7403f803247fa01ac0190ced009600c8e2e802312a487c400d838e01840048011001a016c327803f137a05dc477400d838e018400480110362193c00684310052202c1848335006a2c6c8af400d80c200942c580cf001a193c008803f03da071c00481b10b02040c32987d90e6a26f4a048177125d033e0308011038e00240d8864f007e00942c0858b0206194c1bc80cf00c20094292855506f216043278011007e002400581c703624bc468685e70c2a2d841e882532015009600c80610cd2193c008803f038e00240d88025051a17c2012c63305fa0de400480250cae033e00787d90f1a10fc50b401180c203dc07a858b01de149470b85550c661604327803f038e0044326810908fe11f424b84390ca61f643cc80cf27c222b2067c00909fa003c0eb83eb019e1afc2108c331bf6055c0b184ce8213006455691cd26aa19a43b9847103ed03de03080ef0c9e00fc07b88ed291a22b207bc07900c203d42c592371f1903d600c80611baa193c077803f184242dc55682cf01ea1864309860d0ee623b207acaed00c103be030864f034e00a416740c9a7660914aa440c18d1a0cda030c089007301840608c0f00c2030401c8b52818303bc06089bd060637743eb87e3238e1cfc06440c181de018401cc0391e220302077c0ef038e29a456d8b4102122572077c061038e03bc01c893115b62d046d381091bb903be0608061020201e2060c061038e030401c893115b6057c5b440c180f203044f98b5315f6127c1568ddd11861f643eb80df01ca1cd43c6873f02de52ec3fb90fd210e06b427685d101de10fc278837b074503be72d800e818305540608adb16260ca424f8dab0fee03bc87e40c991863ee402282ad1b320ca43fb9087083e48142128567041a0d241c58dd0818303040aa80c9092e127c0d88b6915462ed40dc8c830e6a1d2437c91bf048a44cc28640c982de37743f187630eb20d146cc80ef0fed03060788078817700648f1409180324a2a038c01923bd018603087c50182018431980710176024432b87d71f320eba048c00513a901c60608061089203d424b8e410622009a030c00502b6001407a80710c9e018431c809101921cf43f180f70ca503269df8e9f02a50246276807100c218e40608005017603d4097865301221f6406487351186396c61e8152825f193c07bc24f00b5024600286390ca61f6439a93bf02a643d42e888fb0121018600280f500e224c45b480612271030607a8071038e03dc09781b1018104be0e280f5000a03dc1d5800f017601c4319815b025e01847dc94930cae1f643eb87350e92471c0a9930720f22e7409b824d07a504be00780050a1e13b433d8acb07d613244618b6881ef1f1407b4109893a2dd207fc137061503de00280f50c662e0ca238303106a003c32b87d90f3203dc265817111e103de74f8bbe81eb03d46148005063a1c049259447092903d600c831d017601c400281c7040638bc33b927b00b6328400785571432153c21e84e5093e4e046e8900b19661f646c287990262133c2d28854818300145c18989209a285a05dc0bb000a28d205dc0bb037e437c151911f0376096a05dc019016e016c18d8071000a02ec8e8927b001e03049c08d390fb21cd43a482e501b23f540a940c1803201c405b80bb063649ec00791ff000a2d0409b86788177016c002893113220ab49c087d90fae471c00c87490c660c6c311927b1286003c87a8b9d065641e42d684c2816f00640604071800a26fa02ac019016d00d60e38009006a161c51d40358b0235d40f68a450096275c7dc89c0801f003c0388055006a3ad4602409d929a071a038c00f000e00d40db83072562080c51784f319423afa02ac9bb0176027402a803502aa13cc03894d329aa03be21283988177003c04e8329058e0cfc05d8034812b18a404a40bb9ca20cd4186409d801e2744802809c80e30ab4194835480ab003c0038a2e801f02ec5198035001e01e402a8571145d01565198089001f28cc03880550d762ba4519807100aa003c06887d90f5e012c80783790f7602cea788f8880ab003c0388a33006a00f402a800911221c54005405580e2003c02a82271466012c05d8c0726562c9202ac00f00e2172c51980350762015444680ef178d01c601a8071016603d403a8bc681eb00d40388a3301a21f6439a80f7016601c401a8075164902ce01a8071001e28cc06887d90f761ebc025863303b901c6519800f0b3e2ac400480711565003e51980d10fae471c3ec8749017600d40aa80f501662a1c53a82b925c6109407f834d09de4b1400781d5027a29ea059ca3301a200d4518857102121f5c8e3804b01760c4c35d8ae915ee02cc36d411d9e220c4a084c7d90e6a02ec6038bc7164a03ee66982af018903d600c803501ea21a48f140f581f603d207fc3272a920c5c15a813d1cfe0d6a07dc035146603443ec873501ef334c07b937081eb28cc02580bb006a147457b40e1a7021f5c8e3932b25c60ae421284ee8177006401a831d1c5e038451980bb000a03443ec87bb0f5e012c319803503ba28c2070c019146602ec0028035063a38bc038c0d10fb21ebc025853509e64c4c03882ec81bb)))) (q (q (ReplayFast.packedGroup 6 0x5c669804900be021c29f93d480bf012400982dd1451012600e808901a21f6439a80170e92001403280130cde0124243808901a21f643d7804b0a920de400e87d70c662f82024c00f09ce146447a4017800a022402580d10fb2004c00b804913da006e2e4801a8093003c27388e280370ec40444017811a1ebc2078379201e27b2009c01d0026022402580d10fb207b440a8379000a017c0124013812201b429a864f0036004c00b80490be1005e327800500da006c04880130a6a08dc03b81b308020ffc69a8b9b0116101c00b40138c9e14d4002806d014a022408086691c66004c4ed91ef0a56098c11b83ff26f201fa009c005011201b40e3801d01a21f6402585350c9e167430b895906f2004c40a83cb001e13f409183a702ea1e5415e81a10882288a052ce33031d006e048806d011203443eb91c7000a14d432780af01e2006c7198a8101ce174468c850f09da20f200dc06d038e022406887d90f1a001405980138cd210040a28bd723de004c00d8a67014902be03680050a6a193c05740b3801e33c450b40af950224b203bcea50be101b603b8669000a02cc07b8077016601b409f80af07e901de09e8011003a022406887d90f5e1f6c02580050c4605242e4900f0f860de4243807701dd052650e878111e902ce002808901660c6c84f82a30bda070418088d903be052209fc011142e022406887d9027a00743c088ee816704f4008801d011203443f187630fb21ebc025840f06f2403c40a81510f0204fc47288e30166002a0a8c8e913e6369c4f0413f8fb21e3439a87811e2a239415e80c511c504f600e808901a21f643d7804b000a04f403781ed1c520de422b413d800a004400e808901a21f64046831f0fc61d8c3c680d90afa07b49318291027a04fc05d413d833e06e40db8347001627d4a2489f281f34dc44f640ad81a21f8c3b193b328b60ae200ec01d1379004e334819d1b6e453c6f9801305b21c4c917860d015a03d417f401d803a19a400285350c9e2a04719803501f2021413785f10bda167410881de81f3193c29a8005003a04f404480f902a22a0460f80591c660344207840b07f6054c07385ed0bd20f846d88db282a71f8c3b185d104520a440a984ed0a1e067c1a3952682a73a3c3eb41518cd200d402c8a811dee09c41358c59081e17c42ee859d07c230b46974145846e0b8a09ec00501e20072080c101000903e600e80918cd200fc002401d811203443ef804b000a270c04884d90122022406887d90f5e0bb40f687bb1386172400285190096403c1bc8ba701de0072048c089009603443ec87af1386403c1bc800500ef103c13785a2803b003c06887d7238e1f64311912302b22452002c091003a001406887d9009614d407c85cd06260f744e180551c662e9401280770f8a051420081eb1882362207cc091003a001406887d90e6a03e44e1846d03c103e629a801d000a03443ec8735027a266402a870302a23f74a8787c501f1054600e8005052605445278011038e26a41d489b882a3007429a800500aa04f438180d10fb23ffc2a3853914a104f64ca801d0cd214d400280d10fb21e3439a804b19a603e403888fd02a61f1453940918122003c00e8005009603443ec87af2626172439a85350c46448c38180f9003a001402580d10fb21ebc80783791e820c7401a85a31dfa102490c9249053e109c648824918462c0a048c01d000a03443ec85190b921eec39a8535012203e42d1884d0bce23ea095c4db001d047645292e3026213b425e80fb9d86003a043c6371af9007e22490bf1c72305c12f83791dc604f42a4401d803a14d40ab87350112012c06887d702a2007c043811d0256172441b80fb14f904ae043801f02a2022406887d70096055c3dd87af0c461ddc0958a7d149629cc319900f2626258c1bc837f07062012095c01f02ae021c31181510eee002c044804b01a21f5c095811d8c46180c5378a4d151e27cc3bb86330391021e0ab808900960f740a887bb0f5e270c807837908120fac7c489b0803f0474788808702a226f429a815b13ce188400f415b8a6a172442386d1031a29f20a8c15113ce05444de85350b3e022406881570e6a0abc66980c509fd054678881508257012c095415182ae0544044804b174a53fc0e3878d0a6a07ac0078cf113e604ae193812a82a302245d294ff009614d44cc85cd0db23c440a881eb09ca003a0abc7d901a20222059c327276620c4095401d8a6a007406887e3064202cc0ab8025106d055e2e485cd0a6a009436887c700fa29f2059c321003a03443eb91c70fb2055c05981f301de188c3bb8749001e1ca489182af11fe0ba453d40b38642007406887d90f5e012c059900f004a270a059c321003a03443ec87bb0c460de40ad89c301de003c8918913016623e20adc0d10fb2188c904800f02b6448c48a415b81a21f5c8e387d90c46003c8918159922615d448d4157803a03443eb91c70fb21d2439a87af0096188c989854b0aa217ec1bc82bf138648240079123122607a448a4145809605141d841538e2e13a46b9412b8256540c887402b8056097209fc6690f7a05ec0c1402b863a06dc01581b70cd60c7409f835e805709b40158182827f023409f4051886201420a5c499038d050e31487e8827b14541fe412fa4ba1a0a084c0e30615040e0fb83e5038d) (q (ReplayFast.packedGroup 6 0x1fa475e8fb70ff64cd42fb8685098a29ea01cc091064e012403080390fd23af40ab8d0a819b19ac00c80a504d22cc40248091064e02ac8248ebc8157090c03080a70156002a024c11301f2012402c80cc81f3006c2e480f8809300e40248121003501262e585c9009201d40ad41218cd200e4090815b0b9a02ec02441218ae200e2066c00f019a0064089c0490b9a03e6134815a819b19bc04880a5064e373c06240ab8092029c009408586521d7c111834480c3022c05584a50226003c33590bf01f2021422480610f8a004406681c68227139c05940f9894a2a72042c0ab029e022c337863b01da056c0898011029e048427680f90022071c2c2867f0ff61ebc2088085260104862248011038e16142878db51d8637cc1f5816d003611f42e98286822702ac008814f001e139c0a840f98ba206d2076c0090115017e02f8088819b0cd407c8356815702cc274801e810b048400d4079937a279c6ff90f0807f0abc1568078806326f418589e6804b05245ef40198546427c00c803f004a4b0c042825b06a2155a012c90d0033006405581028033009400c831b054610c4076803112ca17b45c085f08157009400c84b4804b0bc401280ab09fa04f418d924b060239e2055c18b004b0bc418d80ab2496009400d8019121a000c00782a3067e090c49a8e950d2a0b2c1f6832e81570bc4007801906360a8c21880ab0bda17c41478db90b3a178401a9365000602de74c85008157044c88f831b023e04940ff4019803202dc00d401985460c6c2f68019019a02ac8d0842b0a6e0584287815e82c30c6c00c80cd01560a8c8d085ed085614dc0e2815f819a0a8c2f691a102c20c8c218815b0be2160454585d102be053c3ff863b027a1a1a0b0c31b026600d2066c2a30bda057c2cf822b0862057c18d82a30bda167c84488cb0312033401a415f8b26424a009c01313ce09e44de4013802602f20aec7fb0d050016002935082b700145204159800a05920abc00505e5054e00285ae80af001402b4151800a0ee20a7c00514890526002919e828b00141c3413f800a2f5209ec0050e6d04760028ac6820300146b640f9800a12fa077c0051eb90386002945681bb0014a3b40db800a235206bc00518a503560028bc281a3001463840c5800a2c8205ec005182902ce00288f6815f00144c740ad800a243a052c005160102460028aee8117001451d4089800a2aa2043c0051581020e0028a9080ff001453f4079800a2d1a03bc005177501be0028a6c80db00144a44065800a27ba02ec005155d012e0028a2a8093001452e403d800a26b201cc005124500be00289c4805700145004027800a25fa00fc005143d007600289728037001452340178b0a071a00ac19706790036224800e800b003406887d90e6a0054002801b0012005a00dc005001a03443ec87350036036400482188037001400680d10fb21cd476b81ed00120a6a00bc9bd11de035c10c4005802a003400289bf146a23c400b89e901a21f6439a80051fba1f1450c4017802a001447889bf001a03443f189fb00fa27a200ac00d000a005c00a89fb000a02b44f44015800a005c4df8015001a012c18e81bf00a2269c02a8a3f010627a200bc009002b003406887d90e6a00144de8a35002a27e400b89a513ce0a6c15781ed00ba002c01e80c4802f001403a8a34802b001451a8431002a28e40028a35001a26f406887d90e6a26944f38cd3007a07b402e800a802b001451a800d137a03443ec87350a4a279c06e8cd2801b00140068017002a26f451a89a513a6279c4e3832b029e1d2c3fe8c8d20f2207406a8a38802b00240028014802f00340028017001a00140c28a34802f002400ac56b0071003600a80790a4a15b40064015800a27ec01789d4802700ac269400580da071c00e808901a21f643dd87350f5e012c0028243002e006c337837d228a07b40fa80130a32403c1bc8ba7002a007c71c820101b20fac16082b11145007e00a8013011203443ec87bb003619bc28c8005003a012c8a281ed0f5e403c1bc8ba700da071ca1081f506fa1cd4121893d01b61faa00ac013011203443ec801b0cde001400e804b228a1ebc807837900da071ca1081ef03ea0df400b866b096e1d2439a937101b238e401f89f3002a4dc405e88a4802b00546d384ea8027007404480d10fb2004c3a48735000a009c0a4808901a21f6439a801d00924dc406c800500961ebc3a48013003619bc00b866b0fae471c310801f0c96047401f8c188093005c0028089009603443ec87af0e6a1d2400e8013003619bc0138b5500da071c44b83e3178216c4224866b0c9601845cd801e804f01944f6401b8026007404480d10fb21d2439a80050092006c01380651781009e013801b002623d2013c01d0036012400b8013011203443ec8735009600141218027178212446698c5103de0bc407089f4809301b40e3801d009217249ea40498026007404480d10fb21cd407c808901a21f64009801d0e6a012466989ec809303640248013000a07b403788f48093022406887d90f1a01b40e390bd002e19ac009801d0e6a1f8c02580050a6a1b6416e8077009203649b88cda80ef2ee403e805f807e27ca024c089003a034400b801305ba1f8c002804900fa0bc400989fe809346144f3401780da071c00e808901a21f6439a87d7001e) (ReplayFast.packedGroup 6 0x3400980048037001400486a3001b00240028f1113ce00bc0ad800d03e6334c39991c7000a007c1938fa70262012c00cc63d0d0613b427880fa801b00240028f11010d0026004800d0032047400d815b0a32018431287cb0f7221342c08024803300140088061003a00640a78121009500660ad85cd0c4a47bc00c83eb018a03747f8815d23b90076002801100ba04840a780870033007450a400d801a0074004806102b6006410b815280330074052832701210036004800500220aac2c0806102b617a46c487a70ba20fac7db801a8013007400481450b02012c31e801d0be217a414885d124e600aa004c0050022018400c800d01aa04840b2814f001200e2006c019007201840ad8625004e0404014801f00fa00343384029803a0014008814f024227d403e880300d2404a013c019004e0164025853b0165009e9258004803f00740154019803a0512004c0d50486056c3128009274a00362e48a810035002600280d50c7a056c006801f0032002400d83eb278e38740f79120803f035431e815b0c4a13b454286a70b9202aa006c005001a189407d80f909da031435385c90035007600287c5011500660628009801a04aa002c029000a0c74019801f001200a400e8005060200fc00587230032009c3e19215057e07b40a4823f0a2a0382019c059006900a6038801f0012009c09f401f937a0026004800500320074101814900a2007c18e81bf006a144c0918d32803f00142b58009000a006400e82030292014400f8d3300b617c42f6859d0ade157c230401f8012008402981231271007601780050032009c045800900a205240ac8019007a0db402a829100ca034c00d400f8c4e10ec31e869a800b00144de802b000a0074007800b004e43c439187e9266a1a2c3af82af0192021a00ec00513cd003e00289e7004e00ac002800b001e0c9c1ef400f801e00a4015400f942e001600f802f005600143998735238e1d7c032832723da4ecc0cf82910a1e22bc2f64005805601940028723004e0c9c00e80610eee050c3e986710ebe4cd43c888a50262003c07180410065003e23580a1087217d4a6e800e803b0c9c004815b055e05549b88cd303e600cc33884e500b2029c40181b9003a17cc09740338ec647b49d982950e5a068a00ec67108b60bbc2ff40058056007c0029347000a03b40ad804329fe009c0058078800b0de400e801f00660012020c06d011a0abc0644033803e0074004815b008600bc004814902b60184019805701c6085c1168d968067009c3e74005937a02bc0438061004e0014a13942507aa056c0f68abf295500760308723004e00e40198077011e0072014c02700c200e4841803900c2009c0144033807201840138065026600a6071832702020a12013c08b006600a4013815b0b9a0104044804902960172024c15b0b92006c2e6866f02b6010c02e92a70f164cd40248b5713b6192c112907900dd0126090814e8083009c0ad85c9003619a401a8e33006600a42e68019150204040a780e7009218ec2e882af00d6010402f80ef03961a02020c043008101ae24b8d190a25010635a8048806700a4013815b0b92006c0198a81029e048406a4033804e056c2e6807e8053009c0ad85c900361734014805d006653fc2b580ad00fe054c29d80c511662b2a019c029004e056c2e680868053019401980d10066285c019802702b6172400d802901e202ba014c0330032009c0ad80490b92006c0148781029e1d7c2c985db081a02f2019c019004e056c2e4801b0cd22a0401a814f0202012401980d713ea038c750819f07e900ce013815b003e00a6157843b07663f72013c0270036172c0198049005201d41c788910102020c03f855d029e07b402040298012285c0048033004e006c2e58049010e034403d802901b602bc05e89e701d60c9c29d810900d605c2019c0270036172c00c8009010d009e0048a17006600242b88049050652ac292818101aa009c3088107018a0de4701855a83030124337843b000a05e623390c1043100ce9aa804900ea01940598033003d02366698179058900ce29290411fba184439980c5266a171c11282371aa204c404680f900d600ca0bfc92703223c7a0bbc17700c6226a070d34101c2476a0bdc2ad0c7e108a09fc061210604fa0aec5f502b905e603680e300ed02ae8f7801a811b023405580f882ef05dc8b3415980c21f3a099c061210501463e28051028e01c60ac80b280a303640df831d0302014477e8071006a06540048ac526c6324416892a080e306fc18e8181032a437c763842700e204cc1a7855682ef45bc262908e82eb003423c417393ae005c4ea41718262003a0b2c3a5038d05861e381c682bf0f0c0e34157879a071a0a8c3cf038d04f61e081c682430ea40e34113896e2b0a007c4dd001d03e6270800e819b138c00740c58802003a055c403001d0236227800e80d7114400740598cd6003a01cc9bd018a02441348b310032012401c8669014e01840528327274a0164007403980320294048832704d22cc402480390eee1fec4de80c50c7a08bca818682807300640528091064e00e42e88061015619ac00789bd011a17b406295090a1e4ab49324039803202941348b3102b60124066800f137a02441938039014e03c46f3801b01f2076c11291930bce01aa07cc3270eee))) (q (ReplayFast.packedGroup 6 0xe4030800d00de157c2e889d90a9e02bc299821f013900366f5800d0026174c01c8deb00c2276400482030abe3bcc02685d10a66337c78e806f004a1ecc23f80a6801b01846f5805f0072174c048804d0abe024c65d821f044204840f2800d0152081c5bb409d8ad23cc2049c5691e4900e6049803900d9024e01c8deb009a34b44de40398ad200e203fc04102e900e601c85d7012601fa042c043002e145c0a5843b06ea19bc3d6407f80fe048402a407f8ba2023203cc055088210ec03a807902ea01fc246848120e100e601c82ad0c52503c2e681f30e721ccc90a875b0e7e295412c8e8b08720de42b18017240a1f0c22c807500f211da01cc085007218ec2eb80a3013a4854a0481f10ace08340528e23055a18a43d8910907160d2204ec63b0bae00e42b3820d014a388c19482ad0c521d843fe83450686368404e87c304a60afc399869b0916030c196409d855a18a404e91090e661a6c24584b90725029615686290e821a9439a87cd1006502488480bf1b4207c41ad83850f4a110c22384f681470ca4156862905ce48140bd87410e861cd43b094090686094c3bb809d82c60e6201cc039010b002403b403980720ca415686290bae18ec004808b240a388c2b3809709e2122c51a87cd010e02146a180d902ea02d204bc33124f1024e15683290c760b5c045c7430ec2020619883428097012c08240058356001203fc11500090186045800480bf0204002404d80c20012025c11f000901260028125003500f628b803d03de07d402481f306610126156863f0c5210949a287fb0ffa1cd43e687432212388c1c58754807b145c19482ad0c7e18a4a6a8da1213a41640f781f303ea00f201dc51706520ab431f81f503e607bc314803b24f2368484e9059007b1fec39a910907161caa01dc517065200f41a183450076172493f841d073100f6156863f0c521d7c3b087cd0e86388c24588ea80770ca4156863f0c52238ca2d93450ff61cd43a484050986028c05f91088067021c081402b80220104049800d153900a6043804c802b00140818061005600a2002c049010e00cc00a8097021a155c01d8005084e358c20580f7014900160248015022e02240258097007a027408d810b021a001201dc097002a04342828049022e0224025803d013a046c085800580120014203804f03a2017a002c0970092022401d804b000a018c4048eca80bf02dc089812a802b0124044809d012e0124044803b0aae010403f805f024e005401a817d009202242ab805f024e102c1b7800908e9017e04b80bd018a017c9bf82f4818b0adc30e807f01ea559c6c040bd812e01fc17d82f9051602f202fc0970092046c02f40b782ee033205ac0e3005d02c62e6820a8137010c34c409780920224037804b015e025a04cc83f135d025e0318f4a80930124025819100c63d4a02fc0bd05e9007e02f8191003d017e7af81572315007e0318f60801b0034004801e801b02dc0048097001a07e400fc8810205003600f8513012e026c282802d0222007c09480d90206003444080f301f6279c06489bd01fe37e2002c58100c6001200fc103003e0024440400d801a018c0c88f7a803f007c23c860f00be022c00d80b10816026404d80b50bda1794062801f08f2183c02f80970d5e366c2e8819f24be0464064821b00aa289c1a28cfb0eb9007e04b8099023e017c03f833d015e007a029c15721c900a6029813d0051014e7b28151233500860678052802b008400a8052814f029c02180ac81a701ec048400582fe001201dd41d0009000e001803a81a305ac00240cb80060e22064c0030275031e0018256817b000ca9e40b7981a0012059d21b000902be00182da815b000c0b740ab80060532053c003172502960018bcc8143522c0024091a45a0012047d49700090236915800481170c14002408989660012043c4b10009020e33080048103196c002407f8c92001203dc647000901e6253800480ef000c4fd4075800627ca038c00311c901be001833480db000c4d9406b800627fa034c00313f1019600189fc80c3197c002405f8cca001202ec0031335016e251800480af000c4ee40278a86009a02ac00313e9001e0028007137e17244dc843b014e26544d89053064e37ac2174051800a115400584e91d6a2382025c00528720014003800500a2012c25586cd013901460028007000a435c02584b11bfe435c028913f04863d44949941280a301447ed8e7301ed014612187191ea1012e8b681571ea10126a208004808312ac002402f805e285a01fc3db000900be002802f0962000c69689f2805f27340029005142d008e00280071431000e0028307000a00bc0a3800b018e125c0018023142e10ec0bc4003800a00bca6f8003007e031c24b88eb1426278c083804300730024512402380a2000c01f802f08e500562a980ca8007001418e80391d7e0b840fd81b706c6001414083070006005401181268073001475f859b007100fe09a8004807b018c7704039800a182ca154033a9d20012011c005069636fc49a812d004602dc02c402f848e0012015c16100c6059c7b5402982be3de2013c5411edd008e0c9816d00450096012816902be3d82012d18302ae3d6a00fcf4b02ae456a00ec5910009006e65f80048027166c002400da352055c7bb4009800e0016076801b0012) (q (ReplayFast.packedGroup 5 0x172427480e307a9003e03b8007002e0124068806b00ae1464157800f01b2011c74d805c801f004403a800f0581005e03280018052005c00380230012000403089d48003002403b800104864d14a6987fb0e6a436c88488f1008a037c0338141087a007a014c011002e001c314863b0002002403b89a700c22754056949929a6338c129819f1d7a002c04385128047004401180178022005c017400f80aa003c3994017800e000431d80170a6a157c030802902e6010c01582171a96265c4ec8669017623843c087fb018d00ae030805080530184009808915ce274a00bc001002e022428b80070122182c014802b005a10ec02a94d3004a150c22d8094805b074c00f807129fe01a2015c54529a61f84034402980520de405040298a2e070c01581d3003e00a402e402b8026000421e843b00f2268401694d2802f145c00380170086070c015800100aa268400f94d3087a00b6012806701c600ea015c643000e0ab4042401f80021e14a864007800e00744e0806d000e013431d800113624b640cf85131379001e0088009005a26dc4df80431372052c31e800700564a9c3c591c70bd2174400f8680800f00444db89bd137210ec016814b00da00244df8043132a17346e390530242016427489c101a2237c00389c2805b004c80389bc805700444db84e509d2016405d88de805302ec0384025a212043c39991c7268a3684000842504ca00dc38785d8803f54a40364019839a0302008c061015e01bc00c8011004a0124513801f001200a200fc05b003d00a602a89e716e626f4635863f0072027c80992d90976200c03e803c804b00648b48a228033006403780410096007a00cd16913ce01bc22a8025008200a4015802d026e04e4278801921761fec39a829b04320114074402d89e2426a015ceaf043500a68b480fb02ea04c406c8030804b02e4276863d0d061fec39a821901b201fa006c00d003a37aa006c001147a003431f80010ba2009412189c100ca0ab41948029148631f42ea808b1c464814040809713d61d7c3ae8be50e92122c1094029938214cc4f580650652214404686e711e601f43c980291436026c24b8d2d146d00a60208a9c804b00040068021938201944d4940f005228da00acb8b007e2e0a006c00113ae000e01f89d2800337ac00980090ba600e403089d91bd600e4030800d01fa17440008035009a20b454e802d0006023c0268a9d072e00ac2998acf019617b2000c0391bd6018400680fd00be01342e889cd0ff2009400a8021073a013c029824301e21c6404c8000804b157c36685691de601bc01280a702ae441a029c54f00c6014a006c0090ba6) (ReplayFast.packedGroup 4 0x1400180d3000200240018a37098e004c059800d0be20a440559272800b00240074003801200640688003000a00740058061147e001c00a800f0c52000410285cb134d001600c801b000a005a001c0070022010c00c801b092e005c0018067087e1e3c27280d1003a11142e48a38803b00fc00c40038022010c00c801b092e001c001801d0161000e00c801b003a0064068800f0006001c31480010a5a081200ec0870015004600c801b010e004200cc001003a000451e8061001a005c007804300c2001c00089d7055a009431f934529a6431c01080e501be1fec033801909ca10f428d83f08023004450b400b8022002a00ec011143500560008014802f005c47880610022005c017800701c613a4000800f003a007c5c190db0e761e44233843b18d5007e0088001001e005c017801d003e00fc5c5401f800e0ab435a83790065007624b801b190e01846968b8a802f003c00b806100220004017800711e6275c0718024802f006c0438011005e0044005801b092e03440038043002e007447a80e3004e01ca00ec0110086002c00d8497000e17240398cf520a5005e008800b1a96001c47a86b5055a01844ec400380c2000a007c0770002003c032800700220074068807b0106125c03a806b00e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39656 : (runProg 6 (evenMask 217) (s39656,get4 s39656 0) p39656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h20 h23 h28 h30 h35 h48 h63 h64 h68 h76 h84 h90 h93 h102 h104 h107 h110 h120 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u99 := (R u35 Z1765 35)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39656 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R Z7058 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5125 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1905 102),(R Z5621 u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2949 121),Z6372,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z287,Z4322,Z7326,Z287⟩,⟨(R u71 Z1163 71),Z5235,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u35 Z2191 35),Z5824,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6572,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4925,Z7601,(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u76 Z1426 76),(R Z5350 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6054,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3489,(R Z6756 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R Z701 u110 110),(R Z5029 u48 48),(R Z7771 u104 104),(R Z701 u110 110)⟩,⟨Z1726,Z5486,Z1726,Z1726⟩,⟨Z2666,Z6204,Z2666,Z2666⟩,⟨Z3689,(R Z6881 u68 68),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4107,Z7114,(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5157 u20 20) u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z5665 u48 48),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨Z2965,(R Z6412 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z326 71),Z4448,Z7385,(R u71 Z326 71)⟩,⟨Z1222,(R Z5270 u48 48),Z1222,Z1222⟩,⟨Z2279,(R Z5956 u68 68),Z2279,Z2279⟩,⟨Z3333,Z6664,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z585 76),(R Z4947 u90 90),(R (R Z7647 u28 28) u104 104),(R u76 Z585 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5388 u90 90) u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u57 Z2522 57),Z6094,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3530,(R Z6789 u68 68),Z3530,Z3530⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z7833 u104 104),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R u35 Z1767 35),(R Z5522 u93 93),(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨Z2722,Z6244,Z2722,Z2722⟩,⟨Z3749,Z6900,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4159 u20 20) u84 84),(R Z7183 u104 104),(R u1 Z41 1)⟩,⟨(R Z1075 u93 93),(R (R Z5181 u20 20) u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2095 57),Z5696,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R Z6456 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4595 u48 48) u107 107),Z7475,(R u1 Z398 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5296 u48 48),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2306,(R Z5986 u68 68),Z2306,Z2306⟩,⟨Z3382,(R Z6713 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4972 u48 48) u93 93),(R Z7693 u28 28),(R Z625 u15 15)⟩,⟨Z1614,(R Z5425 u93 93),Z1614,Z1614⟩,⟨Z2572,(R Z6132 u28 28),Z2572,Z2572⟩,⟨Z3574,(R Z6825 u68 68),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u35 Z1821 35),(R (R Z5555 u93 93) u107 107),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R Z2766 u118 118),Z6292,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3809,Z6940,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R Z4199 u93 93),(R Z7256 u28 28),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1104,Z5210,Z1104,Z1104⟩,⟨Z2151,Z5775,Z2151,Z2151⟩,⟨(R Z3118 u128 128),Z6522,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z458,(R (R Z4906 u20 20) u84 84),(R Z7552 u104 104),Z458⟩,⟨Z1372,(R (R Z5327 u90 90) u93 93),Z1372,Z1372⟩,⟨(R Z2346 u110 110),(R Z6022 u68 68),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3443,(R (R Z6738 u28 28) u68 68),Z3443,Z3443⟩⟩,⟨⟨Z663,Z4994,(R Z7740 u28 28),Z663⟩,⟨(R Z1657 u128 128),Z5452,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u35 Z2619 35),Z6170,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3616,(R Z6852 u68 68),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1858,(R Z5589 u107 107),Z1858,Z1858⟩,⟨(R u120 Z2857 120),(R Z6330 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3863,Z7003,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3923,Z7069,(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5131 u20 20) u48 48) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z5627,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2953 121),(R Z6382 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4387 u93 93) u107 107),Z7349,(R u102 Z291 102)⟩,⟨(R u71 Z1171 71),(R Z5240 u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u35 Z2198 35),(R Z5839 u48 48),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3317,(R Z6582 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z520 76),(R Z4930 u48 48),(R Z7618 u104 104),(R u76 Z520 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5357 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2487,(R Z6064 u28 28),Z2487,Z2487⟩,⟨Z3500,(R Z6762 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z733 71),(R Z5036 u48 48),Z7786,(R u71 Z733 71)⟩,⟨(R u102 Z1744 102),(R Z5492 u48 48),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2680,(R Z6216 u104 104),Z2680,Z2680⟩,⟨Z3696,Z6887,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7132 u28 28) u104 104),(R u65 Z29 65)⟩,⟨Z1041,(R (R (R Z5161 u20 20) u84 84) u107 107),Z1041,Z1041⟩,⟨(R u71 Z2019 71),(R (R Z5673 u48 48) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6426,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4478 u107 107),Z7417,(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),Z5275,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2283 76),(R Z5962 u68 68),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3351,(R Z6674 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4956,Z7654,(R u76 (R Z594 u68 68) 76)⟩,⟨(R u63 Z1560 63),(R Z5395 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2542 121),Z6104,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,(R Z6800 u68 68),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5068 u20 20) u84 84),(R Z7843 u104 104),(R u76 Z785 76)⟩,⟨(R u35 Z1773 35),(R Z5526 u93 93),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2729,(R Z6254 u28 28),Z2729,Z2729⟩,⟨Z3757,Z6916,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4167 u20 20) u84 84),(R Z7210 u104 104),(R u1 Z45 1)⟩,⟨Z1080,(R Z5193 u90 90),Z1080,Z1080⟩,⟨(R u121 Z2115 121),(R Z5753 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R Z6474 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4623 u48 48),Z7495,(R u65 Z418 65)⟩,⟨Z1352,Z5303,Z1352,Z1352⟩,⟨(R Z2316 u61 61),(R Z5994 u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3388,(R Z6719 u68 68),Z3388,Z3388⟩⟩,⟨⟨Z638,(R Z4977 u93 93),(R Z7718 u104 104),Z638⟩,⟨Z1633,Z5431,Z1633,Z1633⟩,⟨Z2581,Z6140,Z2581,Z2581⟩,⟨Z3591,(R Z6835 u68 68),Z3591,Z3591⟩⟩,⟨⟨Z808,(R (R Z5089 u20 20) u84 84),Z808,Z808⟩,⟨(R u35 Z1825 35),(R Z5561 u93 93),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u62 Z2777 62),Z6302,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,Z6955,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4226 u48 48),(R Z7267 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,Z5216,Z1110,Z1110⟩,⟨Z2160,(R Z5792 u107 107),Z2160,Z2160⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6538 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4911 u20 20) u84 84),Z7562,(R Z462 u12 12)⟩,⟨Z1376,(R (R Z5332 u90 90) u93 93),Z1376,Z1376⟩,⟨(R u62 Z2367 62),Z6030,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3451,(R (R Z6743 u68 68) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R Z677 u30 30),Z5000,(R Z7755 u28 28),(R Z677 u30 30)⟩,⟨(R u1 Z1666 1),Z5467,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u35 Z2632 35),Z6178,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3635,(R Z6860 u68 68),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u104 104),Z5594,(R (R (R Z1869 u68 68) u99 99) u104 104),(R (R (R Z1869 u68 68) u99 99) u104 104)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6342,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨Z3873,Z7024,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4067 u93 93),Z7082,(R u1 Z16 1)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5136 u20 20) u84 84),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1977,(R Z5633 u48 48),Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6392,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R (R Z4396 u48 48) u93 93),(R Z7358 u28 28),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23)⟩,⟨Z1182,Z5245,Z1182,Z1182⟩,⟨Z2208,Z5858,Z2208,Z2208⟩,⟨Z3322,Z6600,Z3322,Z3322⟩⟩,⟨⟨(R Z545 u107 107),(R Z4937 u90 90),Z7622,(R Z545 u107 107)⟩,⟨Z1464,(R (R Z5375 u48 48) u90 90),Z1464,Z1464⟩,⟨(R (R Z2505 u104 104) u128 128),Z6072,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3506,(R Z6773 u68 68),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z742 71),Z5043,Z7792,(R u71 Z742 71)⟩,⟨(R u102 Z1751 102),(R Z5509 u93 93),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u120 Z2697 120),Z6226,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3713,(R Z6891 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4138 u20 20) u84 84),(R Z7147 u104 104),(R u65 Z33 65)⟩,⟨(R Z1049 u23 23),(R (R Z5168 u20 20) u84 84),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u56 56),(R Z5680 u48 48),(R (R (R Z2053 u8 8) u38 38) u56 56),(R (R (R Z2053 u8 8) u38 38) u56 56)⟩,⟨Z3018,Z6434,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),Z4507,(R Z7444 u28 28),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),(R Z5285 u48 48),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2287 76),(R Z5970 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3357,(R Z6682 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z599,Z4960,Z7677,Z599⟩,⟨Z1585,(R Z5406 u90 90),Z1585,Z1585⟩,⟨(R u121 Z2550 121),Z6114,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3551,(R Z6809 u68 68),Z3551,Z3551⟩⟩,⟨⟨(R u76 Z791 76),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z7849,(R u76 Z791 76)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z5543 u93 93),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨Z2738,Z6262,Z2738,Z2738⟩,⟨Z3778,Z6923,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4172 u20 20) u84 84),(R Z7233 u104 104),(R u65 Z69 65)⟩,⟨Z1088,(R (R Z5199 u90 90) u107 107),Z1088,Z1088⟩,⟨(R u121 Z2128 121),(R Z5757 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3079,Z6484,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z428 65),(R Z4659 u48 48),(R Z7522 u28 28),(R u65 Z428 65)⟩,⟨Z1359,(R Z5315 u90 90),Z1359,Z1359⟩,⟨(R Z2321 u61 61),(R Z6006 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3415,(R (R Z6726 u68 68) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R Z650 u93 93),Z4983,Z7728,(R Z650 u93 93)⟩,⟨Z1638,(R Z5436 u48 48),Z1638,Z1638⟩,⟨Z2586,(R Z6152 u104 104),Z2586,Z2586⟩,⟨Z3596,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5094 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,(R (R Z5567 u48 48) u93 93),Z1830,Z1830⟩,⟨Z2825,(R Z6312 u28 28),Z2825,Z2825⟩,⟨Z3840,Z6978,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4263 u90 90),Z7288,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R Z5223 u93 93),Z1119,Z1119⟩,⟨Z2166,(R (R Z5800 u48 48) u107 107),Z2166,Z2166⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z6550 u28 28) u104 104),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4915 u20 20) u84 84),Z7582,(R u76 Z477 76)⟩,⟨Z1385,(R Z5340 u90 90),Z1385,Z1385⟩,⟨(R u63 Z2413 63),Z6038,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3456,(R Z6747 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z681,Z5016,(R (R Z7761 u28 28) u104 104),Z681⟩,⟨(R u65 Z1694 65),(R Z5473 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z6186,Z2652,Z2652⟩,⟨Z3647,(R Z6871 u68 68),Z3647,Z3647⟩⟩,⟨⟨Z881,(R (R Z5115 u20 20) u84 84),Z881,Z881⟩,⟨(R Z1893 u38 38),(R Z5610 u48 48),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6354,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨Z3877,Z7031,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4088 u107 107),Z7101,(R u65 Z20 65)⟩,⟨Z961,(R (R Z5151 u20 20) u84 84),Z961,Z961⟩,⟨(R u7 Z1987 7),Z5643,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z6402,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4415 u93 93),Z7366,(R u71 Z321 71)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),Z5252,(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56)⟩,⟨Z2244,Z5930,Z2244,Z2244⟩,⟨Z3326,Z6620,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z578 76),(R Z4942 u90 90),Z7637,(R u76 Z578 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5382 u90 90) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z6084 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,(R (R Z6783 u28 28) u68 68),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5059 u20 20) u84 84) u93 93),(R Z7809 u104 104),(R u71 Z749 71)⟩,⟨(R u102 Z1757 102),(R (R Z5514 u48 48) u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2706,Z6234,Z2706,Z2706⟩,⟨Z3735,(R Z6896 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4143 u20 20) u84 84),(R Z7163 u104 104),(R u1 Z37 1)⟩,⟨(R Z1070 u93 93),(R (R (R Z5174 u20 20) u48 48) u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2083,(R Z5687 u48 48),Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z6448,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z4570,Z7457,Z387⟩,⟨(R u121 Z1277 121),Z5290,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2296,(R Z5978 u68 68),Z2296,Z2296⟩,⟨Z3375,Z6690,Z3375,Z3375⟩⟩,⟨⟨Z618,(R Z4966 u93 93),Z7684,Z618⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5421 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2563,Z6122,Z2563,Z2563⟩,⟨Z3568,(R Z6814 u68 68),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z797 76),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R Z5547 u93 93),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R Z2744 u61 61),(R Z6276 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3789,Z6931,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4183 u20 20) u84 84),(R Z7251 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1100 u30 30),(R Z5203 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2141,(R Z5768 u48 48),Z2141,Z2141⟩,⟨(R (R Z3097 u28 28) u64 64),Z6510,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z440,Z4702,(R Z7527 u28 28),Z440⟩,⟨(R Z1364 u28 28),(R (R Z5320 u48 48) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,(R Z6014 u68 68),Z2339,Z2339⟩,⟨Z3427,(R Z6732 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z654,Z4987,(R (R Z7736 u28 28) u104 104),Z654⟩,⟨Z1649,Z5444,Z1649,Z1649⟩,⟨(R Z2608 u118 118),Z6162,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3611,(R (R Z6847 u28 28) u68 68),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5098 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,(R Z5577 u93 93),Z1835,Z1835⟩,⟨(R (R Z2848 u23 23) u56 56),Z6320,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3859,(R Z6995 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4291 u90 90),(R Z7297 u28 28),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1127 u118 118),(R Z5229 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2185 u110 110),(R Z5817 u48 48),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u63 Z3229 63),(R Z6560 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4921 u90 90),(R Z7593 u28 28),(R Z491 u90 90)⟩,⟨Z1390,(R (R Z5345 u48 48) u90 90),Z1390,Z1390⟩,⟨Z2429,Z6046,Z2429,Z2429⟩,⟨Z3471,(R Z6751 u68 68),Z3471,Z3471⟩⟩,⟨⟨Z689,(R Z5023 u107 107),(R Z7765 u28 28),Z689⟩,⟨Z1712,(R Z5479 u107 107),Z1712,Z1712⟩,⟨(R Z2662 u99 99),(R Z6196 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3663,(R (R Z6876 u68 68) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5120 u20 20) u48 48) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1899 102),Z5615,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2945 57),(R Z6364 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3881,Z7047,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,Z7062,(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5128 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1914,(R Z5623 u107 107),Z1914,Z1914⟩,⟨(R u121 Z2950 121),Z6377,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4371 u93 93),Z7337,(R u102 Z288 102)⟩,⟨(R u71 Z1165 71),Z5237,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2193,Z5828,Z2193,Z2193⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6577,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4927,Z7606,(R (R Z517 u3 3) u12 12)⟩,⟨Z1427,(R Z5353 u90 90),Z1427,Z1427⟩,⟨(R Z2451 u127 127),Z6056,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3491,(R Z6758 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R Z702 u110 110),Z5030,Z7772,(R Z702 u110 110)⟩,⟨Z1732,(R Z5488 u48 48),Z1732,Z1732⟩,⟨Z2668,Z6210,Z2668,Z2668⟩,⟨Z3690,Z6884,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4115,Z7122,(R u65 Z26 65)⟩,⟨Z969,(R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107),Z969,Z969⟩,⟨(R u35 (R u7 Z1996 7) 35),Z5666,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6416,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4452,(R Z7388 u104 104),(R u71 Z327 71)⟩,⟨(R u120 Z1223 120),Z5271,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2280,(R Z5957 u68 68),Z2280,Z2280⟩,⟨Z3337,Z6666,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z588 76),(R Z4950 u90 90),(R Z7648 u28 28),(R u76 Z588 76)⟩,⟨Z1553,(R (R Z5390 u48 48) u90 90),Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6098,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,(R Z6791 u68 68),Z3531,Z3531⟩⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R Z5065 u20 20) u84 84),(R Z7835 u104 104),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48)⟩,⟨(R u35 Z1768 35),(R (R Z5523 u93 93) u107 107),(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨Z2723,Z6246,Z2723,Z2723⟩,⟨Z3753,Z6908,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4162 u20 20) u48 48) u84 84),Z7196,(R u1 Z42 1)⟩,⟨Z1076,(R (R Z5183 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u57 Z2097 57),Z5698,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),Z6460,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4602 u107 107),Z7476,(R u1 Z402 1)⟩,⟨(R Z1312 u28 28),Z5298,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2308,(R Z5988 u68 68),Z2308,Z2308⟩,⟨Z3384,(R Z6714 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z626,(R Z4973 u93 93),Z7699,Z626⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5426 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2573,Z6134,Z2573,Z2573⟩,⟨Z3575,(R Z6831 u68 68),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u35 Z1822 35),(R (R Z5557 u93 93) u107 107),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R Z2767 u118 118),Z6294,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3817,Z6942,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z194,Z4203,Z7259,Z194⟩,⟨Z1105,Z5212,Z1105,Z1105⟩,⟨Z2154,Z5784,Z2154,Z2154⟩,⟨(R Z3119 u128 128),Z6524,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z459,(R (R (R Z4907 u20 20) u84 84) u93 93),Z7553,Z459⟩,⟨Z1373,(R (R Z5328 u90 90) u93 93),Z1373,Z1373⟩,⟨Z2347,(R Z6024 u68 68),Z2347,Z2347⟩,⟨Z3445,(R Z6739 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z665,(R Z4995 u48 48),(R (R Z7743 u28 28) u104 104),Z665⟩,⟨(R Z1658 u128 128),(R Z5464 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2620,Z6172,Z2620,Z2620⟩,⟨Z3619,(R Z6854 u68 68),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5590,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u120 Z2858 120),(R Z6332 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3864,Z7006,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3939 u107 107),(R Z7072 u28 28),(R u1 Z13 1)⟩,⟨Z917,(R (R Z5132 u20 20) u84 84),Z917,Z917⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z5628,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2954 121),(R Z6384 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4391 u93 93),(R Z7353 u28 28),(R u102 Z292 102)⟩,⟨(R u71 Z1172 71),Z5241,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2202,(R Z5841 u48 48),Z2202,Z2202⟩,⟨Z3318,(R Z6584 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z522 76),Z4931,Z7619,(R u76 Z522 76)⟩,⟨Z1458,(R Z5361 u90 90),Z1458,Z1458⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6066,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3501,(R Z6764 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z736 71),(R Z5037 u48 48),(R Z7787 u104 104),(R u71 Z736 71)⟩,⟨Z1746,Z5494,Z1746,Z1746⟩,⟨(R u120 Z2693 120),Z6218,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3707,Z6888,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4131 u20 20) u84 84),(R Z7133 u28 28),(R u65 Z30 65)⟩,⟨(R Z1044 u23 23),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u71 Z2023 71),(R Z5674 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6428,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4482,Z7428,(R u71 Z331 71)⟩,⟨Z1235,(R (R Z5278 u48 48) u107 107),Z1235,Z1235⟩,⟨(R u76 Z2284 76),(R Z5964 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3352,(R Z6676 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4957 u107 107),Z7656,(R u76 (R Z596 u68 68) 76)⟩,⟨(R u63 Z1566 63),(R (R Z5397 u48 48) u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2544 121),Z6106,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,(R (R Z6801 u68 68) u104 104),Z3547,Z3547⟩⟩,⟨⟨Z787,(R (R Z5069 u20 20) u84 84),(R Z7844 u104 104),Z787⟩,⟨(R u35 Z1776 35),(R Z5528 u93 93),(R u35 Z1776 35),(R u35 Z1776 35)⟩,⟨Z2731,(R Z6256 u28 28),Z2731,Z2731⟩,⟨Z3763,Z6918,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4168 u20 20) u84 84),Z7221,(R u65 Z66 65)⟩,⟨Z1082,(R (R Z5194 u90 90) u93 93),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R (R Z5754 u48 48) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),(R Z6476 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4630,Z7506,(R u65 Z421 65)⟩,⟨Z1353,Z5308,Z1353,Z1353⟩,⟨(R Z2318 u61 61),(R Z5996 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3390,(R (R Z6721 u28 28) u68 68),Z3390,Z3390⟩⟩,⟨⟨(R Z646 u93 93),Z4979,Z7719,(R Z646 u93 93)⟩,⟨Z1634,Z5433,Z1634,Z1634⟩,⟨Z2582,Z6146,Z2582,Z2582⟩,⟨Z3593,(R (R Z6839 u28 28) u68 68),Z3593,Z3593⟩⟩,⟨⟨Z811,(R (R Z5090 u20 20) u84 84),Z811,Z811⟩,⟨(R u35 Z1826 35),(R Z5562 u93 93),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u62 Z2781 62),Z6304,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,Z6965,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4227 u48 48),(R Z7278 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1113,Z5218,Z1113,Z1113⟩,⟨Z2161,(R (R Z5796 u48 48) u107 107),Z2161,Z2161⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6545 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4912 u20 20) u84 84) u107 107),Z7563,(R u76 Z467 76)⟩,⟨Z1377,(R (R (R Z5333 u48 48) u90 90) u93 93),Z1377,Z1377⟩,⟨(R (R Z2370 u38 38) u48 48),Z6032,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3452,(R Z6744 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R Z678 u30 30),(R Z5012 u107 107),(R Z7756 u28 28),(R Z678 u30 30)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z5468,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2635,Z6180,Z2635,Z2635⟩,⟨Z3642,(R Z6861 u68 68),Z3642,Z3642⟩⟩,⟨⟨Z859,(R (R (R Z5110 u20 20) u84 84) u93 93),Z859,Z859⟩,⟨Z1871,Z5596,Z1871,Z1871⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6348,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3874,Z7025,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4071,Z7089,(R u1 Z17 1)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z5148 u20 20) u84 84) u107 107),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u7 Z1981 7),(R Z5634 u48 48),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),Z6394,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4399 u93 93),(R Z7359 u28 28),(R u71 Z318 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5248,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u35 Z2209 35),Z5890,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3323,(R Z6610 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4938 u90 90) u93 93),(R Z7623 u104 104),(R u76 Z573 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5376 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6078,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3517,(R (R Z6774 u68 68) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z745 71),Z5052,(R Z7803 u104 104),(R u71 Z745 71)⟩,⟨Z1752,(R Z5511 u93 93),Z1752,Z1752⟩,⟨(R u120 Z2698 120),Z6228,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3715,Z6892,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4139 u20 20) u84 84),(R Z7158 u104 104),(R u65 Z34 65)⟩,⟨Z1050,(R (R Z5170 u20 20) u84 84),Z1050,Z1050⟩,⟨(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),Z5681,(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6440,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4554 u107 107),(R Z7447 u28 28),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5286,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2288 76),(R Z5972 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3359,(R Z6684 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z605,Z4961,(R Z7678 u104 104),Z605⟩,⟨(R Z1600 u93 93),(R Z5410 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2551 121),Z6116,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3563,(R Z6810 u68 68),Z3563,Z3563⟩⟩,⟨⟨Z794,(R (R (R Z5075 u20 20) u84 84) u90 90),Z7850,Z794⟩,⟨(R u35 (R Z1788 u3 3) 35),(R (R Z5544 u48 48) u93 93),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R Z2740 u61 61),Z6264,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3780,Z6926,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4175 u20 20) u84 84),Z7242,(R u65 Z70 65)⟩,⟨Z1089,(R Z5200 u90 90),Z1089,Z1089⟩,⟨(R Z2131 u107 107),(R Z5759 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3092 u64 64),Z6486,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4667 u48 48),(R Z7523 u28 28),(R u65 Z430 65)⟩,⟨Z1360,(R Z5317 u90 90),Z1360,Z1360⟩,⟨Z2332,(R Z6008 u68 68),Z2332,Z2332⟩,⟨Z3422,(R Z6727 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R Z651 u93 93),(R Z4984 u48 48),Z7729,(R Z651 u93 93)⟩,⟨Z1640,Z5437,Z1640,Z1640⟩,⟨Z2589,Z6154,Z2589,Z2589⟩,⟨Z3606,(R (R Z6844 u28 28) u68 68),Z3606,Z3606⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5095 u20 20) u48 48) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1831,(R (R Z5568 u48 48) u93 93),Z1831,Z1831⟩,⟨(R u63 Z2836 63),Z6314,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3841,Z6986,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4275 u90 90),Z7289,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u118 118),(R Z5225 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2171,(R Z5802 u107 107),Z2171,Z2171⟩,⟨(R u126 Z3199 126),(R (R Z6552 u28 28) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4916 u20 20) u84 84),(R Z7588 u28 28),(R u76 Z479 76)⟩,⟨Z1387,(R Z5342 u90 90),Z1387,Z1387⟩,⟨(R u63 Z2415 63),Z6040,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3458,(R Z6748 u68 68),Z3458,Z3458⟩⟩,⟨⟨Z683,Z5019,(R (R Z7762 u28 28) u104 104),Z683⟩,⟨(R u65 Z1695 65),(R (R Z5474 u48 48) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z6188,Z2657,Z2657⟩,⟨Z3649,(R Z6873 u68 68),Z3649,Z3649⟩⟩,⟨⟨Z882,(R (R Z5117 u20 20) u84 84),Z882,Z882⟩,⟨(R Z1894 u38 38),Z5611,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2939 57),Z6356,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3878,Z7032,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4091,(R Z7102 u104 104),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R (R Z5152 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z5645,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u121 Z2962 121),Z6404,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4422,Z7367,(R u71 Z322 71)⟩,⟨Z1210,Z5253,Z1210,Z1210⟩,⟨Z2245,(R Z5934 u104 104),Z2245,Z2245⟩,⟨Z3327,Z6628,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4943 u90 90) u107 107),Z7639,(R u76 Z579 76)⟩,⟨(R u126 Z1541 126),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2515 57),Z6086,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3524,(R Z6785 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5060 u20 20) u84 84),(R Z7810 u104 104),(R u71 Z751 71)⟩,⟨Z1758,(R Z5515 u93 93),Z1758,Z1758⟩,⟨(R u120 Z2709 120),Z6236,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3737,Z6897,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4151 u20 20) u84 84),(R Z7164 u104 104),(R u1 Z38 1)⟩,⟨Z1072,(R (R (R Z5176 u20 20) u48 48) u84 84),Z1072,Z1072⟩,⟨(R u57 Z2086 57),(R Z5688 u48 48),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6450,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4583,Z7458,(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5292 u48 48),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2297,(R Z5980 u68 68),Z2297,Z2297⟩,⟨Z3376,Z6694,Z3376,Z3376⟩⟩,⟨⟨(R Z620 u15 15),(R Z4967 u93 93),(R Z7688 u28 28),(R Z620 u15 15)⟩,⟨(R Z1604 u127 127),(R (R Z5422 u93 93) u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2564,Z6124,Z2564,Z2564⟩,⟨Z3569,(R Z6821 u68 68),Z3569,Z3569⟩⟩,⟨⟨Z798,(R (R (R Z5080 u20 20) u84 84) u90 90),Z798,Z798⟩,⟨Z1818,(R Z5549 u93 93),Z1818,Z1818⟩,⟨(R Z2745 u61 61),Z6278,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3803,Z6932,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R Z4184 u20 20) u84 84),(R (R Z7252 u28 28) u104 104),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R Z1101 u30 30),(R Z5204 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2143,(R Z5769 u48 48),Z2143,Z2143⟩,⟨Z3106,Z6512,Z3106,Z3106⟩⟩,⟨⟨Z446,Z4715,Z7533,Z446⟩,⟨Z1368,(R Z5321 u90 90),Z1368,Z1368⟩,⟨(R Z2342 u110 110),(R Z6016 u68 68),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3428,(R Z6733 u68 68),Z3428,Z3428⟩⟩,⟨⟨Z656,Z4989,(R Z7737 u28 28),Z656⟩,⟨(R Z1654 u128 128),(R Z5445 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2611 u118 118),Z6164,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3613,(R Z6848 u68 68),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5100 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R Z5579 u93 93),Z1836,Z1836⟩,⟨(R u120 Z2852 120),Z6325,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3860,(R (R Z6996 u28 28) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4307 u90 90),Z7301,(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1128 u118 118),(R Z5230 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2186,(R Z5818 u48 48),Z2186,Z2186⟩,⟨(R u63 Z3230 63),(R Z6562 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z493,Z4922,(R Z7594 u28 28),Z493⟩,⟨Z1391,(R Z5346 u90 90),Z1391,Z1391⟩,⟨Z2431,Z6048,Z2431,Z2431⟩,⟨Z3472,(R Z6752 u68 68),Z3472,Z3472⟩⟩,⟨⟨Z692,(R Z5024 u107 107),(R Z7766 u28 28),Z692⟩,⟨Z1714,(R Z5481 u48 48),Z1714,Z1714⟩,⟨(R Z2663 u99 99),Z6198,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3665,(R Z6878 u68 68),Z3665,Z3665⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5121 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1900 102),(R Z5617 u107 107),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2946 57),Z6366,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3882,(R Z7048 u104 104),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3903 u20 20) u84 84),Z7064,(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1923,(R Z5625 u48 48),Z1923,Z1923⟩,⟨(R u121 Z2951 121),Z6378,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4375 u93 93),Z7339,(R u102 Z289 102)⟩,⟨(R u71 Z1167 71),(R Z5238 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u35 Z2194 35),Z5833,(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6578,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z4928 u107 107),(R Z7607 u104 104),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u76 Z1430 76),(R Z5355 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6058,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3495,(R (R Z6759 u68 68) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z703 u110 110),Z5031,(R Z7782 u104 104),(R Z703 u110 110)⟩,⟨(R Z1734 u38 38),(R Z5489 u48 48),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2669,Z6212,Z2669,Z2669⟩,⟨Z3691,Z6885,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4123 u20 20) u84 84),(R Z7123 u104 104),(R u65 Z27 65)⟩,⟨Z1023,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z5668,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6420,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4474,Z7394,(R u71 Z328 71)⟩,⟨(R u120 Z1224 120),Z5272,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u76 Z2281 76),(R Z5958 u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3339,Z6668,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z591 76),(R Z4952 u93 93),(R Z7649 u28 28),(R u76 Z591 76)⟩,⟨Z1554,(R Z5391 u90 90),Z1554,Z1554⟩,⟨(R u121 Z2538 121),Z6100,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3534,(R Z6793 u68 68),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z782 u8 8) u15 15) u48 48),(R (R (R Z5066 u20 20) u48 48) u84 84),Z7837,(R (R (R Z782 u8 8) u15 15) u48 48)⟩,⟨(R u35 Z1770 35),(R Z5524 u93 93),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2725,Z6248,Z2725,Z2725⟩,⟨Z3754,Z6911,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4163 u20 20) u48 48) u84 84),(R Z7197 u104 104),(R u1 Z43 1)⟩,⟨Z1077,(R (R Z5185 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u57 Z2099 57),Z5700,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),Z6469,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4614 u107 107),(R Z7479 u104 104),(R u1 Z404 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5299,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2310,(R (R Z5990 u28 28) u68 68),Z2310,Z2310⟩,⟨Z3385,(R Z6715 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z629,(R Z4974 u93 93),Z7701,Z629⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5427 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6136,Z2576,Z2576⟩,⟨Z3579,(R Z6833 u68 68),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u35 Z1823 35),(R (R Z5559 u48 48) u93 93),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R Z2769 u118 118),Z6296,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3823,(R Z6949 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4206,Z7261,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,(R Z5213 u107 107),Z1107,Z1107⟩,⟨Z2157,(R (R Z5789 u48 48) u107 107),Z2157,Z2157⟩,⟨(R Z3120 u128 128),Z6532,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z460,(R (R Z4908 u20 20) u84 84),(R Z7557 u104 104),Z460⟩,⟨Z1374,(R (R Z5330 u90 90) u93 93),Z1374,Z1374⟩,⟨(R u62 Z2354 62),(R Z6026 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3446,(R Z6740 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R Z673 u30 30),Z4996,(R Z7747 u28 28),(R Z673 u30 30)⟩,⟨Z1659,Z5465,Z1659,Z1659⟩,⟨(R u35 Z2623 35),Z6174,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3620,(R (R Z6858 u68 68) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),(R Z5591 u48 48),(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨(R Z2877 u127 127),Z6334,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3866,Z7010,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4051 u20 20) u84 84),Z7076,(R u1 Z14 1)⟩,⟨Z932,(R (R Z5133 u20 20) u84 84),Z932,Z932⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5630,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z6386,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4392 u93 93),(R Z7356 u28 28),(R u102 Z293 102)⟩,⟨(R u71 Z1174 71),Z5242,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u35 Z2204 35),(R Z5845 u48 48),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3319,Z6586,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z525 76),Z4933,Z7620,(R u76 Z525 76)⟩,⟨Z1459,(R (R Z5373 u90 90) u107 107),Z1459,Z1459⟩,⟨(R (R Z2503 u110 110) u128 128),Z6068,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3503,(R (R Z6769 u28 28) u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z739 71),(R Z5038 u48 48),(R Z7789 u104 104),(R u71 Z739 71)⟩,⟨(R u102 Z1749 102),Z5495,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2694,Z6222,Z2694,Z2694⟩,⟨Z3708,Z6889,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4132 u20 20) u84 84),Z7139,(R u65 Z31 65)⟩,⟨(R Z1046 u23 23),(R (R (R Z5165 u20 20) u48 48) u84 84),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5676 u107 107),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6430 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4486 u48 48),Z7430,(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z5279 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2285,(R Z5966 u68 68),Z2285,Z2285⟩,⟨Z3353,(R Z6678 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4958,Z7663,(R u76 (R Z597 u68 68) 76)⟩,⟨(R (R Z1574 u15 15) u23 23),(R (R Z5398 u48 48) u90 90),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u121 Z2547 121),Z6108,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3548,(R Z6802 u68 68),Z3548,Z3548⟩⟩,⟨⟨Z788,(R (R Z5071 u20 20) u84 84),(R Z7845 u104 104),Z788⟩,⟨(R u35 Z1777 35),(R Z5530 u93 93),(R u35 Z1777 35),(R u35 Z1777 35)⟩,⟨Z2732,Z6258,Z2732,Z2732⟩,⟨Z3775,Z6919,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4170 u20 20) u84 84),(R Z7222 u104 104),(R u65 Z67 65)⟩,⟨Z1083,(R Z5195 u90 90),Z1083,Z1083⟩,⟨(R u121 Z2119 121),(R Z5755 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6478,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4643,Z7508,(R u65 Z422 65)⟩,⟨Z1355,(R (R Z5313 u90 90) u93 93),Z1355,Z1355⟩,⟨(R Z2319 u61 61),(R Z5998 u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3412,(R Z6723 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z647,Z4981,(R Z7723 u104 104),Z647⟩,⟨Z1635,(R Z5434 u107 107),Z1635,Z1635⟩,⟨Z2584,Z6148,Z2584,Z2584⟩,⟨Z3594,(R (R Z6840 u28 28) u68 68),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5092 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u35 Z1827 35),(R Z5564 u93 93),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u62 Z2790 62),Z6308,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3835,Z6968,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4232,(R Z7283 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z5220,Z1114,Z1114⟩,⟨Z2162,(R (R Z5797 u48 48) u107 107),Z2162,Z2162⟩,⟨(R u62 Z3189 62),(R Z6546 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4913 u20 20) u84 84),Z7572,(R u76 Z470 76)⟩,⟨Z1381,(R (R Z5334 u90 90) u93 93),Z1381,Z1381⟩,⟨Z2401,Z6034,Z2401,Z2401⟩,⟨Z3454,(R Z6745 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z679,(R Z5014 u48 48),(R (R Z7759 u28 28) u104 104),Z679⟩,⟨(R u35 (R u1 Z1674 1) 35),Z5469,(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨Z2643,Z6182,Z2643,Z2643⟩,⟨Z3644,(R (R Z6869 u68 68) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z864,(R (R (R Z5111 u20 20) u84 84) u93 93),Z864,Z864⟩,⟨Z1885,(R Z5608 u107 107),Z1885,Z1885⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6350,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨Z3875,Z7026,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4086 u107 107),(R Z7090 u104 104),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z943 u3 3) u23 23),(R (R Z5149 u20 20) u84 84),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R Z5636 u48 48),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u121 Z2959 121),Z6398,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4407 u93 93),(R Z7361 u28 28),(R u71 Z319 71)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),Z5250,(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨Z2212,Z5902,Z2212,Z2212⟩,⟨Z3324,(R Z6612 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z575 76),(R Z4939 u90 90),Z7627,(R u76 Z575 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5377 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2507,Z6080,Z2507,Z2507⟩,⟨Z3519,(R Z6779 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5057 u20 20) u84 84) u90 90),Z7804,(R u71 Z746 71)⟩,⟨(R u102 Z1755 102),(R (R Z5512 u93 93) u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 Z2703 120),Z6230,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3716,Z6893,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4140 u20 20) u84 84),Z7159,Z35⟩,⟨Z1053,(R (R (R Z5172 u20 20) u48 48) u84 84),Z1053,Z1053⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),Z5683,(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨(R u57 Z3020 57),Z6444,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4555 u107 107),(R Z7449 u28 28),(R u71 Z368 71)⟩,⟨(R u57 Z1254 57),Z5287,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2289 u107 107),(R Z5974 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3372,(R Z6686 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z606,Z4962,Z7682,Z606⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5418 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2560,Z6118,Z2560,Z2560⟩,⟨Z3564,(R Z6812 u68 68),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5076 u20 20) u84 84) u90 90),Z7851,(R u76 Z795 76)⟩,⟨(R u35 (R Z1789 u3 3) 35),(R Z5545 u93 93),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨(R Z2741 u61 61),Z6269,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3782,Z6928,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4176 u20 20) u84 84),(R Z7243 u104 104),(R u65 Z71 65)⟩,⟨Z1095,(R (R Z5201 u48 48) u90 90),Z1095,Z1095⟩,⟨Z2136,(R Z5761 u48 48),Z2136,Z2136⟩,⟨(R (R Z3093 u28 28) u64 64),Z6492,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4668 u48 48),(R Z7525 u28 28),(R u65 Z431 65)⟩,⟨Z1361,(R (R Z5318 u90 90) u107 107),Z1361,Z1361⟩,⟨Z2334,(R (R Z6010 u68 68) u104 104),Z2334,Z2334⟩,⟨Z3424,(R Z6728 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z652,Z4985,(R Z7733 u28 28),Z652⟩,⟨Z1643,Z5438,Z1643,Z1643⟩,⟨Z2602,Z6158,Z2602,Z2602⟩,⟨Z3609,(R (R Z6845 u28 28) u68 68),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5096 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1833,(R (R Z5570 u48 48) u93 93),Z1833,Z1833⟩,⟨(R u63 Z2839 63),Z6316,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3854,Z6988,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4278 u90 90) u107 107),Z7293,Z247⟩,⟨(R Z1125 u118 118),(R Z5227 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2177,(R Z5803 u107 107),Z2177,Z2177⟩,⟨(R u126 Z3206 126),(R Z6554 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4917 u20 20) u84 84),(R Z7591 u28 28),(R u76 Z481 76)⟩,⟨Z1388,(R (R Z5343 u90 90) u107 107),Z1388,Z1388⟩,⟨(R u63 Z2418 63),Z6042,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3469,(R Z6749 u68 68),Z3469,Z3469⟩⟩,⟨⟨Z684,(R Z5021 u107 107),(R Z7763 u28 28),Z684⟩,⟨(R u65 Z1703 65),(R Z5475 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u99 99),Z6192,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3651,(R (R Z6874 u68 68) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z884,(R (R (R Z5118 u20 20) u84 84) u107 107),Z884,Z884⟩,⟨(R Z1895 u38 38),Z5612,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2940 57),Z6358,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3879,Z7033,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4094 u48 48),Z7103,(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R Z5153 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z5648,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z6408,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4435 u107 107),(R Z7383 u104 104),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),Z5256,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2250,Z5950,Z2250,Z2250⟩,⟨Z3328,(R Z6654 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z582 76),(R Z4944 u90 90),(R Z7643 u28 28),(R u76 Z582 76)⟩,⟨(R u126 Z1542 126),(R (R Z5384 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2518 57),Z6090,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,(R Z6787 u68 68),Z3525,Z3525⟩⟩,⟨⟨Z754,(R (R Z5061 u20 20) u84 84),Z7812,Z754⟩,⟨Z1762,(R Z5516 u93 93),Z1762,Z1762⟩,⟨(R Z2716 u84 84),Z6238,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3739,Z6898,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7165 u104 104),(R u1 Z39 1)⟩,⟨(R Z1073 u93 93),(R (R Z5178 u20 20) u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u57 Z2089 57),(R Z5689 u48 48),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6452,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4590 u107 107),(R Z7463 u104 104),(R u1 Z392 1)⟩,⟨Z1296,(R Z5293 u48 48),Z1296,Z1296⟩,⟨Z2299,(R Z5982 u68 68),Z2299,Z2299⟩,⟨Z3378,Z6700,Z3378,Z3378⟩⟩,⟨⟨(R Z621 u15 15),(R Z4969 u93 93),(R Z7691 u28 28),(R Z621 u15 15)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5423 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2566,Z6128,Z2566,Z2566⟩,⟨Z3570,(R Z6823 u68 68),Z3570,Z3570⟩⟩,⟨⟨Z799,(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),Z799,Z799⟩,⟨(R u35 Z1819 35),(R (R Z5551 u93 93) u107 107),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2761,Z6284,Z2761,Z2761⟩,⟨Z3805,Z6933,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z4191 u90 90),(R Z7253 u28 28),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R Z1102 u30 30),(R Z5206 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2145,(R Z5772 u48 48),Z2145,Z2145⟩,⟨Z3107,(R Z6514 u104 104),Z3107,Z3107⟩⟩,⟨⟨Z447,(R (R Z4904 u20 20) u84 84),Z7535,Z447⟩,⟨Z1369,(R Z5322 u90 90),Z1369,Z1369⟩,⟨(R Z2344 u110 110),(R Z6018 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3430,(R Z6734 u68 68),Z3430,Z3430⟩⟩,⟨⟨Z657,Z4992,(R Z7738 u28 28),Z657⟩,⟨(R Z1655 u128 128),(R Z5447 u48 48),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2612 u118 118),Z6166,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3614,(R Z6850 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,(R Z5582 u93 93),Z1837,Z1837⟩,⟨(R u120 Z2854 120),Z6326,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3861,(R Z6997 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4315 u93 93),Z7303,(R (R Z271 u8 8) u38 38)⟩,⟨(R u71 Z1158 71),(R Z5231 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2187 u110 110),(R Z5819 u48 48),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3231 63),(R Z6566 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z509,(R Z4923 u93 93),(R Z7596 u28 28),Z509⟩,⟨Z1392,(R Z5347 u90 90),Z1392,Z1392⟩,⟨(R (R Z2448 u107 107) u127 127),Z6050,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3473,(R Z6753 u68 68),Z3473,Z3473⟩⟩,⟨⟨Z695,(R Z5025 u107 107),(R Z7767 u28 28),Z695⟩,⟨Z1715,Z5482,Z1715,Z1715⟩,⟨(R Z2664 u99 99),Z6200,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3668,(R Z6879 u68 68),Z3668,Z3668⟩⟩,⟨⟨Z897,(R (R Z5122 u20 20) u84 84),Z897,Z897⟩,⟨(R u102 Z1902 102),(R (R Z5618 u48 48) u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2947 57),Z6368,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3883,Z7054,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3915,Z7068,(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5130 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1957 102),Z5626,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2952 121),Z6380,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z290,(R Z4383 u93 93),Z7347,Z290⟩,⟨(R u71 Z1169 71),Z5239,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,(R Z5838 u48 48),Z2196,Z2196⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6580,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4929,Z7608,(R (R Z519 u3 3) u15 15)⟩,⟨(R u76 Z1439 76),(R (R Z5356 u48 48) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6062 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3498,(R Z6760 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R Z704 u110 110),Z5032,Z7783,(R Z704 u110 110)⟩,⟨(R u102 Z1743 102),(R Z5490 u48 48),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2674,(R Z6214 u104 104),Z2674,Z2674⟩,⟨Z3692,Z6886,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4124 u20 20) u84 84),(R Z7131 u28 28),(R u65 Z28 65)⟩,⟨Z1032,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z5670,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6425,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4475,Z7405,(R u71 Z329 71)⟩,⟨(R u120 Z1228 120),Z5273,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2282,(R Z5960 u68 68),Z2282,Z2282⟩,⟨Z3341,Z6672,Z3341,Z3341⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4953,(R Z7651 u28 28),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u63 Z1557 63),(R Z5392 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2541 121),Z6102,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,(R (R Z6796 u28 28) u68 68),Z3545,Z3545⟩⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R Z5067 u20 20) u84 84),Z7838,(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48)⟩,⟨(R u35 Z1771 35),(R (R Z5525 u48 48) u93 93),(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2726,Z6252,Z2726,Z2726⟩,⟨Z3756,(R Z6912 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4166 u20 20) u84 84),Z7209,(R u1 Z44 1)⟩,⟨Z1079,(R (R Z5188 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u57 Z2100 57),Z5703,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3046 121),Z6472,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4615 u107 107),Z7483,(R u65 Z415 65)⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨Z2313,(R (R Z5992 u28 28) u68 68),Z2313,Z2313⟩,⟨Z3386,(R Z6716 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z632,(R Z4975 u93 93),(R Z7707 u104 104),Z632⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5429 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2579,Z6138,Z2579,Z2579⟩,⟨Z3589,(R (R Z6834 u68 68) u104 104),Z3589,Z3589⟩⟩,⟨⟨Z804,(R (R (R Z5088 u20 20) u84 84) u93 93),Z804,Z804⟩,⟨(R u35 Z1824 35),(R Z5560 u93 93),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R Z2770 u118 118),Z6300,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3825,Z6953,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4219 u107 107),Z7262,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5215 u48 48),Z1108,Z1108⟩,⟨Z2159,(R Z5790 u107 107),Z2159,Z2159⟩,⟨(R Z3123 u128 128),(R Z6534 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4909 u20 20) u84 84),Z7561,(R Z461 u12 12)⟩,⟨Z1375,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1375,Z1375⟩,⟨(R u62 Z2358 62),(R Z6028 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3447,(R Z6742 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R Z676 u30 30),Z4998,(R (R Z7754 u28 28) u104 104),(R Z676 u30 30)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5466 u48 48),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2626,Z6176,Z2626,Z2626⟩,⟨Z3632,(R Z6859 u68 68),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5108 u20 20) u48 48) u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1867 u68 68) u99 99) u104 104),Z5592,(R (R (R Z1867 u68 68) u99 99) u104 104),(R (R (R Z1867 u68 68) u99 99) u104 104)⟩,⟨(R u120 Z2911 120),Z6340,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3868,Z7023,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4059 u90 90),(R Z7077 u104 104),(R u1 Z15 1)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5134 u20 20) u84 84),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z5632 u48 48),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2956 121),Z6390,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,(R (R Z4395 u48 48) u93 93),(R (R Z7357 u28 28) u104 104),Z294⟩,⟨(R u71 Z1175 71),Z5243,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u35 Z2207 35),(R Z5848 u48 48),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3321,Z6592,Z3321,Z3321⟩⟩,⟨⟨Z531,Z4935,Z7621,Z531⟩,⟨Z1461,(R Z5374 u90 90),Z1461,Z1461⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6070,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3505,(R Z6771 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z740 71),(R Z5040 u48 48),Z7791,(R u71 Z740 71)⟩,⟨(R u102 Z1750 102),Z5499,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2695,Z6224,Z2695,Z2695⟩,⟨Z3710,Z6890,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4135 u20 20) u84 84) u93 93),Z7141,(R u65 Z32 65)⟩,⟨(R Z1047 u23 23),(R (R Z5166 u20 20) u84 84),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R (R Z2052 u8 8) u38 38) u48 48),(R Z5678 u107 107),(R (R (R Z2052 u8 8) u38 38) u48 48),(R (R (R Z2052 u8 8) u38 38) u48 48)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6432 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4506,Z7438,(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R Z5283 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2286 76),(R Z5968 u68 68),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3355,(R Z6680 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4959 u48 48),(R Z7673 u104 104),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1584,(R (R Z5401 u48 48) u90 90),Z1584,Z1584⟩,⟨(R u121 Z2548 121),Z6112,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,(R (R Z6808 u28 28) u68 68),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z7846 u104 104),(R u76 Z790 76)⟩,⟨(R u35 Z1782 35),(R (R Z5542 u93 93) u107 107),(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨Z2735,Z6260,Z2735,Z2735⟩,⟨Z3776,(R Z6922 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4171 u20 20) u84 84),Z7232,(R u65 Z68 65)⟩,⟨Z1086,(R Z5198 u90 90),Z1086,Z1086⟩,⟨(R u121 Z2126 121),(R Z5756 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6480,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R Z4651 u48 48),Z7518,(R u65 Z424 65)⟩,⟨Z1358,(R Z5314 u90 90),Z1358,Z1358⟩,⟨(R Z2320 u61 61),(R Z6000 u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3413,(R Z6725 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R Z649 u93 93),(R Z4982 u107 107),Z7727,(R Z649 u93 93)⟩,⟨Z1637,Z5435,Z1637,Z1637⟩,⟨Z2585,(R Z6150 u104 104),Z2585,Z2585⟩,⟨Z3595,(R (R Z6842 u28 28) u68 68),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u35 Z1828 35),(R (R Z5566 u48 48) u93 93),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6310 u28 28),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3837,Z6976,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4259 u90 90) u93 93),(R Z7285 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,(R Z5222 u93 93),Z1116,Z1116⟩,⟨Z2164,(R (R Z5798 u48 48) u107 107),Z2164,Z2164⟩,⟨(R u62 Z3191 62),(R Z6548 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z473,(R (R (R Z4914 u20 20) u48 48) u84 84),Z7574,Z473⟩,⟨Z1384,(R (R Z5338 u90 90) u93 93),Z1384,Z1384⟩,⟨Z2412,Z6036,Z2412,Z2412⟩,⟨Z3455,(R Z6746 u68 68),Z3455,Z3455⟩⟩,⟨⟨Z680,Z5015,(R (R Z7760 u28 28) u104 104),Z680⟩,⟨(R u65 Z1692 65),Z5471,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z6184,Z2646,Z2646⟩,⟨Z3645,(R Z6870 u68 68),Z3645,Z3645⟩⟩,⟨⟨Z873,(R (R (R Z5113 u20 20) u84 84) u93 93),Z873,Z873⟩,⟨Z1888,Z5609,Z1888,Z1888⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6352,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨Z3876,(R Z7027 u104 104),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4087 u107 107),Z7091,(R u65 Z19 65)⟩,⟨Z958,(R (R (R Z5150 u20 20) u48 48) u84 84),Z958,Z958⟩,⟨(R u7 Z1986 7),Z5639,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),Z6400,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4408 u93 93),Z7364,(R u71 Z320 71)⟩,⟨(R (R (R Z1206 u8 8) u23 23) u56 56),(R Z5251 u48 48),(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R (R Z1206 u8 8) u23 23) u56 56)⟩,⟨Z2242,Z5906,Z2242,Z2242⟩,⟨Z3325,Z6614,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z576 76),(R Z4940 u90 90),Z7629,(R u76 Z576 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5380 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z6082 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R Z6782 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5058 u20 20) u84 84),(R Z7808 u104 104),(R u71 Z748 71)⟩,⟨(R u102 Z1756 102),(R Z5513 u93 93),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 Z2704 120),Z6232,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3733,Z6895,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4142 u20 20) u84 84),Z7162,(R u1 Z36 1)⟩,⟨Z1056,(R (R (R Z5173 u20 20) u48 48) u84 84),Z1056,Z1056⟩,⟨(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),Z5685,(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u57 Z3021 57),Z6446,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4567,Z7455,(R (R Z386 u68 68) u104 104)⟩,⟨(R u121 Z1276 121),Z5288,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z5976 u68 68),Z2295,Z2295⟩,⟨Z3373,(R Z6688 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z609,Z4964,Z7683,Z609⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5419 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2561,Z6120,Z2561,Z2561⟩,⟨Z3566,(R (R Z6813 u68 68) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u35 (R Z1790 u3 3) 35),(R Z5546 u93 93),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R Z2743 u61 61),Z6272,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3783,Z6929,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4182 u20 20) u84 84),(R Z7248 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5202 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2140,Z5762,Z2140,Z2140⟩,⟨(R (R Z3094 u28 28) u64 64),Z6500,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z436,Z4687,(R (R Z7526 u28 28) u104 104),Z436⟩,⟨(R Z1363 u28 28),(R Z5319 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,(R (R Z6012 u68 68) u104 104),Z2336,Z2336⟩,⟨Z3425,(R Z6731 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z653,Z4986,(R Z7735 u28 28),Z653⟩,⟨Z1646,Z5439,Z1646,Z1646⟩,⟨(R Z2607 u118 118),Z6160,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3610,(R (R Z6846 u28 28) u68 68),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5097 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1834,(R Z5573 u93 93),Z1834,Z1834⟩,⟨(R u63 Z2842 63),Z6318,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3858,(R Z6992 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4283 u90 90),Z7294,(R Z268 u8 8)⟩,⟨(R Z1126 u118 118),(R (R Z5228 u48 48) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2183 u110 110),(R Z5812 u107 107),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R Z6558 u28 28),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨Z484,(R (R Z4919 u20 20) u84 84),(R (R Z7592 u28 28) u104 104),Z484⟩,⟨Z1389,(R Z5344 u90 90),Z1389,Z1389⟩,⟨(R (R Z2423 u15 15) u48 48),Z6044,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3470,(R Z6750 u68 68),Z3470,Z3470⟩⟩,⟨⟨Z686,(R (R Z5022 u48 48) u107 107),(R Z7764 u28 28),Z686⟩,⟨(R u65 Z1704 65),(R Z5477 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,(R Z6194 u28 28),Z2661,Z2661⟩,⟨Z3661,(R (R Z6875 u68 68) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5119 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1897,Z5613,Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z6362 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3880,Z7035,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4099,Z7112,(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R (R Z5155 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),Z5664,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),(R Z6410 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4443 u48 48),Z7384,(R u71 Z325 71)⟩,⟨(R u120 Z1217 120),Z5269,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2256,(R Z5954 u68 68),Z2256,Z2256⟩,⟨Z3331,(R Z6656 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4945 u48 48) u90 90),(R Z7646 u28 28),(R u76 Z584 76)⟩,⟨(R u126 Z1546 126),(R (R Z5385 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2521 57),Z6092,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3528,(R (R Z6788 u68 68) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z758,(R (R Z5063 u20 20) u84 84),Z7814,Z758⟩,⟨(R u35 Z1766 35),(R Z5517 u93 93),(R u35 Z1766 35),(R u35 Z1766 35)⟩,⟨Z2719,Z6242,Z2719,Z2719⟩,⟨Z3741,Z6899,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7182,(R u1 Z40 1)⟩,⟨(R Z1074 u93 93),(R (R Z5179 u20 20) u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2091 57),(R Z5691 u48 48),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6454 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4594 u48 48) u107 107),(R Z7474 u104 104),(R u1 Z396 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5294 u48 48),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2304,(R Z5984 u68 68),Z2304,Z2304⟩,⟨Z3380,Z6708,Z3380,Z3380⟩⟩,⟨⟨(R Z623 u15 15),(R Z4971 u93 93),(R (R Z7692 u28 28) u104 104),(R Z623 u15 15)⟩,⟨Z1606,(R (R Z5424 u48 48) u93 93),Z1606,Z1606⟩,⟨Z2567,(R Z6130 u28 28),Z2567,Z2567⟩,⟨Z3572,(R (R Z6824 u68 68) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z800,(R (R (R Z5082 u20 20) u84 84) u90 90),Z800,Z800⟩,⟨(R u35 Z1820 35),(R (R Z5553 u93 93) u107 107),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2764,Z6288,Z2764,Z2764⟩,⟨Z3806,(R Z6936 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4195,(R Z7254 u28 28),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1103,(R Z5208 u93 93),Z1103,Z1103⟩,⟨Z2147,Z5774,Z2147,Z2147⟩,⟨Z3117,(R Z6516 u104 104),Z3117,Z3117⟩⟩,⟨⟨Z450,(R (R (R Z4905 u20 20) u84 84) u90 90),Z7540,Z450⟩,⟨Z1370,(R Z5325 u90 90),Z1370,Z1370⟩,⟨(R Z2345 u110 110),(R Z6020 u68 68),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3441,(R Z6735 u68 68),Z3441,Z3441⟩⟩,⟨⟨Z659,(R Z4993 u107 107),(R Z7739 u28 28),Z659⟩,⟨(R Z1656 u128 128),Z5449,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2613,Z6168,Z2613,Z2613⟩,⟨Z3615,(R (R Z6851 u68 68) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,Z5588,Z1838,Z1838⟩,⟨(R u120 Z2855 120),Z6328,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3862,(R Z7000 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u102 Z286 102),Z4319,Z7314,(R u102 Z286 102)⟩,⟨(R u71 Z1161 71),(R Z5233 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2188 u110 110),(R Z5821 u48 48),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6568 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z4924,Z7599,(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1393,(R Z5348 u90 90),Z1393,Z1393⟩,⟨(R Z2449 u107 107),Z6052,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3475,(R (R Z6754 u28 28) u68 68),Z3475,Z3475⟩⟩,⟨⟨(R Z700 u110 110),(R Z5027 u107 107),(R Z7768 u28 28),(R Z700 u110 110)⟩,⟨Z1720,Z5483,Z1720,Z1720⟩,⟨(R Z2665 u99 99),Z6202,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3670,(R Z6880 u68 68),Z3670,Z3670⟩⟩,⟨⟨Z909,(R (R Z5123 u20 20) u84 84),Z909,Z909⟩,⟨(R u102 Z1903 102),(R Z5619 u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6370,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3884,Z7055,Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39656 ok39656)
