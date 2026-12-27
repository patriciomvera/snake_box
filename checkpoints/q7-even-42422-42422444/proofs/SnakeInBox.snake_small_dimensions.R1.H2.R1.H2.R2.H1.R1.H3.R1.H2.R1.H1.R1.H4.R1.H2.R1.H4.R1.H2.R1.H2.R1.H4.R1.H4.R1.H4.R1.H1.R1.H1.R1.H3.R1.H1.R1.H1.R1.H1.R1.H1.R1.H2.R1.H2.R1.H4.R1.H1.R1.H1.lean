import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s32076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874315) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 131956697071716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362968260804) (lf 8781442887394336833544) (lf 114362968260804) (lf 114362968260804)) (node (lf 16712130791) (lf 7305766419586253045782) (lf 16712130791) (lf 16712130791))) (node (node (lf 614411) (lf 1117018061242564708) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 8855446067257749012544) (lf 4228243495) (lf 4228243495)) (node (lf 14295916693) (lf 7231817308207136849932) (lf 14295916693) (lf 14295916693)) (node (lf 3375389) (lf 891813892027105312) (lf 3375389) (lf 3375389))) (node (node (lf 1204243) (lf 1117012562409111580) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 747672312786239496) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101206689) (lf 7453160227091591118868) (lf 15101206689) (lf 15101206689)) (node (lf 3457357) (lf 909818391173873702) (lf 3457357) (lf 3457357))) (node (node (lf 2214846491) (lf 12482838586) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 7453160220494521352200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826572574823) (lf 8781505944386189901844) (lf 69826572574823) (lf 69826572574823)) (node (lf 3252619) (lf 936853183077679166) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 116557561364534) (lf 1597575) (lf 1597575)) (node (lf 12416589961) (lf 1035930175722176566) (lf 12416589961) (lf 12416589961)) (node (lf 14027448523) (lf 7305793433487435923464) (lf 14027448523) (lf 14027448523)) (node (lf 140204310388959) (lf 1071939182069088278) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 918813498284261508) (lf 1080958476085461020) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416605713) (lf 1080989262411497544) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794139) (lf 7010501415318493364236) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 8191246169420499304480) (lf 3309863) (lf 3309863))) (node (node (lf 10000416900) (lf 105564659515436) (lf 10000416900) (lf 10000416900)) (node (lf 106115691405487) (lf 87968782811168) (lf 106115691405487) (lf 106115691405487)) (node (lf 13134604253569890156580) (lf 693635713455046676) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424599) (lf 8781505956480817807402) (lf 3424599) (lf 3424599))) (node (node (lf 14966579355) (lf 125357211287616) (lf 14966579355) (lf 14966579355)) (node (lf 56630151028807) (lf 693629116385280008) (lf 56630151028807) (lf 56630151028807)) (node (lf 1144046262788341934) (lf 1071938082557460500) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3539325) (lf 8191291226307494019142) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483200005) (lf 102263910383674) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 1080989262411497526) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553310987325458780586000) (lf 5534689831825006821388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3416479) (lf 101165405372442) (lf 3416479) (lf 3416479))) (node (node (lf 1695889) (lf 102258474139676) (lf 1695889) (lf 1695889)) (node (lf 16174686353) (lf 1117004865827848268) (lf 16174686353) (lf 16174686353)) (node (lf 69825498701915) (lf 7453277316283856453644) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408183) (lf 765702103586127908) (lf 3408183) (lf 3408183))) (node (node (lf 2214780949) (lf 9371783753541599313964) (lf 2214780949) (lf 2214780949)) (node (lf 175926223028256) (lf 7305541231908302716936) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726941383) (lf 828752501322055700) (lf 135805726941383) (lf 135805726941383)) (node (lf 3514795) (lf 891809490222497840) (lf 3514795) (lf 3514795))) (node (node (lf 123156108132496) (lf 116561923440716) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535120437257) (lf 6493992579054663139336) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175186096) (lf 720658410730946582) (lf 16175186096) (lf 16175186096)) (lf 9329000476))) (node (node (node (lf 319495) (lf 981896878281670732) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 9150611983537613340730) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898653840) (lf 5682272791614206427148) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3326221) (lf 7674593220167616217120) (lf 3326221) (lf 3326221))) (node (node (lf 2214731785) (lf 119852807815196) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 9372026976508780085344) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621479630) (lf 8191246158425383026700) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3522881) (lf 855785095410728998) (lf 3522881) (lf 3522881))) (node (node (lf 120409073901723) (lf 1144008871808679980) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033746499) (lf 7305577260705321746440) (lf 5033746499) (lf 5033746499)) (node (lf 62129454227529) (lf 7305703368091958116372) (lf 62129454227529) (lf 62129454227529)) (node (lf 3441003) (lf 111063023288394) (lf 3441003) (lf 3441003))) (node (node (lf 15235080355) (lf 139652204838996) (lf 15235080355) (lf 15235080355)) (node (lf 981897982156300426) (lf 8781397851398063046664) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 135255098540210) (lf 8191120063133374562326) (lf 135255098540210) (lf 135255098540210)) (lf 12886040640)))) (node (node (node (node (lf 286731) (lf 868363) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 131956831289446) (lf 15503515811) (lf 15503515811)) (node (lf 114362968211596) (lf 909828288926007304) (lf 114362968211596) (lf 114362968211596)) (node (lf 1693419988264583272) (lf 7674728322658879438870) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1663115) (lf 1144040758518464614) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 8855473088855513284672) (lf 11879702695) (lf 11879702695)) (node (lf 7986733127) (lf 6051252709085342334988) (lf 7986733127) (lf 7986733127)) (node (lf 3522845) (lf 101165808025632) (lf 3522845) (lf 3522845))) (node (node (lf 10134659219) (lf 1080987063388209180) (lf 10134659219) (lf 10134659219)) (node (lf 1581229) (lf 792710508083281932) (lf 1581229) (lf 1581229)) (node (lf 7181475939) (lf 8781325800401094754324) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 999890383721447462) (lf 3211601) (lf 3211601))) (node (node (lf 2080595991) (lf 123157785346106) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 8781325793804024987656) (lf 125908377247941) (lf 125908377247941)) (node (lf 110621361578709332567834670) (lf 882786897804951572) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3449251) (lf 7674737355146901635140) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 125353654517814) (lf 1335443) (lf 1335443)) (node (lf 101166211170440) (lf 981890277923356726) (lf 101166211170440) (lf 101166211170440)) (node (lf 13893198023) (lf 882780300735184904) (lf 13893198023) (lf 13893198023)) (node (lf 140204243271902) (lf 6493974574551758274586) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 253969) (lf 12885426204) (lf 253969) (lf 253969)) (node (lf 11216124835161333678096) (lf 1117019159478976584) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1558295504352788506) (lf 738667311682322444) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 909815092638990368) (lf 3244331) (lf 3244331))) (node (node (lf 116558232961156) (lf 119858310889516) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117023) (lf 114357061877840) (lf 140200686117023) (lf 140200686117023)) (node (lf 125909249589412) (lf 6272613642368306118676) (lf 125909249589412) (lf 125909249589412)) (node (lf 3440987) (lf 8781541985277836836906) (lf 3440987) (lf 3440987))) (node (node (lf 1318945) (lf 136352327729216) (lf 1318945) (lf 1318945)) (node (lf 113263053914246) (lf 6493974564656153624584) (lf 113263053914246) (lf 113263053914246)) (node (lf 1144045712428351662) (lf 7010456384819777716246) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3441023) (lf 8781650087062056714310) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074084997) (lf 105562444988480) (lf 11074084997) (lf 11074084997)) (node (lf 837765199679471754) (lf 1144046255204073526) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085573325) (lf 6124985642184786214924) (lf 123709085573325) (lf 123709085573325)) (node (lf 3547567) (lf 7674728324857902694426) (lf 3547567) (lf 3547567))) (node (node (lf 1302663) (lf 126450682740764) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 8486484175180238897236) (lf 3959873587) (lf 3959873587)) (node (lf 6376087631) (lf 936849886958714892) (lf 6376087631) (lf 6376087631)) (node (lf 3391803) (lf 7453277329477995986980) (lf 3391803) (lf 3391803))) (node (node (lf 153933775552532) (lf 1116987273641525292) (lf 153933775552532) (lf 153933775552532)) (node (lf 12953575585) (lf 630578721601978376) (lf 12953575585) (lf 12953575585)) (node (lf 1108016365720846534) (lf 8781388850795878055956) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424613) (lf 882809992917844030) (lf 3424613) (lf 3424613))) (node (node (lf 123158188531856) (lf 126457528238156) (lf 123158188531856) (lf 123158188531856)) (node (lf 1663051) (lf 738665112659066888) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 7305649325995941199894) (lf 958547) (lf 958547)) (lf 94567328563244))) (node (node (node (lf 1368199) (lf 116557561544788) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 1116998268757803072) (lf 97318390243469) (lf 97318390243469)) (node (lf 745555) (lf 6272568601973985820684) (lf 745555) (lf 745555)) (node (lf 3260687) (lf 7305676353091263610912) (lf 3260687) (lf 3260687))) (node (node (lf 5436088337) (lf 139646433034268) (lf 5436088337) (lf 5436088337)) (node (lf 1414164371814629418) (lf 1117018059967381604) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1144037465621381278) (lf 936825695286984716) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227973) (lf 936849888703545382) (lf 3227973) (lf 3227973))) (node (node (lf 981886983952621706) (lf 589878) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15235326147) (lf 666607518621007880) (lf 15235326147) (lf 15235326147)) (node (lf 13282160193960349040712) (lf 855785094202769428) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244399) (lf 1071978769453793374) (lf 3244399) (lf 3244399))) (node (node (lf 1351717) (lf 14630600794) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 7231889363602151653384) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023543) (lf 7305703369191469744150) (lf 2023543) (lf 2023543)) (lf 14228185172)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981323) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 16643981418) (lf 12416508069) (lf 12416508069)) (node (lf 6376005711) (lf 1071957875511640072) (lf 6376005711) (lf 6376005711)) (node (lf 16712130745) (lf 7674737329858134196246) (lf 16712130745) (lf 16712130745))) (node (node (lf 42334217805837) (lf 1144050654123114616) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 1117004865827602504) (lf 12819226795) (lf 12819226795)) (node (lf 1540295949250248726) (lf 7010483400919983849484) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 3277089) (lf 855771897110446112) (lf 3277089) (lf 3277089))) (node (node (lf 10403111059) (lf 1080989262411497500) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244511) (lf 720658411603361814) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789603) (lf 6272586620770541846548) (lf 15369789603) (lf 15369789603)) (node (lf 3375445) (lf 7305703380186586021930) (lf 3375445) (lf 3375445))) (node (node (lf 6375596055) (lf 131953878499386) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839618) (lf 6272586614173472079880) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 140203907735783) (lf 891794097059708948) (lf 140203907735783) (lf 140203907735783)) (node (lf 3187075) (lf 909834883848290372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 131948911968267) (lf 1089541) (lf 1089541)) (node (lf 25841543503907) (lf 139646433034294) (lf 25841543503907) (lf 25841543503907)) (node (lf 16040714439) (lf 891787499989942280) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 7305631313796454940698) (lf 3187075) (lf 3187075))) (node (node (lf 385055) (lf 14630469660) (lf 385055) (lf 385055)) (node (lf 16174686383) (lf 139646433312840) (lf 16174686383) (lf 16174686383)) (node (lf 120410684874907) (lf 828755799320117260) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522861) (lf 999887085186564128) (lf 3522861) (lf 3522861))) (node (node (lf 3691241495) (lf 11543593004) (lf 3691241495) (lf 3691241495)) (node (lf 1144019871287689390) (lf 5682227753418909384712) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 61029942616135) (lf 7231844334202947633172) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277151) (lf 8191210149419573297200) (lf 3277151) (lf 3277151))) (node (node (lf 6509830173) (lf 14630469704) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 7305631303900850290696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856716849) (lf 6272613643467817746454) (lf 62129856716849) (lf 62129856716849)) (node (lf 1105948) (lf 999910174930747466) (lf 1105948) (lf 1105948)))) (node (node (node (lf 13221601413) (lf 1080969472745799744) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 7822284280641524072506) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 7010429357724455305228) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227913) (lf 6493992592248802672672) (lf 3227913) (lf 3227913))) (node (node (lf 1695903) (lf 105557948629020) (lf 1695903) (lf 1695903)) (node (lf 102266595197074) (lf 1035947768177016922) (lf 102266595197074) (lf 102266595197074)) (node (lf 105785658228184424664121374) (lf 8191210129628363997196) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522875) (lf 7674728330355460833316) (lf 3522875) (lf 3522875))) (node (node (lf 50031738724379) (lf 9150566939844758159404) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526449) (lf 5903624711100845686792) (lf 12953526449) (lf 12953526449)) (node (lf 1108016365720617126) (lf 7674593213570546450452) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408231) (lf 891820490707484740) (lf 3408231) (lf 3408231))) (node (node (lf 2886000675) (lf 139651667968076) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 828753600028393480) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 6494001593950499291158) (lf 679987) (lf 679987)) (lf 981879286095626284))) (node (node (node (lf 4899086345) (lf 119856096428122) (lf 4899086345) (lf 4899086345)) (node (lf 1433647) (lf 8043735284817523802176) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 7674521151578461880332) (lf 14698569923) (lf 14698569923)) (node (lf 3424537) (lf 7231916398394055458848) (lf 3424537) (lf 3424537))) (node (node (lf 11879456909) (lf 1117004865827602460) (lf 11879456909) (lf 11879456909)) (node (lf 12819325107) (lf 9150666050922397696102) (lf 12819325107) (lf 12819325107)) (node (lf 193520556818512) (lf 6051207677487115059220) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293511) (lf 7305766428382346068006) (lf 3293511) (lf 3293511))) (node (node (lf 18143888236557) (lf 15033172022) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 6051207670890045292552) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 936849887495585812) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408241) (lf 882809987549134910) (lf 3408241) (lf 3408241))) (node (node (lf 11611185315) (lf 125359358771296) (lf 11611185315) (lf 11611185315)) (node (lf 1495239061920104516) (lf 765686710423339016) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147447) (lf 882806692101259286) (lf 8121147447) (lf 8121147447)) (lf 14630871130)))) (node (node (node (node (lf 1335429) (lf 102263909990454) (lf 1335429) (lf 1335429)) (node (lf 12416508041) (lf 139654620758136) (lf 12416508041) (lf 12416508041)) (node (lf 7449731147) (lf 7674701293364533772296) (lf 7449731147) (lf 7449731147)) (node (lf 69826438225983) (lf 8191264178321450680342) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 81000834017453136398098442) (lf 1008900880973791260) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040583343) (lf 1144034160575987784) (lf 16040583343) (lf 16040583343)) (node (lf 1835220) (lf 7674566187574735667212) (lf 1835220) (lf 1835220)) (node (lf 3227941) (lf 8191237162221244547104) (lf 3227941) (lf 3227941))) (node (node (lf 14161240211) (lf 139646433312796) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705591) (lf 765696606900404250) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 7231817312605183361044) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 936849888971980842) (lf 3490133) (lf 3490133))) (node (node (lf 12819112095) (lf 112163071557696) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 7305604282303086018568) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203907735727) (lf 8191291198819703324692) (lf 140203907735727) (lf 140203907735727)) (node (lf 3416479) (lf 7674755370644922777670) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 102263910105146) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 1026943867054456886) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843418185) (lf 909801898499457032) (lf 62127843418185) (lf 62127843418185)) (node (lf 3293443) (lf 828755800259641370) (lf 3293443) (lf 3293443))) (node (node (lf 1187979) (lf 868380) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 8855392030659290234956) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410617757850) (lf 765688909446594572) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260721) (lf 828755800930730020) (lf 3260721) (lf 3260721))) (node (node (lf 86871553228934) (lf 837764092583657516) (lf 86871553228934) (lf 86871553228934)) (node (lf 1144019321196232862) (lf 6272523563778688778248) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563847118798918) (lf 720657311219318804) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408225) (lf 882802290967740464) (lf 3408225) (lf 3408225))) (node (node (lf 87046201075363972919820304) (lf 868424) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874311) (lf 720650714149552136) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657386792661942320) (lf 7305631311597431685142) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 102263909990428) (lf 1071978764487688286) (lf 102263909990428) (lf 102263909990428)))) (node (node (node (lf 7231862348606289805445) (lf 119856096297032) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351104630041640972) (lf 9150503897146556252218) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1008921229322190992) (lf 7674512144379207122956) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195149) (lf 6272640670563140157472) (lf 3195149) (lf 3195149))) (node (node (lf 1140957193) (lf 105560230330396) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 8855473106447699329120) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862863) (lf 7674728317161321299980) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408193) (lf 936838889426518052) (lf 3408193) (lf 3408193))) (node (node (lf 85232590957989897477251082) (lf 9150611975841031946284) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 869299194036617376) (lf 6493920521460625080328) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66528037642343) (lf 7674611227969055965204) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309929) (lf 999907981276201030) (lf 3309929) (lf 3309929))) (node (node (lf 12013838499) (lf 126458065109076) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 7453232278088559411208) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 8781397859094644441110) (lf 2023603) (lf 2023603)) (lf 442379))) (node (node (node (lf 1138699) (lf 1117015860944044039) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 9150566950839874437184) (lf 7449485359) (lf 7449485359)) (node (lf 1531287650685304900) (lf 6125012663782550487052) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3195163) (lf 792721502327144480) (lf 3195163) (lf 3195163))) (node (node (lf 14026940553) (lf 1008926169741606940) (lf 14026940553) (lf 14026940553)) (node (lf 12550758555) (lf 1144050653250650218) (lf 12550758555) (lf 12550758555)) (node (lf 193520556703776) (lf 828744804740546580) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195211) (lf 7453376409769309945894) (lf 3195211) (lf 3195211))) (node (node (lf 1279039888305635340) (lf 16107044918) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530505183301) (lf 828744803935240200) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 7305766418486741418004) (lf 1957999) (lf 1957999)) (node (lf 3359091) (lf 891817186803892286) (lf 3359091) (lf 3359091))) (node (node (lf 15369347237) (lf 136354475212896) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082885) (lf 7453277314084833198088) (lf 114912724082885) (lf 114912724082885)) (node (lf 974951) (lf 999900282413105174) (lf 974951) (lf 974951)) (lf 15033524320))))) (node (node (node (node (node (lf 90117) (lf 15436177510) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 136354743648356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 936861435992506508) (lf 855785093397463048) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114783975) (lf 8191210135125922136086) (lf 17114783975) (lf 17114783975))) (node (node (lf 1155211) (lf 126453166194790) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 9150593972437638709312) (lf 7449468967) (lf 7449468967)) (node (lf 14295802005) (lf 7305604284502109274124) (lf 14295802005) (lf 14295802005)) (node (lf 3440925) (lf 909828290536620064) (lf 3440925) (lf 3440925))) (node (node (lf 1543675923) (lf 1026943867054456860) (lf 1543675923) (lf 1543675923)) (node (lf 855786745484361882) (lf 891787500862357512) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709957996704) (lf 7674521155976508391444) (lf 123709957996704) (lf 123709957996704)) (node (lf 3490125) (lf 8781559997477323096102) (lf 3490125) (lf 3490125))) (node (node (lf 2214846487) (lf 112162668904506) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 7674521149379438624776) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324327) (lf 7305793440084505690132) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375481) (lf 999903577860980798) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1204363) (lf 119856096297014) (lf 1204363) (lf 1204363)) (node (lf 828759099600830600) (lf 105557948629046) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027448519) (lf 7453367386077380771848) (lf 14027448519) (lf 14027448519)) (node (lf 140204310388927) (lf 6051252716781923729434) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7527046280383705464964) (lf 1116987273641295900) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 1117018059967332424) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909840411) (lf 7305649320498383061004) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 891800694129475616) (lf 3326247) (lf 3326247))) (node (node (lf 116558232961156) (lf 11543314476) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691405471) (lf 101166210785318) (lf 106115691405471) (lf 106115691405471)) (node (lf 125909316706469) (lf 8781343814799604269076) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 7305793452179133595690) (lf 3490135) (lf 3490135))) (node (node (lf 12819095703) (lf 126456722931776) (lf 12819095703) (lf 12819095703)) (node (lf 6912811079) (lf 6051252706886319079432) (lf 6912811079) (lf 6912811079)) (node (lf 1080995317645164718) (lf 5903651740395191353366) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3359103) (lf 936857581124190278) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630814725) (lf 1116994971498381370) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 1144039658134208566) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553901283135817486237712) (lf 5682263784414951669772) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3449251) (lf 8191210137324945391642) (lf 3449251) (lf 3449251))) (node (node (lf 1302667) (lf 105557411676188) (lf 1302667) (lf 1302667)) (node (lf 132504104607889) (lf 9150666036628746534988) (lf 132504104607889) (lf 132504104607889)) (node (lf 8523620447) (lf 7674638245168773726220) (lf 8523620447) (lf 8523620447)) (node (lf 3424567) (lf 828759099465662500) (lf 3424567) (lf 3424567))) (node (node (lf 1543675913) (lf 8265006130714777223212) (lf 1543675913) (lf 1543675913)) (node (lf 175926222913568) (lf 7453115184498247565320) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941351) (lf 7305649324896429572116) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539297) (lf 8781541988576371720240) (lf 3539297) (lf 3539297))) (node (node (lf 123158188531870) (lf 119860458373196) (lf 123158188531870) (lf 123158188531870)) (node (lf 57729259970569) (lf 7305649318299359805448) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507124760752) (lf 8781370837496880168982) (lf 132507124760752) (lf 132507124760752)) (lf 136348770959388))) (node (node (node (lf 581639) (lf 112159515033676) (lf 581639) (lf 581639)) (node (lf 11611234469) (lf 9371981919621785370682) (lf 11611234469) (lf 11611234469)) (node (lf 1728595) (lf 5903633720499123699724) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 8191102054232423186464) (lf 3162383) (lf 3162383))) (node (node (lf 3288473609) (lf 123151745351708) (lf 3288473609) (lf 3288473609)) (node (lf 16644571321) (lf 9372063005305799114848) (lf 16644571321) (lf 16644571321)) (node (lf 1008928926708908190) (lf 891789699013197836) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3547567) (lf 882806693175001126) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 9372062976718496792620) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 7453151213295266594824) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 7674638249566820237332) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457387) (lf 999913478834339920) (lf 3457387) (lf 3457387))) (node (node (lf 12013887651) (lf 123159932829786) (lf 12013887651) (lf 12013887651)) (node (lf 981896882577490058) (lf 6494019600652427411464) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 991349) (lf 765694407004733462) (lf 991349) (lf 991349)) (lf 1105992)))) (node (node (node (node (lf 548875) (lf 1138794) (lf 548875) (lf 548875)) (node (lf 15503581351) (lf 136354877866086) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 936849886690279432) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583272) (lf 8191237156723686408214) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1155085) (lf 136348770959466) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 9371981922920320254016) (lf 12819243183) (lf 12819243183)) (node (lf 6375923735) (lf 6272613637970259607564) (lf 6375923735) (lf 6375923735)) (node (lf 3178785) (lf 1071957877122252832) (lf 3178785) (lf 3178785))) (node (node (lf 10403094675) (lf 1117015860944044060) (lf 10403094675) (lf 10403094675)) (node (lf 12886425772) (lf 891789699885613068) (lf 12886425772) (lf 12886425772)) (node (lf 7181492323) (lf 5903651739295679725588) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 8781650069469870669862) (lf 3244369) (lf 3244369))) (node (node (lf 4228112411) (lf 125356808634426) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 5903651732698609958920) (lf 117111747289221) (lf 117111747289221)) (node (lf 110620845065368920025317422) (lf 7453376399873705295892) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3473785) (lf 8191246189211708604484) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597587) (lf 126452897726518) (lf 1597587) (lf 1597587)) (node (lf 101166882275464) (lf 1026926274868150326) (lf 101166882275464) (lf 101166882275464)) (node (lf 14966972619) (lf 7453376393276635529224) (lf 14966972619) (lf 14966972619)) (node (lf 140204243271870) (lf 828750302701420570) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 647185) (lf 589852) (lf 647185) (lf 647185)) (node (lf 11216124835161333661712) (lf 1144040757645852744) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122610245066955) (lf 6494001588452941152268) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 8191291205416773091360) (lf 3260715) (lf 3260715))) (node (node (lf 14228299908) (lf 123156845821996) (lf 14228299908) (lf 14228299908)) (node (lf 140200551866543) (lf 130849736343656) (lf 140200551866543) (lf 140200551866543)) (node (lf 125909249589412) (lf 6493974571253223391252) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473755) (lf 909820590197129258) (lf 3473755) (lf 3473755))) (node (node (lf 2214846493) (lf 139650862661696) (lf 2214846493) (lf 2214846493)) (node (lf 1035941177349128326) (lf 828750301493461000) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974385) (lf 8191048005539336503318) (lf 1974385) (lf 1974385)) (node (lf 3506559) (lf 1071965570348154950) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221568645) (lf 1026926277217255488) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 1144050653250650166) (lf 1417261) (lf 1417261)) (node (lf 132505178595533) (lf 6272559594774731063308) (lf 132505178595533) (lf 132505178595533)) (node (lf 3383707) (lf 882790196339834906) (lf 3383707) (lf 3383707))) (node (node (lf 1433735) (lf 139646432886812) (lf 1433735) (lf 1433735)) (node (lf 3691405347) (lf 981901274113589332) (lf 3691405347) (lf 3691405347)) (node (lf 8523604059) (lf 101164465848332) (lf 8523604059) (lf 8523604059)) (node (lf 3440955) (lf 792723701350400036) (lf 3440955) (lf 3440955))) (node (node (lf 153933775552520) (lf 7822338316140471222316) (lf 153933775552520) (lf 153933775552520)) (node (lf 106115691389105) (lf 8781280757807751200776) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846502) (lf 6494001592850987663380) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457381) (lf 891817192172601406) (lf 3457381) (lf 3457381))) (node (node (lf 1335331) (lf 13691076684) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 8781388844198808289288) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 7674584207470803320854) (lf 974947) (lf 974947)) (lf 837764098019508268))) (node (node (node (lf 1630343) (lf 1117009265149542484) (lf 1630343) (lf 1630343)) (node (lf 11879686285) (lf 1144019866924679232) (lf 11879686285) (lf 11879686285)) (node (lf 14698586323) (lf 6493929530858903093260) (lf 14698586323) (lf 14698586323)) (node (lf 3293455) (lf 8191120068630932701216) (lf 3293455) (lf 3293455))) (node (node (lf 5436219409) (lf 981896874993221660) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629402) (lf 9150666049822886068324) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1144036915530023070) (lf 8781587004781436207116) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162439) (lf 999900283486847014) (lf 3162439) (lf 3162439))) (node (node (lf 981886983751221386) (lf 13690830902) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624729795) (lf 8781316786604770230280) (lf 13624729795) (lf 13624729795)) (node (lf 13282196226605860044872) (lf 882806691967041556) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3285391) (lf 130854232637544) (lf 3285391) (lf 3285391))) (node (node (lf 1315075282931302404) (lf 131956025983066) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535388921869) (lf 7305676339897124077576) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 7674638250666331865110) (lf 8523817079) (lf 8523817079)) (lf 14227767307)))) (node (node (node (node (lf 1106053) (lf 16644137080) (lf 1106053) (lf 1106053)) (node (lf 11208532105) (lf 17046683754) (lf 11208532105) (lf 11208532105)) (node (lf 7449747535) (lf 7231979435594699227144) (lf 7449747535) (lf 7449747535)) (node (lf 16712122552) (lf 8191246163922941165590) (lf 16712122552) (lf 16712122552))) (node (node (lf 80999653353768227677749252) (lf 11543085084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 1080980466318344264) (lf 16040452267) (lf 16040452267)) (node (lf 1540295950055555094) (lf 7231844329804901122060) (lf 1540295950055555094) (lf 1540295950055555094)) (node (lf 3293473) (lf 7305793446681575456800) (lf 3293473) (lf 3293473))) (node (node (lf 12013723795) (lf 1144039658134208540) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 747680009367633942) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 6493947549655459119124) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 792726999885283370) (lf 3391829) (lf 3391829))) (node (node (lf 6375858207) (lf 136351925076026) (lf 6375858207) (lf 6375858207)) (node (lf 954875284410613892) (lf 6493947543058389352456) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192058063) (lf 8781541973183208931348) (lf 132507192058063) (lf 132507192058063)) (node (lf 3219847) (lf 8191291225207982391364) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 131950724382774) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 1117004865827602486) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040845519) (lf 8781541966586139164680) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 7674566195271317061658) (lf 3195139) (lf 3195139))) (node (node (lf 647199) (lf 15033171996) (lf 647199) (lf 647199)) (node (lf 132504104607919) (lf 1117024657037197384) (lf 132504104607919) (lf 132504104607919)) (node (lf 122060489244874) (lf 7010528436916257636364) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178801) (lf 1071944679627227168) (lf 3178801) (lf 3178801))) (node (node (lf 253975) (lf 131952938975276) (lf 253975) (lf 253975)) (node (lf 1144019871287689374) (lf 5903588682303826657288) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 61029942616103) (lf 7305631310497920057364) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 855780693203468336) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293661) (lf 15033172040) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453701) (lf 7453205256490795139080) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454063665) (lf 6493974572352735019030) (lf 62129454063665) (lf 62129454063665)) (node (lf 229387) (lf 1071967769371410506) (lf 229387) (lf 229387)))) (node (node (node (lf 11074183301) (lf 1116998270033264704) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 8486367067296275890234) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 7231790286609372577804) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293449) (lf 7305649331493499338784) (lf 3293449) (lf 3293449))) (node (node (lf 1695919) (lf 981890277923356700) (lf 1695919) (lf 1695919)) (node (lf 34638307680279) (lf 9371981937213971415130) (lf 34638307680279) (lf 34638307680279)) (node (lf 123710025195727) (lf 855760901994168332) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309887) (lf 882795693897973796) (lf 3309887) (lf 3309887))) (node (node (lf 50031738740763) (lf 8412724198492798189612) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526433) (lf 6051198663690790535176) (lf 12953526433) (lf 12953526433)) (node (lf 62129454243941) (lf 8781397857995132813332) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457383) (lf 936856486981271620) (lf 3457383) (lf 3457383))) (node (node (lf 6644097059) (lf 119860995244116) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385855918090) (lf 7010510420318724866056) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13651122103079349665842) (lf 828753600967917590) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1035922481624170540))) (node (node (node (lf 9740205138888510980100) (lf 1117012563684425818) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 9371900858127027437632) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 675616916899020812) (lf 14698569875) (lf 14698569875)) (node (lf 3490073) (lf 7305703374689027883040) (lf 3490073) (lf 3490073))) (node (node (lf 14026940557) (lf 981901273039798300) (lf 14026940557) (lf 14026940557)) (node (lf 12819325099) (lf 9372026979807314968678) (lf 12819325099) (lf 12819325099)) (node (lf 193520556818464) (lf 6124994653782087483412) (lf 193520556818464) (lf 193520556818464)) (node (lf 3457353) (lf 855775195645329446) (lf 3457353) (lf 3457353))) (node (node (lf 15944730714125) (lf 15301640246) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 6124994647185017716744) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 999900282278887444) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457393) (lf 7453376422963449479230) (lf 3457393) (lf 3457393))) (node (node (lf 15369281699) (lf 126458870415456) (lf 15369281699) (lf 15369281699)) (node (lf 1495239061920104460) (lf 8781415865796572561416) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8523800679) (lf 891813891356016662) (lf 8523800679) (lf 8523800679)) (lf 15033171975)))) (node (node (node (node (lf 1597573) (lf 105562176487478) (lf 1597573) (lf 1597573)) (node (lf 12416589989) (lf 102259413696566) (lf 12416589989) (lf 12416589989)) (node (lf 6375989319) (lf 8191210127429340741640) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563640414) (lf 8191291199919214952470) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 112711552868493) (lf 1026915279751708700) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 1117015860944044104) (lf 1450033) (lf 1450033)) (node (lf 16644833492) (lf 8191075021639542636556) (lf 16644833492) (lf 16644833492)) (node (lf 3162407) (lf 882793494874718240) (lf 3162407) (lf 3162407))) (node (node (lf 7748434236364146507923) (lf 1117024657037197340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705583) (lf 999883787524096026) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 7305604288900155785236) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539285) (lf 101166479114282) (lf 3539285) (lf 3539285))) (node (node (lf 14966595743) (lf 116561118134336) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276964839556) (lf 7453178234893030866952) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 140203773452495) (lf 936830093333495828) (lf 140203773452495) (lf 140203773452495)) (node (lf 3441021) (lf 8191264204709729747014) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1409392645) (lf 954865384912748602) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 1035951066443415606) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 8191291192222633558024) (lf 62128917192781) (lf 62128917192781)) (node (lf 3318163) (lf 7010555466210603302938) (lf 3318163) (lf 3318163))) (node (node (lf 1187975) (lf 16107044892) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 9150566957436944203852) (lf 132503030833297) (lf 132503030833297)) (node (lf 999919527894007962) (lf 828759097855049740) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309873) (lf 7010528450110397169700) (lf 3309873) (lf 3309873))) (node (node (lf 86871553228934) (lf 864785690750533676) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 6493884492663606050824) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 8781370836397368541204) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440993) (lf 7453376415266868084784) (lf 3440993) (lf 3440993))) (node (node (lf 123708011454623) (lf 16107044936) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453641) (lf 8781370829800298774536) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792259289136) (lf 7453205264187376533526) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 119856096296988))) (node (node (node (lf 1105927) (lf 123154362794056) (lf 1105927) (lf 1105927)) (node (lf 1351106279510409228) (lf 9371864826031473524794) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080978823360118928) (lf 8191020978444014092300) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3244301) (lf 828753601639006240) (lf 3244301) (lf 3244301))) (node (node (lf 2214731789) (lf 1080969471201902620) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 9371981940512506298464) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862815) (lf 882782499758440460) (lf 140202833862815) (lf 140202833862815)) (node (lf 3440961) (lf 999889284209819684) (lf 3440961) (lf 3440961))) (node (node (lf 85232590957989897410068490) (lf 9371972904725949218860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 828743704423596040) (lf 1597507) (lf 1597507)) (node (lf 62129454243913) (lf 765693307493105684) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342697) (lf 108864000032838) (lf 3342697) (lf 3342697))) (node (node (lf 15235063971) (lf 14227947604) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 7674593206973476683784) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 6494019608349008805910) (lf 1859795) (lf 1859795)) (lf 12482723851))) (node (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 8412724209487914467392) (lf 3154468903) (lf 3154468903)) (node (lf 1531287650685304852) (lf 6272586616372495335436) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3244315) (lf 8781442900588476366880) (lf 3244315) (lf 3244315))) (node (node (lf 11879587985) (lf 1026940568519524380) (lf 11879587985) (lf 11879587985)) (node (lf 105015911276715) (lf 9372063014101892137072) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321425) (lf 7010438369321756573716) (lf 15101321425) (lf 15101321425)) (node (lf 3260747) (lf 7674737338654227218470) (lf 3260747) (lf 3260747))) (node (node (lf 1279038238836817932) (lf 16643981366) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 7010438362724686807048) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929895) (lf 7674701299961603538964) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424627) (lf 8781541996272953114686) (lf 3424627) (lf 3424627))) (node (node (lf 15369281669) (lf 139653010145376) (lf 15369281669) (lf 15369281669)) (node (lf 114912724082829) (lf 7674638242969750470664) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 101165136936982) (lf 7986798647) (lf 7986798647)) (lf 15301640203))))) (node (node (node (node (node (lf 286725) (lf 868359) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 139653278580836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114362968260748) (lf 882806691161735176) (lf 114362968260748) (lf 114362968260748)) (node (lf 139654621749478) (lf 855766399552307222) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1269899) (lf 1080990363735162982) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 9371954901322555981888) (lf 7449600047) (lf 7449600047)) (node (lf 117112082825364) (lf 7674539165976971395084) (lf 117112082825364) (lf 117112082825364)) (node (lf 3473693) (lf 936849888300892192) (lf 3473693) (lf 3473693))) (node (node (lf 1812111379) (lf 1035951066443415580) (lf 1812111379) (lf 1812111379)) (node (lf 1581243) (lf 666609718516678668) (lf 1581243) (lf 1581243)) (node (lf 1859683) (lf 8191029990041315360788) (lf 1859683) (lf 1859683)) (node (lf 3539277) (lf 936839988938145830) (lf 3539277) (lf 3539277))) (node (node (lf 4228128799) (lf 116560715481146) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 8191029983444245594120) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438291535) (lf 7453367392674450538516) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408249) (lf 1071961172301643838) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1335435) (lf 123154362794038) (lf 1335435) (lf 1335435)) (node (lf 101166882275492) (lf 918839882200645686) (lf 101166882275492) (lf 101166882275492)) (node (lf 14966989007) (lf 7674728314962298044424) (lf 14966989007) (lf 14966989007)) (node (lf 140204310257855) (lf 6125039693076896153626) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 918828891648401546) (lf 442396) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11215908654132681342992) (lf 126450951569480) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558297154224275530) (lf 7453223273088327909388) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 8781541979780278698016) (lf 3162411) (lf 3162411))) (node (node (lf 14228299922) (lf 112161729380396) (lf 14228299922) (lf 14228299922)) (node (lf 140200686117051) (lf 936845487368699952) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369781444) (lf 6051252713483388846100) (lf 15369781444) (lf 15369781444)) (node (lf 3359067) (lf 8191246174918057443370) (lf 3359067) (lf 3359067))) (node (node (lf 14966579351) (lf 12885770304) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 6125039683181291503624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144046262788145326) (lf 6272586621870053474326) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3383707) (lf 8781587036667273412678) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 1144016569262653498) (lf 9463472261) (lf 9463472261)) (node (lf 837765199746654346) (lf 1080990361923141686) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 101553901350691461298487312) (lf 5903624713299868942348) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3482023) (lf 855768598575562778) (lf 3482023) (lf 3482023))) (node (node (lf 1433739) (lf 4832280604) (lf 1433739) (lf 1433739)) (node (lf 8855301943827497320592) (lf 9372026965513663807564) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510338079) (lf 792710507210866700) (lf 6510338079) (lf 6510338079)) (node (lf 3522871) (lf 7010555471708161441828) (lf 3522871) (lf 3522871))) (node (node (lf 2214780937) (lf 9371810775139363586092) (lf 2214780937) (lf 2214780937)) (node (lf 12953575609) (lf 7674476113383164837896) (lf 12953575609) (lf 12953575609)) (node (lf 131407143297191) (lf 7674584206371291693076) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375461) (lf 909823888732012592) (lf 3375461) (lf 3375461))) (node (node (lf 1008911880453079184) (lf 123158993305676) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729796874249) (lf 7453223270889304653832) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507124760752) (lf 6272631657866327261206) (lf 132507124760752) (lf 132507124760752)) (lf 11543085067))) (node (node (node (lf 1122439) (lf 1117004867103031372) (lf 1122439) (lf 1122439)) (node (lf 11611234445) (lf 9372062984415078187066) (lf 11611234445) (lf 11611234445)) (node (lf 696403) (lf 6051207673089068548108) (lf 696403) (lf 696403)) (node (lf 3211535) (lf 747685506053357600) (lf 3211535) (lf 3211535))) (node (node (lf 5435957257) (lf 126450682888220) (lf 5435957257) (lf 5435957257)) (node (lf 1531963) (lf 8855473108646722584676) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479582) (lf 8191264172823892541452) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178821) (lf 891813892429758502) (lf 3178821) (lf 3178821))) (node (node (lf 837756402512576650) (lf 12482723894) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624713411) (lf 7674512142180183867400) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642313) (lf 792714905257377812) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539307) (lf 114361558171728) (lf 3539307) (lf 3539307))) (node (node (lf 15235113123) (lf 125358956118106) (lf 15235113123) (lf 15235113123)) (node (lf 981897982089117834) (lf 828755799051681800) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958565) (lf 828759098526138390) (lf 958565) (lf 958565)) (lf 1138760)))) (node (node (node (node (lf 286739) (lf 16107044875) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 139653412798566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 999900281473581064) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161204) (lf 882787997316579350) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 24740957921293) (lf 139647305891946) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040468655) (lf 1116998268758081600) (lf 16040468655) (lf 16040468655)) (node (lf 1540295950055653446) (lf 6493974566855176880140) (lf 1540295950055653446) (lf 1540295950055653446)) (node (lf 3211553) (lf 7305766425083811184672) (lf 3211553) (lf 3211553))) (node (node (lf 12013707411) (lf 1144037459110920220) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 936825696159399948) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 6051225691885624573972) (lf 15504023779) (lf 15504023779)) (node (lf 3260753) (lf 828759099868315690) (lf 3260753) (lf 3260753))) (node (node (lf 6375596059) (lf 126456320278586) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 6051225685288554807304) (lf 125907840311429) (lf 125907840311429)) (node (lf 110621361578709332567638062) (lf 7674737328758622568468) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3506553) (lf 891820485338775620) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597603) (lf 126453166161974) (lf 1597603) (lf 1597603)) (node (lf 101166882259080) (lf 1035933474257109046) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040714443) (lf 7674737322161552801800) (lf 16040714443) (lf 16040714443)) (node (lf 140204243140798) (lf 7010483408616565243930) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 385035) (lf 13690830876) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 131948912394312) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066907) (lf 828753600296828940) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 936836690403262496) (lf 3309867) (lf 3309867))) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (node (lf 140200551866527) (lf 5460866824533992112136) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369535652) (lf 828750302298767380) (lf 15369535652) (lf 15369535652)) (node (lf 3490139) (lf 101166881767472) (lf 3490139) (lf 3490139))) (node (node (lf 4362346527) (lf 13690830920) (lf 4362346527) (lf 4362346527)) (node (lf 126457193447558) (lf 7010483398720960593928) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856913489) (lf 693636812966674454) (lf 62129856913489) (lf 62129856913489)) (node (lf 3539327) (lf 8191291228506517274698) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10000375941) (lf 1035933476472012864) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 864793387868880954) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 6493920523659648335884) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178761) (lf 936833391868379162) (lf 3178761) (lf 3178761))) (node (node (lf 1695879) (lf 864793387331960860) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 8486511200076538052698) (lf 12550824099) (lf 12550824099)) (node (lf 8523604047) (lf 7305766414088694906892) (lf 8523604047) (lf 8523604047)) (node (lf 3473723) (lf 855774096133701668) (lf 3473723) (lf 3473723))) (node (node (lf 153933775536136) (lf 8855355984270085161004) (lf 153933775536136) (lf 153933775536136)) (node (lf 106115691389089) (lf 5534689829625983565832) (lf 106115691389089) (lf 106115691389089)) (node (lf 1071983720075411622) (lf 828753600833699860) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506533) (lf 936853188446388286) (lf 3506533) (lf 3506533))) (node (node (lf 2617548835) (lf 131955086458956) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 6272640657369000624136) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 738672809240461334) (lf 974899) (lf 974899)) (lf 864785695783780396))) (node (node (node (lf 1122313) (lf 1144030862913814612) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 9150503900445091135552) (lf 11611185293) (lf 11611185293)) (node (lf 14295916739) (lf 828744804203675660) (lf 14295916739) (lf 14295916739)) (node (lf 3326223) (lf 765699904562872352) (lf 3326223) (lf 3326223))) (node (node (lf 9731940489) (lf 1008918473160097820) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814563866) (lf 9372026978707803340900) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 5682272796012252938260) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 101166210678822) (lf 3211591) (lf 3211591))) (node (node (lf 8043618172539877081226) (lf 14227767350) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161600707) (lf 5682272789415183171592) (lf 14161600707) (lf 14161600707)) (node (lf 13282196226605860028488) (lf 891813891221798932) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3309935) (lf 7305793463174249873470) (lf 3309935) (lf 3309935))) (node (node (lf 10773348923200854310916) (lf 136354072559706) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 7453250292487068925960) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 792716004769005590) (lf 8121147495) (lf 8121147495)) (lf 14228217940)))) (node (node (node (node (lf 1138821) (lf 17046683655) (lf 1138821) (lf 1138821)) (node (lf 12416589991) (lf 136355548954736) (lf 12416589991) (lf 12416589991)) (node (lf 5302214727) (lf 7305766411889671651336) (lf 5302214727) (lf 5302214727)) (node (lf 3113076) (lf 891795196571336726) (lf 3113076) (lf 3113076))) (node (node (lf 81000833945388945089052676) (lf 864785690750451740) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 1008926169741606984) (lf 12819226791) (lf 12819226791)) (node (lf 16711950549) (lf 7305631306099873546252) (lf 16711950549) (lf 16711950549)) (node (lf 3326241) (lf 7453367399271520305184) (lf 3326241) (lf 3326241))) (node (node (lf 14161207443) (lf 1080990361923141660) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956087) (lf 891795197443751958) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 828747003763834900) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 855785095679164458) (lf 3424597) (lf 3424597))) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (node (lf 1026932878448541828) (lf 828747002958528520) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507192058031) (lf 7674755343157132083220) (lf 132507192058031) (lf 132507192058031)) (node (lf 3375485) (lf 936856481612562500) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1409359877) (lf 136348770959414) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 1144026463994478646) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 7674755336560062316552) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 720660609754202138) (lf 3227907) (lf 3227907))) (node (node (lf 647215) (lf 15301640220) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 1144046255204073544) (lf 11879686289) (lf 11879686289)) (node (lf 122060489244826) (lf 7305676342096147333132) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211569) (lf 828753601907441700) (lf 3211569) (lf 3211569))) (node (node (lf 450583) (lf 136350985551916) (lf 450583) (lf 450583)) (node (lf 9371810785588751483038) (lf 6051162634893771505672) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731273252903) (lf 7453205263087864905748) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342687) (lf 7305793455477668479024) (lf 3342687) (lf 3342687))) (node (node (lf 4362346513) (lf 15301640264) (lf 4362346513) (lf 4362346513)) (node (lf 57729259987013) (lf 7674566185375712411656) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657386792662138960) (lf 828750302432985110) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 1138716) (lf 999913473465630800) (lf 1138716) (lf 1138716)))) (node (node (node (lf 13221666949) (lf 112159514787912) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458404) (lf 1116994970222919738) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353681) (lf 7305577262904345001996) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326217) (lf 7674584212968361459744) (lf 3326217) (lf 3326217))) (node (node (lf 7600842271574581133446) (lf 1026926274868150300) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 1117012562409242714) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862875) (lf 7305793435686459179020) (lf 140202833862875) (lf 140202833862875)) (node (lf 3350935) (lf 7674737337554715590692) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 1008900881645305900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953460897) (lf 6124985639985762959368) (lf 12953460897) (lf 12953460897)) (node (lf 66527500755045) (lf 6494019607249497178132) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211625) (lf 107764488405060) (lf 3211625) (lf 3211625))) (node (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 7231871349203642138632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 7305658333195195957270) (lf 2023651) (lf 2023651)) (lf 94567328989228))) (node (node (node (lf 9731907717) (lf 1144034161448697946) (lf 9731907717) (lf 9731907717)) (node (lf 3288719399) (lf 8265123235300205346880) (lf 3288719399) (lf 3288719399)) (node (lf 981901281160872082) (lf 8781325796003048243212) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3522841) (lf 7674638256163890004000) (lf 3522841) (lf 3522841))) (node (node (lf 10805715081) (lf 1008922871206674460) (lf 10805715081) (lf 10805715081)) (node (lf 12819325083) (lf 9372063008604333998182) (lf 12819325083) (lf 12819325083)) (node (lf 1585320401457250336) (lf 6272568606372032331796) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490121) (lf 8781505954281794551846) (lf 3490121) (lf 3490121))) (node (node (lf 18143888187405) (lf 15435874358) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 6272568599774962565128) (lf 1613893) (lf 1613893)) (node (lf 1630363545428901930) (lf 101165002719252) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3482023) (lf 7674737351848366751806) (lf 3482023) (lf 3482023))) (node (node (lf 125905692565667) (lf 15033253984) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495237412451287052) (lf 7010555456314998652936) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1040503) (lf 909828289865531414) (lf 1040503) (lf 1040503)) (lf 15033491552)))) (node (node (node (node (lf 1204359) (lf 9060286518) (lf 1204359) (lf 1204359)) (node (lf 11879620745) (lf 918836583665713206) (lf 11879620745) (lf 11879620745)) (node (lf 7449731143) (lf 855758702970912776) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563640382) (lf 936831192845123606) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 112711552835717) (lf 1035922479140667420) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622125) (lf 1144037459110920264) (lf 35737416622125) (lf 35737416622125)) (node (lf 2031828) (lf 720652913172807692) (lf 2031828) (lf 2031828)) (node (lf 3211559) (lf 7453376406470775062560) (lf 3211559) (lf 3211559))) (node (node (lf 1220629) (lf 1144050653250650140) (lf 1220629) (lf 1220629)) (node (lf 96111964126363120197550110) (lf 855771897982861344) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13134604255219359170628) (lf 7674539170375017906196) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3359063) (lf 7305766430581369323562) (lf 3359063) (lf 3359063))) (node (node (lf 10671579287) (lf 119859653066816) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 7674539163777948139528) (lf 1630279) (lf 1630279)) (node (lf 140203773452463) (lf 8781587009179482718228) (lf 140203773452463) (lf 140203773452463)) (node (lf 3473789) (lf 909835983359918150) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2483134469) (lf 981886982677020730) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 1035953265466703926) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192777) (lf 936823496263729160) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326211) (lf 936849887898239002) (lf 3326211) (lf 3326211))) (node (node (lf 1302673) (lf 16643981340) (lf 1302673) (lf 1302673)) (node (lf 12953460881) (lf 9150593979034708475980) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 7010555458514021908492) (lf 1826911) (lf 1826911)) (node (lf 3326257) (lf 7305676355290286866468) (lf 3326257) (lf 3326257))) (node (node (lf 10134634630) (lf 1144008871808253996) (lf 10134634630) (lf 10134634630)) (node (lf 35738356162593) (lf 7010393326728413020168) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526567) (lf 6272631656766815633428) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473761) (lf 7674737344151785357360) (lf 3473761) (lf 3473761))) (node (node (lf 123708011454609) (lf 16643981384) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259986953) (lf 6125057697579801018376) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507191877809) (lf 7674566193072293806102) (lf 132507191877809) (lf 132507191877809)) (lf 123154631229468))) (node (node (node (lf 73735) (lf 126452897726536) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 9371900854828492554298) (lf 97318390292645) (lf 97318390292645)) (node (lf 8855446076609906966672) (lf 666609717644263436) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3260685) (lf 7305658338692754096160) (lf 3260685) (lf 3260685))) (node (node (lf 3288473613) (lf 1116998268757737500) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 1080987063388291168) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202699612367) (lf 7453376395475658784780) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473729) (lf 828755801064947750) (lf 3473729) (lf 3473729))) (node (node (lf 102815008776339) (lf 1035922479409578028) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 7010429355525432049672) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 828759098391920660) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359083) (lf 1071965575314260038) (lf 3359083) (lf 3359083))) (node (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 8191102041038283653128) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 828755799991205910) (lf 1859763) (lf 1859763)) (lf 12483387450))) (node (node (node (lf 221195) (lf 1117015862219309152) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 8486511185782886891584) (lf 4228243499) (lf 4228243499)) (node (lf 1531287650685190164) (lf 828747003226963980) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3277083) (lf 855785095008075808) (lf 3277083) (lf 3277083))) (node (node (lf 14027071633) (lf 1035947767908483100) (lf 14027071633) (lf 14027071633)) (node (lf 105015911276699) (lf 675614718748180488) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321377) (lf 7231799298206673846292) (lf 15101321377) (lf 15101321377)) (node (lf 3293515) (lf 8191246172719034187814) (lf 3293515) (lf 3293515))) (node (node (lf 1279039888305586188) (lf 17046683702) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042086981) (lf 7231799291609604079624) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826572574827) (lf 8191210134026410508308) (lf 69826572574827) (lf 69826572574827)) (node (lf 3473779) (lf 909831585313407038) (lf 3473779) (lf 3473779))) (node (node (lf 1026915284114751620) (lf 126459138850916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 8191147077034557440008) (lf 112713566560397) (lf 112713566560397)) (node (lf 974903) (lf 1071957876451164182) (lf 974903) (lf 974903)) (lf 15301959780))))) (node (node (node (node (node (lf 548869) (lf 1106026) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 15435907174) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713499443340) (lf 891813890416492552) (lf 112713499443340) (lf 112713499443340)) (node (lf 2039929) (lf 7305793441184017317910) (lf 2039929) (lf 2039929))) (node (node (lf 1400971) (lf 1117019160754192486) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 8855464081656258527296) (lf 11879702699) (lf 11879702699)) (node (lf 6376022087) (lf 693631315408535564) (lf 6376022087) (lf 6376022087)) (node (lf 3490077) (lf 999900283084193824) (lf 3490077) (lf 3490077))) (node (node (lf 1812127763) (lf 123152416636956) (lf 1812127763) (lf 1812127763)) (node (lf 1532077) (lf 720652914045222924) (lf 1532077) (lf 1532077)) (node (lf 6913040483) (lf 675621314945531924) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 8781587019075087368230) (lf 3178833) (lf 3178833))) (node (node (lf 6375612447) (lf 119859250413626) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 675614717875765256) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438291503) (lf 7674728321559367811092) (lf 69826438291503) (lf 69826438291503)) (node (lf 3424633) (lf 7453376426261984362564) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597579) (lf 123154631229494) (lf 1597579) (lf 1597579)) (node (lf 96768164659336) (lf 954868679756480566) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040730831) (lf 8191237149027105013768) (lf 16040730831) (lf 16040730831)) (node (lf 140203773386943) (lf 6272613645666841002010) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 918828891447050372) (lf 12482723868) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124826914795126800) (lf 1080990361923141704) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1558297154224275482) (lf 7674584201973245181964) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 8191264183819008819232) (lf 3195179) (lf 3195179))) (node (node (lf 116558232961156) (lf 116559775957036) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117039) (lf 114361558278224) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369781412) (lf 6125039689778361270292) (lf 15369781412) (lf 15369781412)) (node (lf 3391835) (lf 891806191687614506) (lf 3391835) (lf 3391835))) (node (node (lf 14966841503) (lf 131954281152576) (lf 14966841503) (lf 14966841503)) (node (lf 127007486173379) (lf 6272613635771236352008) (lf 127007486173379) (lf 127007486173379)) (node (lf 9372026984762097385646) (lf 828747003898052630) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3408255) (lf 999907975907491910) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10000343173) (lf 105562176553024) (lf 10000343173) (lf 10000343173)) (node (lf 837764100167843978) (lf 1144040757645852726) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 101553901350691461298454544) (lf 6051198665889813790732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3514795) (lf 7305793443383040573466) (lf 3514795) (lf 3514795))) (node (node (lf 1695883) (lf 125351036895260) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 9372062994310682837068) (lf 1466419) (lf 1466419)) (node (lf 69825498701855) (lf 8781442889593360089100) (lf 69825498701855) (lf 69825498701855)) (node (lf 3359035) (lf 7305703376888051138596) (lf 3359035) (lf 3359035))) (node (node (lf 2214764553) (lf 1008900880974020652) (lf 2214764553) (lf 2214764553)) (node (lf 12953575601) (lf 8190984947447971807240) (lf 12953575601) (lf 12953575601)) (node (lf 135805189808295) (lf 738671709728833556) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391845) (lf 936845486496284720) (lf 3391845) (lf 3391845))) (node (node (lf 1008911880453079184) (lf 125358016593996) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12101532530700077023300) (lf 8191093033839028895752) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16174940336) (lf 6493992586751244533782) (lf 16174940336) (lf 16174940336)) (lf 11543863340))) (node (node (node (lf 1237127) (lf 981901276328181844) (lf 1237127) (lf 1237127)) (node (lf 11879686309) (lf 1008911876090298432) (lf 11879686309) (lf 11879686309)) (node (lf 6107603027) (lf 6124994649384040972300) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 6494019613846566944800) (lf 3244303) (lf 3244303))) (node (node (lf 3288604689) (lf 136347495497756) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 9150621013826612281444) (lf 34638576050203) (lf 34638576050203)) (node (lf 9371954918371161129118) (lf 909804097522712588) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195205) (lf 909828290939273254) (lf 3195205) (lf 3195205))) (node (node (lf 981871590588432522) (lf 12885426230) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 8191020976244990836744) (lf 14161584323) (lf 14161584323)) (node (lf 13282196226605860044900) (lf 8781442893991406600212) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162479) (lf 122058139566174) (lf 3162479) (lf 3162479))) (node (node (lf 8338730055520019054755) (lf 126458467762266) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 7010528434717234380808) (lf 1679437) (lf 1679437)) (node (lf 958549) (lf 7010555464011580047382) (lf 958549) (lf 958549)) (lf 13691347020)))) (node (node (node (node (lf 548899) (lf 16107266160) (lf 548899) (lf 548899)) (node (lf 11879637157) (lf 16107044970) (lf 11879637157) (lf 11879637157)) (node (lf 5436465223) (lf 101164197412872) (lf 5436465223) (lf 5436465223)) (node (lf 206716307144808) (lf 7453376400973216923670) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 42333143932933) (lf 1117024658312331376) (lf 42333143932933) (lf 42333143932933)) (node (lf 11745452199) (lf 1080976068271767624) (lf 11745452199) (lf 11745452199)) (node (lf 1540295950055653398) (lf 828750301761896460) (lf 1540295950055653398) (lf 1540295950055653398)) (node (lf 3244321) (lf 8191210140623480274976) (lf 3244321) (lf 3244321))) (node (node (lf 14161191059) (lf 1035953265466703900) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244535) (lf 999876090942701580) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 6125012668180596998164) (lf 15369789635) (lf 15369789635)) (node (lf 3342673) (lf 7010555475006696325162) (lf 3342673) (lf 3342673))) (node (node (lf 4228112407) (lf 12483117114) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 6125012661583527231496) (lf 125908377182341) (lf 125908377182341)) (node (lf 110621361578709332299202606) (lf 8191246162823429537812) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3539321) (lf 7674755369545411149892) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7158066364012550996100) (lf 9329000502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 126450682888246) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 8191246156226359771144) (lf 14966972615) (lf 14966972615)) (node (lf 140203706269886) (lf 7231844337501482516506) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 385031) (lf 14227767324) (lf 385031) (lf 385031)) (node (lf 132503030849709) (lf 136347495776328) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245001371) (lf 7453232280287582666764) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457325) (lf 8781587015776552484896) (lf 3457325) (lf 3457325))) (node (node (lf 188435) (lf 126455380754476) (lf 188435) (lf 188435)) (node (lf 864796144299262110) (lf 5534653800828964536328) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892455) (lf 7010483405318030360596) (lf 1892455) (lf 1892455)) (node (lf 3162463) (lf 7453340386469849055280) (lf 3162463) (lf 3162463))) (node (node (lf 4362346525) (lf 14227767368) (lf 4362346525) (lf 4362346525)) (node (lf 126457663250566) (lf 7231844327605877866504) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856913457) (lf 6125039690877872898070) (lf 62129856913457) (lf 62129856913457)) (node (lf 94567328481308) (lf 936859780147445834) (lf 94567328481308) (lf 94567328481308)))) (node (node (node (lf 11074117765) (lf 1035933476740448320) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 7527136375461634375738) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353741) (lf 828743704692031500) (lf 132506252353741) (lf 132506252353741)) (node (lf 3211529) (lf 6272631663363885400096) (lf 3211529) (lf 3211529))) (node (node (lf 1433759) (lf 1144016568389681180) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 9150593986731289870426) (lf 12550824083) (lf 12550824083)) (node (lf 8523603999) (lf 7453340366678639755276) (lf 8523603999) (lf 8523603999)) (node (lf 3506491) (lf 7305793448880598712356) (lf 3506491) (lf 3506491))) (node (node (lf 1269787) (lf 9150503889449974857772) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 5682263782215928414216) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108012517094375590) (lf 7305658332095684329492) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359079) (lf 999903583229689918) (lf 3359079) (lf 3359079))) (node (node (lf 2885984291) (lf 136353133035596) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 6494001586253917896712) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 8781388851895389683734) (lf 811091) (lf 811091)) (lf 954857688331354156))) (node (node (node (lf 4899020805) (lf 1008926172627337306) (lf 4899020805) (lf 4899020805)) (node (lf 792728653582860428) (lf 9371864829330008408128) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 7305586270103599759372) (lf 14295916691) (lf 14295916691)) (node (lf 3408153) (lf 7010555469509138186272) (lf 3408153) (lf 3408153))) (node (node (lf 10805715085) (lf 1080976068271767580) (lf 10805715085) (lf 10805715085)) (node (lf 1414162721943142426) (lf 1117019159479009382) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 5903633724897170210836) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 1071957877524906022) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236565) (lf 14630469686) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 5903633718300100444168) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 909828289731313684) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342703) (lf 7674728344649111994430) (lf 3342703) (lf 3342703))) (node (node (lf 1315106069256880132) (lf 139652607492186) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388872717) (lf 8191120055436793167880) (lf 44535388872717) (lf 44535388872717)) (node (lf 991351) (lf 8781442895090918227990) (lf 991351) (lf 991351)) (lf 14630469643)))) (node (node (node (node (lf 1204357) (lf 17046683659) (lf 1204357) (lf 1204357)) (node (lf 11879637129) (lf 139654083887216) (lf 11879637129) (lf 11879637129)) (node (lf 6375989323) (lf 7453340364479616499720) (lf 6375989323) (lf 6375989323)) (node (lf 2089087) (lf 8781541974282720559126) (lf 2089087) (lf 2089087))) (node (node (lf 81000834017446539126980612) (lf 918828887084204060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 1117012562409111624) (lf 16040452263) (lf 16040452263)) (node (lf 16644833492) (lf 7453205258689818394636) (lf 16644833492) (lf 16644833492)) (node (lf 3195173) (lf 7674728328156437577760) (lf 3195173) (lf 3195173))) (node (node (lf 12013756563) (lf 136347495776284) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956063) (lf 82471224672278) (lf 69823350956063) (lf 69823350956063)) (node (lf 1035953273856082082) (lf 7010456383720266088468) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473749) (lf 891813892698193962) (lf 3473749) (lf 3473749))) (node (node (lf 10805829783) (lf 12885491776) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276495052932) (lf 7231817306008113594376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203907735759) (lf 909808495569223700) (lf 140203907735759) (lf 140203907735759)) (node (lf 3391869) (lf 999906876395864132) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483101701) (lf 864793392365174842) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 1144030862041055286) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750395977) (lf 8191264170624869285896) (lf 53331750395977) (lf 53331750395977)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619))) (node (node (lf 81605370723245044590002182) (lf 15435874332) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686381) (lf 1144050653250650184) (lf 16174686381) (lf 16174686381)) (node (lf 122060489179290) (lf 7453250294686092181516) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244337) (lf 7674593222366639472676) (lf 3244337) (lf 3244337))) (node (node (lf 3691175955) (lf 139649520484396) (lf 3691175955) (lf 3691175955)) (node (lf 1144019871287591070) (lf 6124949611188743929864) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 61029808136231) (lf 7674566191972782178324) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375457) (lf 7674728336952530599984) (lf 3375457) (lf 3375457))) (node (node (lf 6510092321) (lf 15435874376) (lf 6510092321) (lf 6510092321)) (node (lf 40136939708425) (lf 8191075019440519381000) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792662138928) (lf 7010483406417541988374) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 9328574492) (lf 1071971067906293840) (lf 9328574492) (lf 9328574492)))) (node (node (node (lf 13221798021) (lf 116557292929096) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458380) (lf 1144016568389795898) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080987069898670284) (lf 7453151215494289850380) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3178765) (lf 738678306798600224) (lf 3178765) (lf 3178765))) (node (node (lf 1187857) (lf 1035933474257109020) (lf 1187857) (lf 1187857)) (node (lf 11437260579116744491030) (lf 9150666044325327929434) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123710025195679) (lf 7453367388276404027404) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375425) (lf 891802893152731172) (lf 3375425) (lf 3375425))) (node (node (lf 85232590831888008332066826) (lf 1026915280154820652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 6272559592575707807752) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273498697) (lf 828755799856988180) (lf 57731273498697) (lf 57731273498697)) (node (lf 3228009) (lf 936857586492899398) (lf 3228009) (lf 3228009))) (node (node (lf 11476967587) (lf 125358553464916) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 7305658325498614562824) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 747680008495218710) (lf 2023635) (lf 2023635)) (lf 1116987274916986924))) (node (node (node (lf 79174032212100) (lf 1035951068658057312) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 8486484164185122619456) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 5903651734897633214476) (lf 1744981) (lf 1744981)) (node (lf 3162395) (lf 8191147090228696973344) (lf 3162395) (lf 3162395))) (node (node (lf 11879456905) (lf 1080980466318344220) (lf 11879456905) (lf 11879456905)) (node (lf 12550824091) (lf 1117024657037197418) (lf 12550824091) (lf 12550824091)) (node (lf 1585320401457250336) (lf 6493929535256949604372) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162443) (lf 882796793409601574) (lf 3162443) (lf 3162443))) (node (node (lf 1279039888305635348) (lf 868406) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412161093) (lf 6493929528659879837704) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630361895557480490) (lf 1071957876316946452) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539313) (lf 8191246185913173721150) (lf 3539313) (lf 3539313))) (node (node (lf 11611185285) (lf 131956428636256) (lf 11611185285) (lf 11611185285)) (node (lf 1495239061920055308) (lf 7305703361494888349704) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8523800631) (lf 936849887629803542) (lf 8523800631) (lf 8523800631)) (lf 15033171979)))) (node (node (node (node (lf 1335431) (lf 112159514787894) (lf 1335431) (lf 1335431)) (node (lf 12416491657) (lf 954865381221548086) (lf 12416491657) (lf 12416491657)) (node (lf 7449862223) (lf 8781505937789120135176) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563509310) (lf 999881587628425238) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 774698310208405636) (lf 94565113888796) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446959) (lf 1035953265466703944) (lf 62126769446959) (lf 62126769446959)) (node (lf 2031840) (lf 828752500785184780) (lf 2031840) (lf 2031840)) (node (lf 3227943) (lf 7674737335355692335136) (lf 3227943) (lf 3227943))) (node (node (lf 5704491029) (lf 11543167020) (lf 5704491029) (lf 5704491029)) (node (lf 96114251527134608588390430) (lf 936836691275677728) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13134604255219359170596) (lf 8191048004439824875540) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3408215) (lf 855777394668585002) (lf 3408215) (lf 3408215))) (node (node (lf 12819095707) (lf 123158187999296) (lf 12819095707) (lf 12819095707)) (node (lf 4899528771) (lf 8191047997842755108872) (lf 4899528771) (lf 4899528771)) (node (lf 1144046262788341966) (lf 999880488116797460) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3506557) (lf 8781560015069509140550) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630618117) (lf 1035930178205564986) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649251) (lf 125351439925302) (lf 102816082649251) (lf 102816082649251)) (node (lf 53331750363153) (lf 999873891047030792) (lf 53331750363153) (lf 53331750363153)) (node (lf 3350935) (lf 999900282681540634) (lf 3350935) (lf 3350935))) (node (node (lf 1433745) (lf 17046683676) (lf 1433745) (lf 1433745)) (node (lf 16174817457) (lf 9371954907919625748556) (lf 16174817457) (lf 16174817457)) (node (lf 6510338139) (lf 7305703363693911605260) (lf 6510338139) (lf 6510338139)) (node (lf 3359031) (lf 7453250307880231714852) (lf 3359031) (lf 3359031))) (node (node (lf 10604437638) (lf 7084387488397454164012) (lf 10604437638) (lf 10604437638)) (node (lf 175926223028272) (lf 7231754255613330292744) (lf 175926223028272) (lf 175926223028272)) (node (lf 127008828350631) (lf 6493992585651732906004) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 8191246178216592326704) (lf 3490145) (lf 3490145))) (node (node (lf 105563922088080) (lf 17046683720) (lf 105563922088080) (lf 105563922088080)) (node (lf 57729796874309) (lf 6272631650169745866760) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175186128) (lf 8191075027137100775446) (lf 16175186128) (lf 16175186128)) (lf 126453166161948))) (node (node (node (lf 188423) (lf 136348770959432) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 9150566947541339553850) (lf 11879686315) (lf 11879686315)) (node (lf 1080987069898670224) (lf 8781316788803793485836) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293453) (lf 7453232291282698944544) (lf 3293453) (lf 3293453))) (node (node (lf 5435957261) (lf 1144019866924613660) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503480342) (lf 9150666047623862812768) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140202699612319) (lf 7674737324360576057356) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506497) (lf 828759099599880230) (lf 3506497) (lf 3506497))) (node (node (lf 120407194820755) (lf 1116987273641803820) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033730115) (lf 7231790284410349322248) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642341) (lf 7010555462912068419604) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391851) (lf 936859785516154954) (lf 3391851) (lf 3391851))) (node (node (lf 12013854883) (lf 136353669906516) (lf 12013854883) (lf 12013854883)) (node (lf 927853687049044106) (lf 747672311913824264) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 7305676347593705472022) (lf 1728691) (lf 1728691)) (lf 12885426187))) (node (node (node (lf 352267) (lf 1144037459983581280) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 1008911876761583680) (lf 7449468971) (lf 7449468971)) (node (lf 14295916741) (lf 7010456379322219577356) (lf 14295916741) (lf 14295916741)) (node (lf 3326235) (lf 882806692772347936) (lf 3326235) (lf 3326235))) (node (node (lf 14027202705) (lf 119853881704476) (lf 14027202705) (lf 14027202705)) (node (lf 105015911211163) (lf 720650715021967368) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025113761) (lf 7305586274501646270484) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342667) (lf 891803992664358950) (lf 3342667) (lf 3342667))) (node (node (lf 1302559) (lf 105565599039546) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 7305586267904576503816) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129856929871) (lf 855765300040679444) (lf 62129856929871) (lf 62129856929871)) (node (lf 3539315) (lf 8191291221909447508030) (lf 3539315) (lf 3539315))) (node (node (lf 1368103) (lf 15301689444) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 792708308187611144) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114800375) (lf 7231979443291280621590) (lf 17114800375) (lf 17114800375)) (lf 15436144742))))))
set_option maxRecDepth 524288 in
private def p32076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf404942038f021e4c34c869f0d6a07b41018553054d18e600886390d4104e60cb8138a23b065c06a4fd7810e3f5a7f1c04b1fc5418614985a8816f02dc2d89060a237094c06e9064a233018410146698cd202da88bc0ff0846035288ac0ff2227109406a46ef8dde025a460c8c1062a2332888c2b101a9443e2d88442a21b1bac32647778eee442e37186e10685199605b86f90cc90f561b083d4a0f341e405b510984f6419a883c0ff22091be63c986f8a20b021c14380d487c302241f0466380ba02dc33187910c9a01cc002906885770aec06a510381f607021f2c08907c94406034828901a943fe19e88d0a1fb10cc27550fb81e2102287cc033012d43de07184150c6d43ce206805d06c243ca87ac05d21e70eec1d250f181c6106c29a8636a1df1c1c22150ed81e2171a336c66d016d43ae05b86630f22193403943d58ade0f52874c4ef1fd1439e328870a8c6f0ef402e8636928b198c05b493f927e251418c893aa0c341841545069a0d2080a872c0530241438e19e82a8a10b13bc2235079a10a0812319c011016e41e431946ad8e661ab2870c10921b5437e14685a8a1bb034c22f50db80ce069409d46e98f021ba2377c6ef016d436633280b6a0f70b9c05b907b02a93fa605b84471fd2198a86bc28d0b7d43568628342a1a7194432d423985ce08e2868c469097e129a867c19f05160cd2866c07f047140fe2f1903ea1970c4c19f47998f4e1b263cc86c8a1931c3c36a8660a18f1ab4399865ea137020c0788269213543163c386da8c7718ec38750c393b6047c45c46398e6618e2305c60b0f2f18543c287990f2d40fe2f5860a8e4f1e6439347878f121e1a335c66b016d400639187410f551c4e3cc87128d4b1a9480082a48d8f0cfc81f86c6a18317d4261861ea17f067c19c50bd85920c6417550bb81de420285cc4cb12a142de21380d48c7f03b431f505f817a030c82f50b580ce068c09c50b3869a03d40df50b18f221a92857c33b055142b60e88537040d42ae3c0869e8ca31e0432850a98f4a1b1a853c0fd0a02071a852c6a721120a9a831c0470e5d19663c986589fb3418c15347798ba618547ec8778a1471e8c30f50a18bc6413284fcfcf0e8942760ed851ea137013c04f50998f261a9a842d0850d3d42560309094a10706040b880b7012a1bbe33187910cad1a6e06e8253054d18fe0418045013d18ee05b863f0cd918c634d86a10c6218ec32686f12105199e33380b68c6f02dc33186670c6218dc32686ef2107420c03950978f021bba84ac1d10405424e0d1909180ce04fa847c0d5004604ea846c093054a422e32c90898f261ad2843c08908420352842c7810ccd1aee31d86baa107001c1d250818106417a33ec76b0cf9400e80182a4a0ff0a5419c5073a0e61a6a83ec7910d3519e63c986788dd71e44375507b8cf241e63c98664a0ef19f43b586fa82d302140b45075821204e2839c7910c993fde0448ff6a0e318ec350506f8a1241b62b8864b8c961d72835c7a70ebf1e643af50698d4202dc31d866a82db02140b6506783a208020b6c11102d941961529063816e418635987910cc5417e026809ea0bb02f405f83388ee7120c09346458c8a1dca82dc5f320b31e8c30e4333810a05b2198c333019e0cc2362c5910c55192632486c4a0af077c0f085e0a0ab410c2784e179c2e37542998e14a0a717fc828c2e10c25413e0d884f2a09b1e8c7ee504b86ea1022824c5ed0aba18227eec5eb0c3d190632087971fb9411e07e81c4a08b179c232847a891b17e41d1848ca073185427a90390f2d1e8e3d1864b8c961e563ca8614a08740cc39c504183b200ba81fc64b0dad191e39f86470dbe0d0281ec5f70c3d40ee0db83408e2b1b5c35fc7a50d7d190e38a86430f371e6c30a50398f321ce281bc1b3206b0d0436c90338c821e5c30a5031886a16fa306c5e30c1940be09a82da8ef71dec2e946838d0640b63c48714a05717fc31546738c8e19ca814c72d0e821b3a392c7a50e49409e32186c305b5409624690238e221c763d2871ca043407c2f042b385860acc06a501f805200ac28b501d83ca0a4c121501b8bfa406609a848ea02f0a441205015851e090a230c3890801115e22b80c108c1404e2fb831505b140462f3846508f1403e00b802b0725098e0eb8263048140360868120a0170224214836b07c940260848120a00f001400082750406401615390038d3640063c886b29fff02f406084e29ffb030406881c0875301ac1d44ffb818e033401741db8c2a1d243c4879a83b307640ed85e09ff301ac21483a89fef10ac1f24ff58bfe13827f9c5bf0b8e0a347f8c43301a93fbe0cd84e28e5f03d403bc06500ed07263c8872e8387072405e81c29fdb13fc7f5c42508bd3fa63c887069fcf0a342d34fe181120d947f044e588460eae03583630755138627280d109c13f96032842307553f8e03280f900ed3f861fc842107b93f7e30a833f0f2e1e6436c4fdd8bc618527edc6150e4a3f663d287949faf0a4c12247478f321d1a12ac2551fab185435787750f393f4e1e684a89fa315147e04fcf8f4a1e8a7e6c5e30bde18327e5c11902cd3f262f185f10c193f1e236846f005d3f1615185ba9f870b2418782e89f830774147820c9f7f12fc23484a49f7b10dc1e346098bc618227ddc439087a2af21e3c3a3078d) (ReplayFast.packedGroup 6 0x47f62f391fb8c8611ea8fcc51d0e921d821cdc64308f90e461c8801b073547de07980a2a3eb01441fe8365072547ce2ea8526928b25141fa51df8c821e148ef51f188d612128f7c31305d915d63ca875d0ae947b615f85c08aef1df43b18576a3d7176c293852500ae0d9c1c951e983e600ba8f3c3890a5547962be8574a3c71ce427851e18a2200ba8efc5eb0c1947760db84f8a3b71444287802ea3b310d427c51d788d612ca15dc5d709650abe15782baa3ab115428151d38b320352862d0c5068147460d48502a39f0a8c12b51cd86ea10028e5c469095147261868340a38f1a2430a51c5a0620fca8e1c7010e55470614991bf83ae090a8d9c08100fe46ca8dec7970c1946ee03e807b237306cc0bc51b78e521e1c30651b5884a115406a51b38a1215da85fc29105fe42fa8d8c0610de2425c8388667001244628d7c08108321d028d6c08301de035231ec7530c79390e02880a09b570f841f28365081136a66d48189235936a66d58da90322390a6d5c18f0316064c6d5516b81fa45aa8d6c18d0316380a8d5c0e501b2038c66151a986c20ef4886c3a5221a01ca8ccc1952331469e0cd80fd222546966f683bd1bd1468e0ba8092a34300e4071919f878601ca8cec277067a19ac369831c992f46745d980d9192d467607080db1685011602280a0a3370a342de84270b4546662568fcaa32f030405f85a4a32b16b4298858aa32717840ec802f0a1e07f28c8c10b231f06540b2518d82ca05a408c84b2a14b09340e790a4a317034c22d5189802e04f28c3c199038d461625084e2a30710942744fad9f5a104420d8f989f5b3eb42078f9a8a7714ec2a085e0a2cb06348b2518185160b128bfc36f06da17828bec26b217541ee03f827d20f545ee8399118a2f30da41c9517788460ec28bac5970c5145ce2088740a2e30664197511d80ce44728b7c0cf037d45b60698458a2d713fc0e25169834e0cba8b3c199037d0c8e19180d4a22b0a2c0d391149fe3069c7f8516588361e7a897c1a300ce44ba8b1c13b22c300ac1d4515f86d20e5a8aec42f0761456e13a85330b5e162a7f8c2991fe1456621783aea2af0d8c8aac42f0751454e2119146a2a30fbc04a514f817e02f4197514d88460ea28a5c42308b145268548794a28f0d8c1d45145805a0e528a1c04501da01da802c2750a6616bc8029118a1df1d048775141805207f289fc627227b0ce41828336a237446c197513b826a080289cc62709d544de0ec81fca26b1944039511b853218a288bc0d3065d43e614c90f788620352852c273214a08ea87ac62705320cda878c1db0a41438e07983ff01451186026812b0242027c053802901e611840fe46a580fe09340e786a4a15b1b841a0436986d20d9c2f0508d831a1d02842c1eb0d321aa2841c73f09e141e613a87a581ba00f412987a4a0d303f422c49458e061dfa350c0610d411a9613986a48f4b01ec84647a180f6446a377c07b0ddd1e7e03090688f3b018483c479381b6420a3c8c08121ed1e2613a90f08c63018c318423980fe08e23c0c41121091dee13b90e287ab02041ea477580c642b23b7c06b222d1db620790f48ed701ec87c407380ba01ca290c5e50a41055603e815484030184100409780f6025a11dc07f0475055e03e815682b701f40ad43a580c60e92049c07b0125056603e8158840f0184103420580c208121e8c08107a10f4e04083d2812b01ec04a409980f6026223ec5e708f911ee2f3847a847b01fc11e460f8bc6183a23cc5e708f114762f2851c8a3f179428f47678f121dea390c7890e411b0e3c486c28ce31e2433847498f121d2231ac7810c691d5e3c087568d331e0434c47418f22251237bc7910ecd1b8e3c886f68dc31b8c37046d18dc61b42358c6e30d611a2637186888ceb1b8c33a473f8e821cfa396c7410e591c8e3a087228e331d0438c47038e821c0a37ac7410de91a1e3a086868ec71dd43b147538eea1d4a380c7750e011bce3ba86f28e971dd43a5475d8f4a1d723a7c7a50e9d1b5636a876e8eb71b543ad47358daa1cd2387c6d50e1d1cce399876c8eb31ccc3ac47318ed61cc2348c76b0d211b9e3c986e68d2f1e4c34b46158f4218523bfc79f0c291df63ce86148ba71dfc2e9463d8efa174a008c63d002118d631a8010a2670b9c0c5827d063944260309108a25b060489650b3833242ca80ec087203940560439014a02f021c80b500d80a64032131c08704c53fb607e8fec87bb02241ee40a78106029a051c08301453f460348fd087bf02241ef43e381120f8a106c0690419092604382488483021c1204243810e090a122c0870489091e04382468143020c050409f8106027a052c083014904ee033813a9f9702147e54167810a059a0b2c08502c905ae042816a875b01ac1d643af80d60eba7fcc36b1ff144c6025872e9f8301a47e0512f853242da352c6a5047541d60339074a25b01f4082816f02a91abe084813d80ce04f2353c7750d5d04e603381388407018435482030d4d44ae895817102de315a895cc9702e634d2894c27701ce0cf4152413f80ce065c09f5089a1121a9a893c309037d44967ed8fbea24714040e151218a02117a88fc19b09fa07021d8c06b0761419e27e819b09d1400e27e81c28da71ccc36946ff8daa1bfa33bc7910ced1a86833823520051a7e03d80dd04a6)) (q (ReplayFast.packedGroup 6 0x8c00a8085092a048c3e78465023e04d493b8ced1a0212f425184b70fa11ede3e3926d0f6e1f0411a8087026a37723dbc7c724da1edc0a88085010631f40488023002a021c24a812324e214044178863046a04d46d2482f8112020c20247b78f8e49b43db8867046a022404288711c4a12dc25c882f10d11ede18c84950f6e0224042927d096e12e4436882f897a118c93b47b7861a20bc8d485ff0f6e13f4316486785920314061808705d21b2c8168f15067249f424a88671047047c822477984b211ec63f87c7018e031406180870fae1f0c3bc927f111e208c439927d067222442d292831115208e3eb87c305920544940888a8ef3219404891490106021c658425988f60b2463f882304b2222c3eb82351c4a21cc58c81510f85096663f88230fae1f1c12c888b111e21f406380b908be021c58d843d10bd11762fd850b0ef1096663f882304b211ec435845d0fad1b1630186c488bb47b463c87170ec6222c2bc823508ba37842b94c7998f20224041847906ea101a63cc089010a118c23384b910e511762f382c90632499212ccc7f10461f5c63c80c701721174445886510d638fc11a8e3904b202443e14e3f98fe222c63f87d70f8e08d48f68083010e16f471f8f1984a632c271fc0871e1931e63e38c7f10461f5c43e8c791d8a223a71cc5e71fa9378628588910b22221a63cc865010e10ec4458b1b846a3c6243fc5070bca1de2411c7c7104612f443a886f104121d60448085096d208e3e3847b104621be2ff861290471f1c93680c7018a030c19c84e9104520be0628025041a209e30086129047021c0428e3f1e9e0b9c09a8de09043208443784c310e9208625f84cb10fd1ede0118015024231e2396c0c70186022404285d70bfe13a425d447b8f8e0224042882f104e1cb44118e25104211ec25e84b688f7179c3bf871908ca22340d4847b023a1edc0b792708e5b1cb43db488da08613ca321c64320891cb60a888270942031c061808509c6434425f872d16361dfa417c7c90f8e22343db8151105e1f22446c7b7018e030c0448023002a02144118e2524fa12dc92e8123111920be0438085105e38e2941c3191e413b1615f85c69c5305448684e2389c618ba63fc5e318f740cc3c28fcc8fbb34b468a8171189d1f1e3ee83090f8d31e663d8c7f05ce31e2686c1f904dd3186011801502411f7663087dc9923106463bc58f0e6619aa630c35318c120be11a882e98c349b463087b718ee08d43e04c7780460054090808718ee04d467a4c77817200540438c77026a36c263bc141028e01dc5ba4c6180460054090926d0106021463d8c911a1a388c630814118ed32460118015024231ec11a8c910112021425c84b71c4a118c25e886924ee20ba648c023002a048463d82351921388e127825102ea38a410d8e229a1b020c0428c43049e0944689821b1a1931e6041808518f231fa65ec251049a32f2650cca1049e3b12940c235163149fe0448083089e1012446cc7b046a223293ec089010a135425b488d818a030c044808510e212dc26a8339111a31fa63dc08718f649f40b881731a5149f663d8083010e312c0b78c8a992332443e0527b879a129293cc46708f5389604480851c491fb63da811f0fd940be2fe902ea4ef17f409a811f091e408c23d5275804600540915149846a222a712c46b097131e663c82d519da368c0ba8c609a1f09bc3eb4c79810602147128d0f02ea31e258cc087010a0bbc58c9148a4e708d4177857324d31d8c3664e278efa1d2c28e4c7b8106021c0428c7b1c4e05d4688488d905e0c6444651a990ea0c644115027806634be20a91a88c97192c2b94c9182a221c263fc083010a324463f478f8be21e3a648d2691a5e05cc64846c98d921b02716d0270f5131fe63f8e2ca4e3020c0428e2b18fa05d468a478f85b61834324878ea4df117c202526d8046030c09d4c8582ea05bc642526b88ce47ea68bc64308f131fe68b817518fd49a60b7817118a1499e02880a2a0b7160c82d5265846a1e5485482e8a4c7078c0f285e0a4c33efc25f87270e7213ca92fc07f04e619aa92ec4fd09d1496e04084170e81496614081930ccd495e06e80e7166549562f9861ca4a703ec928c19901a9493e25a8fe0a49b03ec925c19b01a9492621883aea48f0a1c12e924583ae0902921c04900ed49062b1855f154d2a862ac855d0aaa2a82290c5090a4148fe02b915ea47b0fac1f48c52a477178c3cbc7971f9148e61518fdea46f19143c545cda18a3f22008c6ff00210b7e07e80ef18b10b5e16b85cd05bd48d613a82791aa548ce12690cca46315bc852522f89460f42915c24f245548b60298126a457024c86390cca453151410652278b5a2a9a912c67d0cba0252911c189020e055290bc03d242d439e87384428b1b15bc2c65221810e0a4406a521f971215bc5c0521d80ae00ba90dc1cf04a24332844c273054a4224866423b84e6073c126823aa433107429883a4a42f0fac1298097242b422c15352138b620aa2908c19d241f044409d51ff885247fa906c19f05fe0a44197520b85fe405a2e5c72d0f561cac3b1857d0ae2172c30d520981e2028a790c2350afa3c82903cfcf0c35147e283851e8e9f1d3c3a2520589864304279873f0f5504ae0858164824b04ac00b8124a40715f430e52018bb614928ffc36b0761) (ReplayFast.packedGroup 6 0x4b26964887b00d601942808067259b2d849638cfea597032400e8166a59321ec035806719fe01945b0929b258f051469952b9803a004c09052ab83a21e7a951c27b2435425613d9094a53301ac751928f80ce01ac0a28e149f170c1c0b24c258d2e1ad21d0c275039a094c37780970742196c855911890370cbc60a4551a556154403580651036309427d8c2f187e0ed443d8c26984b154440d8f8b184a4a3c1d9806510f630a2947c55110363e2c61280651879309603283b9076a21ec6124f8b903615440358065185a3e2c1df887b18413e2e40d806500d630c240dd2ab10360edc1e183c100d63e2c27d8fa69f1701ac0338fa11c2213f4947481b8aa2206c9554e0b878a3e3243dc4832545206e00e80130ee601ac033881b07763e2c70384fd2565206e40d8f931c1213f40a28e96903713ec2808e0b028a3a622a8c06b00ca206c5b085511b1a21de1e28d908aa3206c963806b1b1e033406480bb1b2213ec318887b08be15742a8887690374b1c06680bb10360eec1de8d9b1b3e13ec22f92b9253221da40dc06516ce4aac03284fb10362d92963c4ed25554b161da8c24a5871cec338814ca583143429352bf80fa1e4a95ec6f90d394aee94d8e92a5334a6494d8d38a57303340648551a52613a22a6c5510baa153295bcdf1028a39fa95ad2b51c6205cc64a52b582ea05bc64152b3828a3a4a958c06b00ce4a5e94b8db8a55f073494152ab8c62127a949c60325254a7633283d08bd717ac8de529586c20f42428c82516a22cb40b88b4e904b20945998173171520960ba816f166120760358065180e0ee4607481b80d601945b483b916c118c640d929d103a206c06488510176071c412929501ca0334064806b00d2019c6df8dc11b7236bc274840f0a6a18c488692ab22314436007800522194aae14182811b86189c6db481d9036032442880bb038e019c032881d252a2dba40ec135103a206e06488510176071c41292ab254a4ab409a881aa55b01ac0338065170e0ee45bf52ab80d6019c1e283bb1c2a051475152a580d601945dc83b917614696232848c9bf3019c03292a490a337e4170882500ca184c8d2885125530eec1dc8c3e9bf3207409a806720a20b846fc91a5819a03242ff84e8904b0334064882509d24692952d2a1254a2d6c0338065254f05045bc52a580ce4a840328baaa54700740098126a5434a840a2814719f14a8669681431b694a7e5c1814116c94a360a18df6a34b4a3400e8013253646940908fb8a34b4a7c17091a4a53f01ac0a28eb11d420ef494ec13510394a36033929b251a37e40a28e86a537032405d81c0a51b019460651a580d6019c70f8e131b7e0ef494a4fb980ce0194785cb85176e05045b34efd9f723c2477e85311e153ee67dc8fa70a663ea27dcc5350a6e3ee242dd2070e6d21460358f58909b420c3d5433f867e212e37087ac904b4a6c8d285ff20a2206c41281b70bfe033405d806b00ce019442d813517062dfc22f83a3252621da412c5ff20a24a6c40d91a5104a2134035806700ca211c09a928c904b17fc828929b10364a24949884b10a2033405d8067108e117c09a85611c39206e41281b710354a6e8d280c9017617fc82881c7019a01ac0348065174a2ee45da8bb10a6a4a6c415929308bd4a6e2ff80c9017641440e391a500ca019c09a8b6ea50b4a1480d529980d601a40338145028e33cc67f85351a0d4a5642d81b7108d46968d28498a52305140a38d02a34b032405d85ff20a2071c066806b00ce4a4422f9293252a469443b884d105606dc09a8dc1077a36e28d2d295019a02ec22c845f00d6019c8d292990746385294cd295019202ec0e3814500d60e8c75151a5819202ec0e3806b077a0f0c8d281451d26120c94bc1431a6546961e183bd0aae01ac03480671c2636e470b8e070b7a189c1c491a51c020cf44255295819202ec0e3806b00d2019c42d8847103a21740db81351b5e370429a8db8a52701ac03485910aa14a4606480bb038e019c949929110b6211c40e81b7026a36f2949c0671c3a05147565291819202ec0e3806b00ce0ef4708928f828a3a7a946c3a316fd4a2e247902308f14a260358069250f14342a752858e3a1cda941c2750f3d4a063189118a4e31c541a05265839a49761419118a4771104915d1350e1547e621883b0a353034406081c6a2f7030405f86270b5145261b283dca11f04140b981569feb128c0ad4fd584e648aa7a7c05f032219aa796c3730bc1081e13d82069e37045409d4f15871e014c2954e3fa05a1b6a71cc1bd08a2140a6f0c42d06e60f7a395c7630e5532c66d5840498f305449394b1b916a047c4eb47b18f62047c3f44b1980ce423a43ec7850e8e1472436c59110d7180c31448698bda1822433c37b10c7142428e484583324882420c50d0a4920f62ab85070a3a0fc4381874c90770244410c77d0e020fda40cc50923f215c23e8c4c109491f3e2bd850b0ae11f0618a83408f73014405347b78612096227ad17b00e511ee25e84f484b3096423d884324762062396cf1b1996093c796447b84b21f1c23d8613018e031430085ff0e5a3fd441f8845104221042d485831ed11de638e848e88f7206493680890046005404287b9092a20ec0918465023e04d493b8ced1a0212f425184b710790966936847b04b21de43db87af0112))) (q (q (ReplayFast.packedGroup 6 0x17fc8ba526193de498445f530f83662232877c0eb21dd49860d99260a61b113c6d5530b885a170a295c1d70a553e2e1bd9010955b3e2c5565309886a170a983c5e70c854c1622785c6a607075c293504b8bce1dfc9728719086a412c23c53018bc6179c4ef52ff8b02495297ec50325f706540df52f9832a035281fd0330f0a40fa3f1c05b0fc54bde0fc852c90af016c42b52f5836610f497252f3836605da978c2930b814bbe0ee828f04914bb62ff862c8253042c09451f3a3e618b2975c19503894ba615b85c68f331e6430e52e78bca15de2848576a5c306cc8e3523b83664b9283dc0e524753f560c5907a82ab15540aa4cbd81ba3f52650ccbd194120f61bc883ca42703ac909525980c249628cac41d23294a062ee92809fd310d47f452bb807a4aea43dc3bd10f53fd60c68ff4a4831554920515181be4542929c28b24a549de2329276847309f411c478181d21e023bdc0e70ef50f5620a83d48eeb09fc3ba47b1881a1ec2273c1a109cd4b6e0d092e0a58b00ec962507f834641fa92bc0e324ad48a614b9228a5b30c5481e50f5834e43d296ac0f3014145ae0cd916a8ed703643b542638522098a965c24305260a1c2e252b987c20f7c235836509094ac611085c4a55b14dc83b52a588660a4c06a51c7a38e05e294dc02d04194a66309854b0a9210bc8a382110a5146de8db8fbea51f1804828528186060c1c80e525d81de027a8d1c5dd0a9d44a607980a4a21b09348945077a21a4a02103c1d1040d40561be852095cf15842ad856515cd3fa61dd8e0a95573e2c555857b15613e2e2c0857d15492aa628685489543154c2b0855f15512a7e5518aa1153d35060e6828104010116076804495fb11ac25a487d834204aa40ec5e106d21ffe28a802e8f630d7c1f483d08f27077480a4381832e03bc0df404380860efc28d838089cf10ac25784e68c63044485a45d383460cda2d0c1d50419167e2cf80d30b4115466ae8b5b043a3502244c27701d616cc7f4426580a2027a0e9c07d020e062431941558bda141c43e8608819714dc92e405b8c624ac4033806500b60edc94c405b83a64a6c03380650c624ac42a880cd019602ec034805b003e12245b98b6f04ca2df42e98b8308b24ae41f383f9165e2e0401d8175082a0d8496286570cee1b8c1e884a125962db408281810f26055413d82e504922dd22e9c6312559122603383bb077a38741de806725b612220e9c631256215443ff81d3077a14040338489828e37020e9c7ff09f6140403380650c624ac42a88b6f170a4b5424492d903a62cba244c41b00ce019405d8013257202847c58b7d07ce0fec5b6835d170204140b784a307a241dc0ab41d380ce019431887ff2562140427d8b8525aa2dbc27685510192007401d80db02ea2e1c1da8b7d03a6092c18391a30f62059432b847f16da19dc927908f090f128c5c041d380ca18c4033806916e64ac429a841b103a032c05d81d316e20734957879f16ee0a0c1a882c50b7a2e220e9c0650c62019c0348b73256214d420d8afd103a016c10d8b7704ea4a0c24484870cd21e7416581d30ba61a4432481b9067a0b6a3ffc06700ca18c43ff92ad17054a3632d869903d90996065806700ca007c03f807b00fa2dd45978b6d04ca0be412047ffa56218c403383bb077a3872318d2b1251e0edc1dd83bd0ffe3e549588631251e4ac41de83b70ffe13ec946528fa5624a3c318c631093d4a3e3ff92b100ca4a3c27d848b184e0ed461f4fb988ce11e23ffd2a5103a4ac42a892e902861ffc975811d1f714a2625a83e49f73127c9738065176a13ec2458fb88fff008400983970ffe4a24308849c8fff01a403292ed0ffe14d45ed92db17494bb60328c3d25b62ee2975c4950c63122c31852e982821542952c55102824ba495883bb25364a92974d2b10776019495284fd09164aa2973c35305c54b9682184f8a5c713ec8c252e1895e059a131c2f304c54b7e0738bfea5b301f403d807f0192019400e92d916622ce417c8164a5b301f404080bb00ca004c7c580a107f62e6a92fd0cd0d5a497a946c48b1f2d37e61a184f916f31cfc36f481d8aa204746fc80652562019c40e8b7907764b6c946481d80ca15440a1811d1bf24b6c40e8c0aa57302ec00983ff01414ac62a892b925624b6c0a1806b00ce4b6296ec2a306854b6e280929a9c17382c1e083c31f454b5e10d8526a563154496b811d25624ae296cce11078a38527c5c0c9017600740098f8b013d4b5e95c81470aa14b160ba80db01294ae6032806b0aa2019c5bf8c0702822ec406480bb06a606fa900c38924021212947c87b18520ecc61e4551a51e01ac032855125722d82959c27525ad21ee1dc92c48aa3154443d928f09164aca96bc27b17c54ace033806516fa4a661da8b86a51f4acc1e192d725b24a3c2809298a51f4acc1e192d700d64a3c94d8ea2a51f4acc1e192d7251d4b6695983c307824b5c0358fa2a577094c04b52b3a5ae21ec03592b31c17382c7c452b380d621ec96b80671c0e4acc0a292baa56701ac43d92d700ce381c28092b2a5af0ef41db855110f6019c964c48b1c1921ee43d92c8a5ab019c032818703222dba964c06525921544033848b25a72d341de8d068c770ee45b444458c761112964c06b00ca4b2443d88779b1a21dc5b052d1839a0802967c2351f85) (ReplayFast.packedGroup 6 0x268c819878510d10d0e30585e70f361d2481987850db20d0c28f89bd0c1f280c2ab8a0a8a3f179c8198785237a3f242f689748687183c4fc8a0314164b9c0d9851f049a0d0a305c935125a24bc2aa891e87eb182c1fa88ae8c17182c1fa8089060e023c9b4885707b6478446383f90a4a176c2ee85d503f6464a463c85723c2171c84d88c7081147862968527071a4782305c3f5011e0f24305844f2726276c4f089d70a1216fc4b685790ae241ac99f460b87ea0f24182899b13b6275c4ea85e5036641bc2bc860aa7270c144cd47578eae199a86bd0d70b8d4e1e19f933ea5fb0fe486fc5bf21be171a825c1b725c91fd62fb83150986428a23cd04b0a490fd61fa87f5117e023c45c85e707921dfc3be87190ec6421445b884106ea0fe423c85cf270d1fd604787f5089e140c1fa830523d2127497e85c7096a175c2ed9377a5ae184a8f4c0fb0b8d1fd61fa83050bce0f243fa89ab134a1dfc3be87190ec642144d1884120970dd480847f5811e47a4044936907ea179c1ec83db07924ddc82589f913ea1fd43bf877d0e321d8c84289f3258218044208375071a11e4017846303b1412e0d9904b265a4812825c5e707b20f2482553778bce27ec50981b320974b943be84350ec616fc2e38579051a15c42d485cf2582426c82551e9a3be4dda81bc1fb23d1231e1c691e887eb40dc04788c727220f2445a88b9089e140c28483f49a2f179c68b48c7a06e231c9c8c3051151231e81b88b9206e231c1e4938f8bce22cc83786150af21b842e0829b271b06dc1a148c78bce240c48987951f9e231c9c5c31521814e2616080d4a6ef179c9bb43f5835216fc2e3857905360fd29c3c7030ae140de81b808ea613113c281414d8e3619d40a650378bce40dc4ff879b205a3e2c4dc5037879240dc98485e70f3640b418293819f16265a984c3c9206e0c144d05037a61240da9bdc13526eb1c6c33a8148a613179c8378579267247128e8c5df060547162f386150dc215e42e0829b06863f7c0d991c4a06f0cec2f38a0512e60c5481987a7267e15e499c9036a2230b0488851c592e20c544fd510ba6f626aa433c56310cd25162f3923b13f11ac62f381b30c1740c497245778bfe18a212bd3811fbd023e12b91b9011e21b41e489db13ae27644b685e50aaa15dc4ef45558bf617942aa860a811f023c2f383c9115a22e435888b4811f095c183808e8e0715e42df408f8792251443682e50792023c2f3886d0e06474480ac9fd1406142c3be85ff0ec618a42bc85708e07273c4e385778bfe4d64314408f8bce40cc3c28577011e3f244b94577939221a44e343f5a21615c212bc257115e095c4ed91b904ae0c1c1e489271382275c04885e520de1dfc2bc87032389095e18382570bce4d7c1e488bf112622e41fa932507be1084216930926ea22da1fac3c9117222b445a837d0bce1dfc3cd85770e061d241fa82512029095e1838257270d3cb61b88f2ca70f0f248dc8944a6eb1df43b19084a6134b042a6820f0b8947462f386b084af095c8dcd32526dd421628585830ae11ac61be877f20de1c0c2bc86b0a06f268481b89f08d6340c41f8408f8bce023c2bb4257860e0c1412b45758af247b212bc3c904ae0b942ba86b1011f0df42f3877f0f3641bc381874904fe0fd480a8091011e073c842921a8d6315d41e4935f0bce02244e8937520de15e42df854d0b82108407f83df22020dc40b084b48aeb179c1e489a1138e24b404886150efe1a2438183f3086a15d40a784b506e24dac1ef4575a37205e48e889f084af179c2bb85750c2a1dfc4e3892d0af21ac4381809104ae0fcc14d9308a70b175c25a52f1a5e2090a9a0c421268125162f3893113fe272c1be80911289471e49889cb0122471a9c1c04f01414e0614d85c0a6ff0c5481a537d92e625d4434c55510d14dee2c189a28bd717ac50953798af240c29bbc79712f94dd64e389c926e7160c837537186e6145a9b7c3df26db10849b5c42d0b7d4c2e98583dea217442c3b24d3ba64a0f7a691cd231a7605c462f530b88424c2a9b4c47302c612d29b3c42107bd4d9621a85c6a6c710dc972532da65a284a9b0c4c311194d7e1b5842907bd4b9e50192e714214d7621685a8a15b42b43d6535b93a6266c4b689d513be2784260831521414d662bc906ea13b142484e47278f0a1c9c7df53578842117a9aac077044d4c9e0d99326a6a7157c2b189baa6a317d426590a2a69f0f94210840895e70224579802ea69b06c446a534b81a20cda9a4c01b15e70d94579534780360d949a2c4852687042c0905341837e140a423c5e30bca280a1d0c0dd0741016e02d88468b9b0c542e64af382421212576cab515e6155c5765029a0520bba8f1c45308112de65bc8342819b1c9c8f140218042033286ad0d50c194cfe2fb83150c394cf6015801b024d033606683e4a6770dcc1f25339889e16fa992c37326494bc614392f0a607079498153378ab221a2999c71326654cd62b28608a66711e4998c3750a494cbe0ce811102cd4cb618a8976a6570dd4420532981fa117a993c4bf11194c961b28524a643119c99053238a1a4c72990c7950e4a3f6e26584a48fa33f6c3e8531f8be6160430d531d8c02152298dc997062a25a298cc57d0b062a9a98bce0b16c14c562be858315b14c4e2be858314111f4623387d0a623)) (q (ReplayFast.packedGroup 6 0x3f3c3f440218e421ca2009c08f002600821a1c1b309e5004e182808f002611ac25a816126d2148448c4013860a023c183846b068612d40a780132372269445c89f513fe06cc2f291c68687127c047846b096a004c182834305ea4bb44d288b913ea27fc50981b315e717949b045eb8bc617aa464c4211a75219e1c485248c170a0c3cf405b8b521712009c08f00b61254009808f004300849b683e5005a00ac00d837115e5004e02d808f08d612d400982f78bfe46da009c08f08d612d4009934726dd004e047846b096a016c17b83d902c24da4044860b0c023fe4489801307161e1e3f1881c8c170f6497e860a8e4f17943e8460b811e11ac18284b506860f249a28485009a102421a860b0bca2324433872720de48ec8854727a7221c9c18a8786919327ec4cf8971119227ca305ca051342182c18a897280274d142428013009a478c06a47278e4e22da464c3150e4d1e1e3c388c8922716542a682890b811e1e261851e868711ac1c4852d10ae4d1202dc05b205a0d0c4fc805b13da0f24836884722491a1602680f1013d182e502872713f90d0e02d93330bc6016c1e4830506861e1c83687950e4a182c34248679356412c4fd478780b61e1a3cdc0d301a244f23c3c3c9060a0d0c83688670bc61e6c3c385e307923f6c81f85631f9225a2433c5e30f2a1c94342c9e51f7e27c21a1c3070685182e83785790c150d0e930850310ce0344489405b860a016a0bbc36500aa0e5202dc1772372016c0bb808f08d612d40a783c907121214420811d135222f450583070a1643ec4fc92f30d0a1d8c8428571143215e41a1460d8a2207cc293405b82ee023c86391e9071221042f1879b0f0e016c468904911ad016e04483d90bc61dfc343879b0f0e0e24420846b090a047425a8161029e05ec045840908a6477c30683430b32016c06a51e9811e0e24420846b090a047425a85e3029e0c1c87d879b0efe1e1c34391e925e622ac82488b6a3d327cc82489b2a36f0bd431650fb889e140c85d84088c1b2a2c2f6860ca18f46e40bb41f58a2207d42934177811e0c1c2359369096a058463f8176a0d7431c04b4177829e0f24423893521f605dc290c44f20d6140a0bbc8bd140626a442389f90f361dfc97381b30e921a1c0bb8179023a094424283750a4143ee45e89a9029e24644e789f901224b82835d1e9037d079e104851503cd2466489934907bd244e060934090d3039c957485788d6119e02b80530909023e233808f13b51ac614d8555862a3f7a047c08f20da119c2aa808f13ae179480583c926da0f941b986b126b24c72358c4670aaa1ac4047936d13ae179430383c913b221a442b891290d317941e4937313c11c9e2c1908520d64952295c52b0485155618285548c174db44894555811e40b423389df011e274c1e489d50aaa21b44ec860b20da275a305c72710d11556233808f26b5147e842906b2619119e047906d08ce023c28f85ff25da4c441f2837106e60bc42f0451f88ce21b428f89ff1422281c2aa89768a3f023c816851f011e41b228fc4670a3e17fc31485790c0e21b42f383c90c15244e1f2836500420224317832b065a035422990fb0b85147e04784671232179c1e4891326b2023c23386b110da008404483c90c5e0cac19680d508a6147a489c9130d61246643683c913e2280c4f289fd0bda46da47dc5e720651f460ed886288cf023c816808f11f6119c1e489190bce241c3e888fea05b0c1c816452b8a2214aa9aec61b26f213c247dc467011e0c1c836902d11f5244e225936a91f70f2447d938f272123ee2f3890312261f4447d526188424982433c3e510ce36aa990c057072d4c362c185f30c3540b69b6902d24c3113c1f0446788ce023c930502da6da40b41f052618bce0f244f493211425471609a893ca05b140c9b683e510ce4c32358c08f2665119e04786b126660c142334945a1ae4d72233c5e720160f243cd8795205a1c94836846720de15e42df84350842113c1f28373238a4c744a29380a38b4714885486780364972358c3050bce023c1e49261266641bc3cd85790e92219c4cb86b1267226ca9bec5d90bba1522999d36d07c149862f3808f07921e54392846720db4c949b683e49fb726ac93089fa88cf279450284671fb540de2458c5aa02b1d6437848c78bce0e6a3f4c4c30c3511e61d1855d20290fd60b0832d096a05562eb862c811f05541fa808f068616642bc886d26d20f641ed808907921fa44ed89d90a1615c43b0878708f2275c81b91e088f321b44ec87e910d2277c46392ec82ab0fd404783430b3215e49b483d907b602240aa847910da26e44038977140e11941d1906d25da21bc8f0832d01aa114c8de506d9422412483687850a0a4cca8dec21b0b8d464e1d19015a02a183223cc3430af20f242f3879b0efa40b43b185710a0a11e2836c5fb1f92157480ac78b0ea614e20aac3f502aa22e41a185790792179c436906f0bce243c285906c82ab0fd4047830702a90d0e31786290bae0bd425a415590da0f64044834313fe201c503815525da0cac463c32d01aa114c3814155942205541bd89b88687179c43683c90686181c2ff862910af15e430547038582171a305d06f20290d0e182886d07920d0c227886d0792147e2f390330f0a147c501870320dd147e7e4937c8687179c1a189a91342) (q (ReplayFast.packedGroup 6 0x93c8e14d5783520c1418483590a0602fc20284b9278e189c2e1824512ee355c4a681751149355e0a08d571ade15bc6bb4d0183520c141ac80bd017e05a4a138338929b340c6808cf719ea34241f585b1049e2532a3ac141189d51ce6f28ddd28e309cc15448d7920a06dc46b48e591ca158448a546f91d2238c26088e0a8db03d40e3546ba12204f405e9469802e01da8d8c53324ca1a8c3ad8568950b46c41d2800b001e1e7a486c90d150a06c446f490d836e06bc486546786ca4e4aa32c4d50969518e2068442a8c3015c0fe414d829a11f2a2fc0f5038118f631e8538a8bb012c03b4ca580ae500a117c22f04a23292a2dc5370a663d6a716c5f71c5a40f2887c0eb221d43ae02e90eaa8b30fa4021511381f201940d39112a8af021c14780d4a8ab04140c08156a8a703e427d93eaa8a3051c0a28cf69cef39dc739848b1b654de61869378a89f07f4113544d81c601caa25c1e9045151260a181471b7d511e2fa8e2d218151160f482268ef31de47e65237876e3e52304d2370c11510e2458eeaa883050c0a08bb8a8030b2418782d8a4c349846d54639839a18e46a0521384f2484a95dc4bd2801467606e92ba8743018c1d0420384ea080a648c08119211a860c2919c846f08dc35052998c024a62a1fc46523f7179c08f91fa8247403c091543d8bfe18a414c92eca87707e49605439808e01daa1bc6030b3a18aaa1ad3b50d8950ce02a8392a863136c281542f81fa42daa16c1bd285143168628608a3a7165c8e9542b851a4932a14c329064e0352a13c4d50a0550960418089080d508e04280890971508614c85c0a83f175c2ec811aa83b0e349b5541b8a1e0e1c29254198a5a149c2878392a04f0364813541781724fb2a0ac14702822ddaa09c38f26d54a9e06184e89e33150c2f04f0f8b2a0922093c055024d3c3628885269d9310dc3d14baba5422eac9538b5a9d7f0e242044ca5994a3b241278ebe9d733c3478c8eb89d774fbc2e24ca199423c3c65982531d75500e044940292730c541898938a8230c3c4be540f8bae41b2a06c2870489502e27484b6a75302f49d45409a7de1702a03c0570a49454601f9150a80b075c123540386ca00baa00c4171f594fd69fa8934a78f02f49e353ff853216a2532ca6512c54ff61898340a7f745dc8fc85c4a7f34e4c25c53ed8b8e4fb42e04a1b8626286a9fbc1150bc10cd605f80bd06694fd64c982351421299657c823514c94fce7d392a91f694fc61dc83c5180d438e02890e2a7df02fc06085a8a7db109c22c53eb884a11629f4c4250b894f9e14b820ca7cb06dc9f1c43709f14c0e981824894a3051c73e4a2794a20c645134ac5956a10dc56253e18d861ea24e6c10d021e17824bfc967063225fa191c9cd086e26ea190c32106454f7e23883de87af10146d583d71fed1f461bd87d0804317f423483cd0996406401084a4a7bb04d451153db817e02f419b53d986c60eb29ebca150ac226f29eac5090ae14f4e115924304494f462ab8af0a033132c80c538985160cda8dac86d0d8a4e2419591b4a71321b42c886c509b217141959388a03311a480c53c386fa4f0a9e7c4cb08d24eea9e6c5f7062a15f4151833ea797212c30e53c9862a42b499f53c7818213aa9e2c31524714f0e1bd8a90a7830cac2cc862a9fa7114422480d48e571cac7e9488d8bca22329dfc5b31fb14e062ed846d20d91ffe28987fe8a2b14549c053bd870612129ddc5f5026a4b64800d001091d1de63bc8782a773432422053b58b2221b42e091150b7d497e139925ea38703ac2d882791fb131ee2f28c7a951f0df41bd8a8e894f11a49da84a687e3470c1f85387862a15f49c353998f4e1c4c8224abf89962afa98ad2ed276e138a570d31527322b8237ac6f50e99216e42d84f2a75f17948195391887a40cc39c87710b6a15e49c885768eef40cc44686d9275d16ee3bb85baa76f40ac21992eca76b008424753b38e5615c287bc06b21ed11d60168474a76340cc36c81b7111a4ebe25e91c925d91dfe1e683f08e471c8c3bf53ada2fe0ec284ec5e521394eae1498242a753034422c52998a1a4a629d3c11502794e9694284f0a6bb1ce43d3935ca74710ac1f0503f8bc640fa8e6c3c923994d762fa84c326b94e76960939d0c254e8625e830d25d94e7e2be933ea73b015c286839306c608442a7539b8af616de15185b6a73315ec56d5397818213a29cad325272710ac1ef5391897a13c29c7c5790c511e5e3cb8976a70308242a751e383ae478a9bcc4bd0c594dce1bb9010a6df00640168392a6db012c113536b83f614b2937c083011202e4063926ea6b7119468b5359875215329a7ca11139e0f344f650d1887610f44d640cda1a212fc066534987c24d1e215842d0aed4d06285857b0ae54cce2b2855b14154c762a785490416169297ec4c3097e27ba2e5c3cd0b954bce507856513714b9e2198feea5c30b34167802ea3d34d3c20351e3850e090a8e3c4330c5546e606984e2a36f1e543928fd2a24b0e24885c36507bd43ee16685110bc1431e1088612a10710dc82547a38efe130c841461b8f46186a842c3cd0a3d0cfe19f861ca0db153c2a5904988620ea22e5c4690996172c252502d871221027edc5db0a953efe28685289233130c98f481d805e0b3440e47298986413a290c36507c5023e3ca85f30b02) (ReplayFast.packedGroup 6 0x50a43164d0186f21472676c6c30e4233ae16d85d10921212e42587c0998f324c7808f9d0a6e3eca649cc931df214c47814c938a6a14cc7cf4c81990205cc0b78c92990332040ba8e2e98e731cc62a4c7d9a3205c46984c739a6605c468d4b83991e05bc63e4aa782e638aa470cd3918ba05c4690477982ea05cc71a46b9807a094c946919c8d1b06e434886b8816f120c05b463b80520482305c0270729121e1fc8aa6848327340904233820e055a118d263048102de31d80db016e182c0a08779046213ec3d281a9067613b45c18bab046606141a28b7a846700ec06d81b90d1a19e432c809507ce0fac5c0842b22921284257908f16d908c623f863b01b602dc305803b09da0cec0a08779035201ec281915304622e145bf8bab030e018c20d81b90d1a1a2c33c865903921d04049823316da121c4708b7518e62dec13b83510f4131ce0cf82ff2319238613e824f16f60d2c3d04487830e3f841a884a1282a134413b824f0c2e2dec85f8b7484672e140a79455249e121a118c1a90a06454c23f863b01b602dc305803b09da0cec3bc807b2422493c118818103721a3434586790cb25154896809501262384474806304661d025a7c4a3181923a661784a3185523861e58c37083630aa119c24b05ca09c411988e117de128c5f648e184821a3e014813c8463036c05b92110c761de401d860b00f60cec2768b9f17322e6c0c3806306c206e4347868d0d16196492d809304e2092c6a18635039608c45c8830504811de60a3863b81b602dc3058cc7092a1de431d81a90a06455c3d28c72918b366c1dd8d908c77036c05b860b0352331c24a87790a06455c31d47798352140c25e833b09da239c3bc8b6511c22d3409a88c491c3455c5b0840f01b6484486d8b4f020206040dc868d0d2a19e43878157088212841f383eb16c610ac8a4477981b613b401981451a0217bc0d48185214223a4a1388e108d21de2663c4fb198e06040c38ced2422347a663c0db016e182c6638ceb00660cec2768d01837244d43474ceb89f62d9c23f915316c2122c5a69211169e2bf49278d2311c1331e06d80b719d6484427d8d011a2634041de921122a6331c6834d01a422454c68a4ceba2a6036c05b860b067613b4675818103721a2c0e48d0509f62bf46c784951fc2362c20b8d009a0b0cec06d860b09da02dc675818103721a3433c8d4925a6041c0ab84a11fc213ec6824d498676036c30584ed016e33ac0c081b90d1a19e427d8afd1fc234140ab8d43820204f2682cd05077a2d9c691c4a316c534166cf84a31b2d3406251890123be1342675d15319d533b60c381831a09331e6cf848b1b2132ae25081668c17331c06d80b70c1632ac241915319da48440ba8d011a2b31c45b04d019a02344e5a6848b16cd34061de8cf7828a341a676c17102ea33ae5a78d1b077a3482663c4fb0c15330e140874099571254653cc7f137931d605e80d108b52a9e210910a8c17036c05b8495090631fc305463b96c218ec5b2460b82ea06a4281915702e2036c03d8305137a2a9c0d0921102d2128425781ab0c1631cc1a8834516c22d945b18b5916ba018c207836107d609dc94e4c73828a4a441dd8cfe98e3051467f4c6f82ca319e00b8d00954f346c68e83bb169d0bae16482ea8c17182c9088d14922b06840b247a5834a42423d0d451282a2d62349cced028a2d3a305c1a9175502dea3581a928ba03e407684830a06455c07b833b09da1a4c10c821f19ee4ac42a68aa7016e1e8430581831bda37ac6f48dd10a6a0ee4913460b80f61e946b18d3f1aca352c6b0840f039a14d430547a582ea05040dc8ded1bd2371c6e8868f0a6a42ac93247a19bde05046b340b78f4a24540308275016e319c3d08d9298cf05d40a090791b9d1e866ce8d49081e1e8205bc27500c201ec633841d016e1e846e581411a89319e13a806118ce05d40a090791b91319e6a18d8d08261e8248ac91518ce353c0a08dd498cf09e403d8063083a1e8405b8eb6922b37640a08d52816f09e405b47a58a9a02cc0c18c6f0f4a484c2d886bd122a1c3c63384470772375a48ac54d19fe385c0ba89148f4b060c0588dcb0f4a340a637c1830162373c68487a582ea1e92633c5370b6206ac48a4aa78a9a32ac633827518de329c0c18c7118ea31cc2d883b90a6e2a9a633cc490282319a653cca7081e10746754c6f98de050462a4ca7994e31740a08c72994f14d44008a85255e0ee46534cab98d632fc6618cc7198a32ac0c1840f077214c41418a849a23073c12690888d4b313462386a518953406015839499ef06a4a2e80f900961a4c05f80c10a06087c07680f7060a171c8cb94270c42253467b83d7072933de96085a2929b00b40158daa8d27517407684830d2651d46364693a8ba03e407680f70352140c8ab847f09063404182830906b2030405e80bf067613b46ab8339284e189431385c319ee09041eb91490d26369c4a6469380be060c0a08d1103721a4c35d8d5d1ae2484c6bb4d1180f606a40b88d231a2634746888413238533de27681cb20ae498c09a807b19ee369e0ba8da7030206e434986bb1bca37f46fb85b128e536ae16883689aaf517407c80ed01ee06a423f84831a02355c1828359018202f405f8daa99ef340c67f8cf719da3424679840f246a060429b879e9b5736aca328338a387))))) (q (q (q (ReplayFast.packedGroup 6 0x314012820d0112305c5c08bd919260b54416400d835a0034046c0c5018644f2006c1ad0ee6018c044808300f2009c00a8087010a1f1c936881b101e36a440f8b6d165e2dd45c28b810946106c1b0800d07a20f9c1f6839516f9003613e84a305ce1bf437d86ff0d5a19f43368ff502b202340068238901f49b440d80c7018645147128829107213a4043808917da020c59c8027002a0e5c27d880f17d120e68a28e250112020c0138015010a0b9c5988b9b0ffa0e5c27d8b97101f100c43d880e9053451406380c309d238940448027002a021c0428397097213ec2ef887b060620e240fd26d103614bc0418023010e02142458b47173e2fbc173827d103e1bb484c86792436488c5e3817321ca2d9a40fc089186e0d8420a8085173e020c5a38063018602e40138015074a0ed46138395072e0f9c24a848316ce1f9401d81c7257e2eda40dc81b16f6122c60d481b8112305c0418b3d004e00543fe8495072e13ec43d8c130806203e1f688548ffb031c95347c78ffa06b444888350f8e214c18a883524da04d45bd47fd835a224441a822f0fca214a117c315180506b60d6822e8fcb0c2418282588f8f0c143e345b989f63faa117c6c50ffa203c2b087e4835b06b4437888b0112021c5f28c09045e15bc608422f835a02246048085172a21bc3138875169e21ca0d6c773045e06b419287c6835b16e430b852f00c6030c05c8023010e021440f81ad1036084410a813b1052189c0df888117222f8c5f98dc904f2217a440c1cf171a2f2c5e08dc904fe217e2d78c90905320a40e78bc709162dc2414c08716ea122c5f7481f903608540e9c0c30106074c59d925701d6429c5a241d381ba037c06d8bfb214e2ea20d6c5b906c2105403180c30106008c0438085035a2e4459c881f0c4e15345f98211177e085401e813b17c62dd413c81d2903f021c0d680c300462fbc09d848b16e906b62dc8415035a206e2a68591018a030c05c8015004a0cbc18382c5289d06b603180c50186020c011808704220cbc10a813b04de06b459d8bc116ee094440f41ad810606b4127824d166906b6061802302760b9405c87cd0f92497c0d68131037e2dba2dcc0c5018602e40448083010e2d0c5f685b9103608445e2928f042a00f40e78251065e09bc5fc82e50f9a32f40d781bf1765206e043808917da02145cd852f00f22f642a6827b03a2189c8b28c368b7302240418b430186037c64b8c35069a429a117c52f0ee602240418079010e0214440888b0a12206c2bc86270b22223c2b0882917362d0c5f68571186e1d7c0c6841b0ee208bc5ec827b03a21e7c06e80df0b7108be0448083010e084410a822f1a1d20a6445881b0c4e21d4439852f010610541b083a50dda1bc432c9071105242541e6885f09462d1c5ee8211042a2f1c8ce8bfc90bf020c0428b8f1662084410a8b8d233a2e4a414c089010e02145c88bef0946217a40dc083010e1534108821504de1f5c40d88290ade20ce59c8bbf04a62f8a414cb4b1802094c5e5481b8112020c0438b43045e2fb23b9c773103602145cc808717d6031405c88e9106620a43138591182a223c1738843060a0c1c42982c50fae0a8c5fb483391d220cca119145818e030c275513f85ce3052419c0c50186177c414913f010a2e640438beb182a0c0c41948e9810a2e6404488e890bf12dc439483385ce210a414c08717d602246158c330ade222a40dc6010c264a3c414852f010a2e640438beb018a030c00a802517ae074484a869d213220cc5e181fd04960c1c11c881a9067021c5f581d1010a2e640418b41018a030c12892a304720b9440d48298186008c09d8b7f010e2fac041821504222fdc1378bc3049a207e09a87c88ee7030c05c8027004600548a2885f23be207c41482e102762dfc3b98bb1038e49fc1ca4773804600540a0877316c120a606180231052030c0118553027647dc419481f81062d040448c2b18420fb4203881e905304ec8fb8828903f030c011813b103e47de09a8b7e90bf22042ab885e91d312dc4748872a3bf21bc06380c5004a16a410691c3986614cc5eb51458186008c09d8b7f026a20b289ac08717d602246158c330ade222c9918882a25b00b401582d0922b12e448a84b2a18b0c4c9e593fca17f4f0c4ef50a181ea490a847c4a313d942262578feea0f30fec079842108b540960e6900184ea44627e1c3ff1c853ece0eb8ca49f3b009c1d84f0387d641ea780c5f121893be6014820c9d6f16642e04e2f9ba216fa6f7c595285d37ae2ca85c09bd3508c27142ef846a0bba69dc5bf1b4e1702255d3471a750dc61b884ab07c921f625c887d0965376600c91449baf07e42934dd5a53215da6e8c433285536fe0c48181031a36fa6e5c05d1b95373e497898d046a281a6e5c05f00c62dfa6e4c18903022dba612c0e304e6073c01b824d054a30940f54dab81c616cca3841b989de06e26d3c577222a40aa30fc5f52002187a6c7c4650bea430426190009aef013c8fb4d67a02211948124d5786320b241744b8388d249ea553cd57154e2e0a087c10b021e12d26b0c44f080135760438293285d355e0ba8b829aa73d2c29a8ee09a9f0a041024d4b8a6a2a12529ca8b14a60c645164d49883a4ab26a1c0d900e5348e2cf85a3086618b268fc2930491345621183ae8d8f3f0c18786c69a0b) (ReplayFast.packedGroup 6 0x1adc35986bd212e1bdc38792190b1e443c223835b06c2130c1f38c572726316a448cc4d04f203ac1dd8d4918922244474c211189d22466268c5d0a620eec2d880eb188e00dc03986530eb231fc2b5488f881e107462c8c5f1fe2189c6f08453232d22260bf9090910f4844621468d867a0614346488581aa474c9f491748fbb2a9c3ee488394a6298c1878a469103294c18a83131441217e49f8939127a0c3c4a048598b4208b242ac85504a20934635485598ca093c6e348539126047c493484f8a8a10c4425c29725360ec2424d2b71809210e91e8d8687d30fa46ca83ed18b10fa61f783e918ad20fe072922b106920de26c9174906b0fa4a3148338506198a416c19f023520961b283968b1b09fc2c6481b877a08ba407c11f117d1f869d787388fab13ec07e83530336071a3e9c11702c91f3607c94388f9711949dd47c9862a286a3dfca3714ba0c3c53947bd836e2de427947b581ee51723d7c3bb076630a2363cc3b077a3e8211cc50d0b22180c11c85488c830a8c363400d8c821e147e6800c8c831904006475790964b62252c3cd27661292355c0c701860224042940a8d270f141e18d868adb09441278d3e87ef0adc2e042598bca41ba006c00d0473031c01383a8845f00cc2b68d430eb619520d6c09107ed003600681ad00da1f9400a80230242030c09d80b905c606fc5d541ad8fca06b40618023027602e400a8085024206fc036822f0286051c6d1422f8d26342a0e9c3bd1c1506b63f280c3017206fc06380c5018602e40e987ed163238940ac80890286051ca248dbb1b72128c0d641d3802a008c0908089010602143da808d2256074c1de8849018a020c01281af188a03640198d2f0a5e14d41068d2683a7030c01182e102764a820d6c3bd10b1056606380c31c4a125427140798a6a30ca006c00d00f205640d6821d258106b62868dd703a60c140d692c1041e21520e9c50d03a6375c12c41d38a1a0314061832f1bae06b606280b9058a4b04362821b107220d4429822f1121056603c800d018a020c0438025041a06b40e987e50eae1f1c0ac86ab043608e444287af0f7e09443e487cb0f7a1f323dfcbc30a6a2ef23d7cbeb0a6a2f3211cc7c7010e20fc416884f11061f4c11a830f17cd05660e987570f8e003403c81ad018e03142d4823902b244d23abc00d00f2021c042875710260c0c2ec85dd26ed1d5e00680b9018a074c03c87e5035a009410680c30106008c00a8085066e1aac10d8121037e1d5c42787bf104a06bc5a847578106021c04288850f5e14d45f58bc30eae2d823d7c083010e02145e68bbd16aa1d5e12888250f5d1aae0068079035a0314012820d10de221c5e88535180d074e0068079035a031c06280c30612375c15b85d50b460c1c197862b0472217c42741ad843a08843f285270bba17540d68613018a030c1978025041a20d44298843110e0c3c6a941ad818a030c0438085060620dc19b40798d5a01e2046d2b518e501e6006881b035a20cc407808d064a1f8417280c5004a0834061808900f2008c04380850276074c3ea87d311021aac5fb8bf917c62e4c5e78b77082a09ec0e881890f3d1aae6e5800d0a32022403c8087010a0a7412782a30d562e445f68b750ace062420a8756910302240418079010e021459c8b4316822cc459d8b37165e074420a818925051f5604188810faa22165a08535166d22065fb8535179d1f566e580c7018a022403c8087010a1aac2988535179a2f645c78b7317c2093c13984150312168c2d58fd88d57372c0448087010a30ac5f58b9917ae2dfc13d81d1049e062408387d5219a497c35583cf0cfa056a407c0c50186203a3f0c1ad011a0c943f0408d811a06b242ac0c501864a1c301913c906f21bc4094833801a20e440948039066200c59a824d1675200e1278251178106b60d688128f7b2154187853517a506b600686ad0fca031c06280250f7a20e4106884f04724bb481585a30b8e200c41b88550a6a06b45e9480389f6031c0618087010a0c0c2ef8de88f7b0034356888110724bb425e902b0fca031c0628025041a168c2e3843509f6200c44287bd20aa2c0c29a8b00910b13ec21a916b0ff248ec0d98afe9103003435680c7018a20e42d482390b82217a11cc0c5018e16a4012820d0472470a42fc0c5018e16a44428889105a220c2be8315183d05660ac823911052156043808517d644fc5cc42398a6a08e241cc50d0c02153c86392c09053089c960820c903f087c293481b8106021c686400d8d5a0032407c32f06121f1e06280c304b20cba3b9c5d923451bf6623851b18a51ab605c801500ed06b60438085179a0b9c5c7400d801a1dcc0d686ad04711bee06280c70b5108e606280c70b520314012820d01122f640438238835b0314012820d0112021c0d686fb17b208e611c8be10a62220a37dc0c3004614d4416813b0112021c4418135243e2dd20d6c1ad0d5b14d440141ad8046030c0628025041a06b409d8b72835b0314012820d01122f6420a8083166e02145c78087179a018c06380c300f2041c0c4848b17ba189c5e9827d05ce06b427184a102b619f433480dd01be2f3c8cd8bda835b13ec27e8bdb174a037c0b88fd482b349b40628025041a031c04385a902b206b411c8535105a222418c883e84732f342b78be0835b2f9c2b78c1e82b3)) (q (ReplayFast.packedGroup 6 0x312a5e7c52f0a6a3f9462a48339a82311a064cc5d1066038462280e3189a034405e80c918be1404542c5bd08bd20ce4198489189205fc5e78c550a6a0ef4542828117de31425e7c489189220cc0bf8ff918ae02040648c5f108a31445e78c41209200ac09e4bcf85020b543ce852f24912ef69318248906720cc62d841b18aa105c49c4833834a066c5de448982fe12246228bbf032a066c0cc8b2d1886316c62880c900fa317c6278215042231746268c4701c609dc01b8bfb078a20ca244cbe502fe051406480e11882317c62781a3033a0694108821518a2310c62d8c5d188e313413b807d006e2f3c2448bfb98b22fec62a83bd083643aa5fdc5451a29122602e83c5082212225e7c1451882313c10a8c4d0346314413b8c5d034a316c07080d1017a13b42778c5917f62f3c3bd4bfb80ba05fc35b86b30ca2496c8d08c5718a60fe49d44bf981ce038c5f9cc45177e2cb25f7c1a3034e40dc6204bcd84f22f325f3d14718a92f761e280e51067104487540c997da31740bf80d1017a032462482830a6620cc6208145188a06540cd81991886316c628807d0c320b54102879d0d46039436a8c590b1e14045e7c5ab08bd20ce141817f032e31140708be71065032602e806d02fe2f740648845188231440ce81971886311403e80e10e82313c3598bce97db107420c893918a92f9e1de83c3078a3154629915318b12f765ee8199188a05145f2cb4f16592f765a78b2d17ba01f4621819517c705146224bdd965a3144142817f028a313c62282150422066c6268c5d188e316c07185af006e107c30c8f4f21d61ccc1de83c3078a163c62a8c5318b214bc2724bdb989a2f6610a8c4e979f0854626833d179b16bc154484583322f32064c0d1017a0324596827f050a312c6288845179b068c5decb9f188928868a38c52815301ac00680d5244209c414a828b18963124626807f03a22ef488c80e325061a8c05486d5078a456c62c856f1442315a263c283081610bc21184290b1e316c62c8c57078a039450d84c7088d2f2e07290ea978f03ec88e4bc5852e10c42d14a7398a60d745394b03842e2c0c6264bbf8ace2d3e10c8c4e8acf159c5a78bbf18a92d3e5a78c5b2262314c2b38c4918ba003407a80650a6a0ed41ae841b074a1bc484b90710e1642546258293178a31040cb911d285e10b462c8c571662313407585b310692f165a790368acf44c462f8bc718a6317462485332142311c37e8bc524ca0efc3518c590eb614042b38607093d2f1e62e85af16692f1662386fd23612f0e1e18bc187620d8c6294bbf8e5e006c8244bbd801a14d42998c5521f2317a5a5c5b121dd221e03f854518aa018c62e80d7018202f405f80b9110e2cb407c80f5170231646228c4d081e16cc139824d16963f62443c1cf03d2151462a8c5d0a5e035c0608037077a01cc697864d0c9e194c62b88870d2e1aec6268273049a07b415386fd0b660d9462c83f907bd221e07f8c59110e103c2098c550a8a317a443c0fb188a035c05e807f110e09fc62f853d0a862e6c5cfc14518812e6e09d811327ed221e02e81450e8231040c0888686970d2c87a4b93828a1af25c8c48b0d792e3e20890e8971b313c1088c46970b18c46234b8180ca03dc06a4b79830a09dc3a04b7780fe09f433340ab815602cc207840d0822104c62a8c5718b6317c04491ff1ba21da46264b6d84ea09ec626910718950da61b4921c969f03d488f4b4b82fe060c0c08c41241e310a5a3c3b918b92cf61d28b3b8a6a317259cc191031a221c6204b3781ca01ca2b4c56907492cd66268b318442313a597c0eb0b66111a582c53522312c0e2628c5c96030a4c21683df005a2bfe124830704852a9e12682a694e714c462986fd076a48642b4d0150ad10dc6215837094bb3fe462a4a5380fe4aaa2c4cc4b241a310a19bc0eb05060eec6a4418b801a3172054c0a90a66425435186d5066e15bc62b818b20150cde18685af0a66003413a915b0b12104c20f861718b2316c0d38a53000a0744625829122262cb403986530d7642bc19b4a538b5e14cc13a8b0522321a8c3ad904d0ad528de299893f00fe01f40048c4b1886401417f82910496091249fc2750f3e4abc0e88c4704c7098c62548338a6613d4419418b82fe062c21a8a2105be31140c08187127d2886214806b0a66488462581d1212a401483e824d0c9a311c9af83f918a646845968631843e313a0c5cc59098a3154805818b0c6231420c5c193031624fe62d84af188518c60bf8631188606248488c408c6312bc62d81910c62310227ac003001213d23b4c19b085e01ac62e800d127e1da406a4a1b81021034331476998ba03d45968545189214bc0cd8a1b18a21da4620915705aa314c6a790732341286e21789418c4e419a49fc545189209d429782930b2a312c03f81d10f3e3fb462c893d881a24e67fc8c568ed304ec78d81130a751af609d8c40898b1af49098531077209e42d880eb081e018c58284c5074a1bc484b87590e661c2c2b4856b232a163c22393af0f2a1e9c3ae91b30cce0c5c2638fdc898b002c2d8827901d614c41dc840f00c62c1449c870b0ed2199c223858f098a17d418b90a29273003c00385b104f203ac35e82a7049614c41dc8651215601cc88c8b2d1892084c623824d0f26312a35ec531077209e42d880eb081e) (ReplayFast.packedGroup 6 0x3542a38c41031201f402f80ad0202436433c833905ca056c25093c6863b2cc462685491892151c62082d506392cc631b8c5f0a8e310400e802301920a345988be58c6e317c2a38c410e662f9462a43a58c6e317c2a38c410e6631541d28be5886640da5e7c73318aa20ce2a3848b18810e963998c550a8e3104064863718be31343ba83a50a92312416a8c51206e008c00e917b01a90e96626831d18a218dc62f854718821ccc62a801d0046122c62d917b1fe10c763ba8bf9005220cc5f7831d074a312a419c73318aa151c620801d004603245f2477597f218dc62f85491892151c62081890e66315405681010056034c14c829318a2312c16a82e710662fbc0ad841509420f9462b46378a9231242a38c4103121ccc62a80ad0a6e107431b8775189a2fe45f982d5179e31423bac63701a61ccc62a85491892151c620818902020324143828b1896314417382d509161dd45f98c5b0d3a211433c8c5925c6056a31bc6370a8e310409a8bf38e66315420e854718820624056807d0a92312429b879c8c6f1ccc62a85471882007401180c901ae211406a8c59084a40da2a4c0290a9218dc5fc8c4d0d430a2410646378a921a842a38c41031201f43998c55015a2fcc62f8c4f0432317459685310c6d2fee21284fb09c52fce2a4802927cd1a863998c55005210749f38c5e8c6b189c9e345498a92317218ec73318aa151c620807d031202b42458c5b00be19ac36986a10c6a0c725f7c73318aa151c620807d031202b42458c5b00be19ac36982e722661a8431ac33b200631122a4c14f0e6631542a38c41003a008c0648549052e18d45f2c40b081e2f6e05a80d48c6b151c399814f0a920a5c31a852f0a8e31040c4807d0e6631540568c4f043218dc5964549a83e4df42a485db02352f3e1458291189a312c5fc8a52969f2d3c6244b8f98a248846254b8d8a8e310400e80230192445407f8c5122020b54624473380560eb48b0842f18b6151c620840b0322108c62c8845015a10a462b808100be19b4387866b0e6610c462f80c1002e14bc03b8b2d18ba0f142d684470986163a5b6d44d000a0802054c0a918bd2d1e27a879c967b0f1462e493997b23122443c0d3041920ce33d90ab03a21cd616a8200815302a462e46ed98ae14bc8ff4635803a008c06480d7108a03542138c588a8f0324848453f8a7e151c2f043a585ca092205acc5905be03e4058cc45028a2cb2056c0ad0162317c13c8bda816302b41388029041a02c42188c55085a315c1b0843318b6109c62c80ad016a04040158017003a008c2978c5d07720e9437686790c6a0b949708ff5022a046462146358162166c138802901920924625827d06723142058c0ad04e200740118029019203540588249189609cc6268635110e2e3231ac2c10b4502c60118271003a02b4015801700524b8405882b9841a045629e8f18816300ac011801d002e4b8405682710052032408a847302323104106854518aa02bc245913918b502be1838793060502b6624828104f6314462582f3189209d462680c9004609c4056828118a2007406a827b189600a480b82b9065d02b6624828118a209c406480ad06720a0c62f842d18ae10c462a83610866316c00e893918b209ec625828118a202d408082e505fe310c7fa867b212e2d1c59e40ad8506317c2168c57086231541b0843318b6007449c8c5904f6312c13a8c4d0502314405a80b1015e02b413881010052185c121824904ba0b9417f8c47188607342518ff50cf619fc31a8735006e134459684ef106524e61418c5f0192109c5b6476d830e2e3a263c53305064464351870f0daa131a00fc02901921af4297801f0412312200fc76d004a007c064893900fe02046258c57050e10a4598cb8101aa2cb4510c0fb17c524e61418413108a072c3cf476d804a007c0c88183031e316c6228c51085e494a37ec52f0a8a1db462a46e584ea2efc62280e70862060c03086fd0a5e0ec48ff915906b60d8c62b8c5b18a6496c91e86e50086317237ec27501ce073488c869d20e21b9c37e8c5b08223d3c398c08112711bf62188ff922ae0ea462b8c5306b6516462e4669851a42da331c39d0a991226625807f049a3f62064c6630912032462c866918aa03441e08a208913032462c8489081a315c3348a5c89131224331cb2d0cd2315406880bd0752159e00d80768913159c622848900fa310c0ce8b9e8913032462c88450e621224624817f0dfa198a2b3c0c918b221143988489189205fc2b3819503322cb46218c5100fa0a04331484581ca03a45f94833977e3112398c52f0cd2315406883ae8dfb0a044228c508cd3122462486fd1882068c6288281019231640cb8c4501d220cc59683bb081e41dc29b8c5f0192316437e8c41032e3114074840f033a310c03e817f0912312403081a318a20a043a08707034a316c2778833165a0eec22083e7171e16ac334873101a2033c29785a70c2e134425084a318ae43ac8a4803918a520ce37e946b18811bf60648c59081e1224624806102fe1bf462280e90916316c0d381a118a2310c14082d500fa199c8558145165a122462480bd248620ca37ec19b206d032637e8c4d01922cc459646fd817a1224624827518ba032459680cf1fc601dc92186fd0032006c0188c47039a2f3c88c869d0d2e07b4125824d0486))) (q (q (ReplayFast.packedGroup 6 0x62c1478c4b052e317c13880d3018a01a400e8c570ade08148d08c5300ae00bc1b18c55077a14c41058aa4831701a406481dd18b2421c62b818b050e31520c5c1dd18b201a4064842303150a1e0ee8c5900d203241438c5b084a062e0c580d4850f077462c806918ba007c0328b2d0192003406a842718be14c413c8b390f210776034801f0536032462e800d01aa0a1c0ee8c55098a0e92143c065165a317400f8bf9003a03241558c550a8a10bc2148c5f18b6315c104813b050e0cda155c52f0816019459683c5003e16cc5fc80c9098a317c219842d18b6315c87986f1212e1aec3858b2f0f0213b462281c7067636ac1558c4b04961e4a144c273154d0a1e0c88c40803f007c626423787f2116a065c3bb166d007e00f8c5c80cf2e4c622401f9272007c00680c90a6614d462f8c55051a43da00fc065165a007c033806900d6310418b8c4918aa0ef411b882b05aa3144627821b188e00dc039864d01960a1c62f4237989e007c11b806b00d2153462a806718820a1e1a59036846f01945968069189201ac62a8317003a032462882810c62103c5c98c4f18b20a1c622401f846e317c0068065165a03242c6801f1892153414184c7220a0354625831d051601fc84a8c5121560a242a38c41031e0b545f68b468513019459683c318a6455c5f6925918b5007e2c6823718be00340328b2d0192440400f8c55041e311c18b8636803f102c144800d003a03243b783a718b219b4018801f1ff519b60328b2d05120034064876f18b20f142d68845166e194c32a87590e1e15ac22386070cd713b424f458d8b1a24e231bc065165a00dc00e80c91a5e315c2158b9118b5163611b8c5f00ca2cb40648283098e4414625831d212a41f4326858d18aa1074318458d80ca2cb45e18065165a01cc01c8bc0898f0a0c0068065165a0324069840b0b1a18c462a876f085e10a462c8c5b18ae16b41e28a1b098e06340c981d11886314462582ff248e07346234631877a41da2c6c065063908de0068065165a0324056828d18b20354422840b086210b42198c5518ae316c87980810de2425c8388d2f006e311c1078c4924b242541318c5080cb2cd43188c5d046e317c00680650b1a316407c80c90c6e108c06a8c47169e31742d7827117f22efc6228533039a446480290ab049a1adc625877b0522314211bcc5d001a01942c68c5901f2032431b842301aa2fe414d8bbf188a007414b8293053231246258c51067a18c462386a51a2208dc334c2d50d7918de2c68c5901f231740068bbf188a01940648c550c6e19a462f842701aa0a5c14982991892312c628909521561adc8868b848cd331542c68c5918ba16bc3188fe314e518de07c8c5d001a019406485350a62312462f8297216d16365a7801d01921af413a8bf918ba2efc62281830b1a315420783b91a9516365df8c45030609d40308c5d0b662fe4398893d0cd61aec3bd8c51189e28dc10f8c5f0dca311a1eac36d09090e9662f84331066316a0eecc4d0b662fe4218842918be315c10681d503ba311c9188c4a866f0f1402e808104f2102c5a590eb247a00c41b18ffa863f455c59e8c5323fe00e462b8c5d17b231342d9883e819741f437580cb001e486218ecb2d062f03846228bf9189a211462c80c9189e0a1e1ab90a6840f0ccc6214205819201a4a2b8c4b0ca61aec32686f700ba003406a9101052e0a546268c5f18a22fe42d78419235e2f3418b858c8233063c4448c40815b03fc334401d80561ccc62a831d18860074205841b082a0c7c62d401d823231245e78c5b0e663154064801d108a2fe431b8c59189a034c27d8b8d051a0a1c2718c5f189614dc10392bd07a900763998c550a8e310408c8c49179e316c18e8c43003a008c0568183031e31146288bbf09fa223c5968c5f040a469c62c8337189a49341a791a8840b13f405f80d320ce0c9c97540ad8cda0464624820518a21ccc62a8b3b0232312418e8c430a8e310402f80ad0052294c3cf8c4b039a0bfc905920d188e491c125833b20ca3132102c73318aa151c620811918920b54102867918be0e9459d80ad02321e746244679823231243998c55015a14dc3ce866d979e316c18e8c430056020462b82b988560ae2102cbcf18b60c74621802b01a60814040831f98ae0ae625783e4840b046462485471882017c05686672156081462f82932212312a102c73318aa02b429b820482332f3c62d8119051e312c14b8c5f00fe02b41448c4d17f2151c620805f052a31440c7866d0dfe0f5433586d301a6032415c8c45067a063c2758617026a0c7a1eac31d18861ccc62a84a1095e0f5462b42b982320a3c625807f015a0a246268bf90a8e310402f829518a2063c33686ff052e317c0698bcf18b60c74621873318aa13f43ba8fef18ae12841ea4119863a310c08c811700520ae433c8941165a1ccc62a8bd911210ae615c8c5e92831ccc5818c54911f10cc4a047758856422233ccbcf18b6151c620801d0046032462c842517b518de00e80230192035c42280d5084a31621d2c31d188600ac014807f0102312c1d28c568a93122c62a43a5885a09240b183e4863b1ccc62a8547188240dc18e8c5100462cc400e83a50a92151c0a7941f0e66315431b841518ae223c2a746378c6e317c18e8c510c4e008c5988c4d0eea00740648bf917ca) (ReplayFast.packedGroup 6 0x158c2ae8ae484f72b9c575851915ce4f42138c03f01b605c4912815684c7069c362423d86e60f8a11dc30f035e3c02105c2b11d6d081e1c58484840b06bc81a420186ca0f920eec02b003604820eac9dd023e22ea0e5c9d30317047c4584189811210ac9254037806e3314654824d197104ce6fb8d710286302a098c4c3159904660ca945e820708d41d18f16819701ec139824f1fb103261e683f1170503165038559141d02ee13d8a52816b03fc7f540b3826a0b5a058c0e71fb102ae11a8d568153069c274406f880e01ae079809e80d310440c9874080cf0a64928406582060b5431c40078822037c1f584a302ae19fc33e86ff0cba0f440038094806f00dc78982511d9500de129824f1d81007614685bd0589002e074917280132a7c9208aa1156500161de8d8c8007151c6208065165a2f8c001801f01f6313413b8c5104f2317c2a38c41000a3154245888f18b500160018273189609e462f82751fa23122001c01f0176000c00280ab05bd00162a38c4100ca02c2001c5471882002c62d85490016000c0028c490012007c2a38c4100ca2cb40a28c4501f63134627834d27b6084462382df01ae0174171857718ba3f442d984888017000c2a38c4100ca2cb40a28c45189e0d34801400980ca2cb42a38c41189e007c05f80c9028a31141a6832f01f60b7c0c481911886316c17e90f50012077462f4009803e0b7c2a38c410322316c0c48c4300ca2cb418f91990a7d00162a38c41000a311c0e6800b0c9a41f41008c4f0006007c06b8065165a01740a28131188a1d041a68008801700146238065165a00dc2a38c41003e03040a28c4505be054c0658be718a500162a38c41003e02ec0328b2d003a051462282df001619340a98c53000a42ac033807f0102312c7d98c5680cf0194596801f01ae01740998666800b007c2a38c4100ca2cb40a28c4505be002c326815318a6015c89d8065165a054c629801f017602e400e81cb000a00bc065836318a9002e0018065165a151c6208c4f028a31141a6801f01ae017483e80090e8204c48848262801301fc03e85888007151c620801f00ca2cb40018a211899000e00f80d700ca2cb402e8547188231440c780030cce42ac3a0864d0182002c629800918920b543ce8b6d00d214bc03780cb07563152004c547188231440c78065165a017400f80d700061d04326800b18a600240188037188e075400f80bf017602e40328b2d003a0834297802f28060d8c62b8c550f223172004c547188231440c78065165a017400f80d700061d04326801d01922e4c622806b05bd000e62885471882007c05d801d00fe02040048c4b18ae000c62381d7194a314c005864d20fa1cd44748c488017007c0328b2d003a03240a982df00cd000e14d806503d2089c00f80a9188a0b7c07e8065165a01fc625800b00060a6c06b8fc10a5e31742d983c500e6193432986eb0dee1aec3ac86fd055215ac62f85c50b1e173441840a980ca2cb42a38b9e80d70194596801f01ae2cf403940698a8e310405a801f818a315400f8069085e2ce462d4069818a31540328b2d003e151c620818f18a202cc064818918860214035819118b63fc4054401f8232316405980c518aa007c0348c4904ea01945968bf90316314c01c83c121d613d404086ec8317031462a8363018a31541d480b3018a315400f806918922fe42148c5701020eb4297820b127e31420a9c03907822cda08cc0b3018a3154035801f00d2312413a8065165a2fe402e80c90846054c62e800d01aa0a4c625807f0232199c52986510a5e46842728c528233054c0628c5500d6108c0648c5d001a035414c811918a1054e0628c550476062c62b8c5f018a315421180c900d609c41029221189615bc0348c4903a202cc00f8275003a425434e86a321321be436a823d0b160b942d5845b07ce0f4c2508153040d09c60c58c570102031462a8423016601ac00f8069189209d45fc80c904e2294c1058b8e84e3031462a823b8a5e3452105c0b3003e01a4624827517f2007406486690f39081662884230192064c0c28c5b188a45647f684ff0d8a13a20c5c0c514b902ce2a38c410816031462a806b00ca2cb40648bed18be02cc62d8411082e316462b908723fe05142ca9121188902ce5f68c5f0a8e310405980c518aa007c5fc806501621da492440c5803a03240c580b302760312098c01d019204c435e418b80ca2cb400f8bf900d2312413a8b3b0c623172099c01d019204cc35e40c5803e01a4624827500ca2cb45fc8c41189e062c2978c5d0c62106c62d80b1018a1f5462c418b9882007c0348c4904ea2fe40c58c5f0a6e107440081350f39062e62080c518b2007c0348c4904ea019459680c918ba109c29a83bd10021e443c48c5718b602c427f818b1896425483e864d2342314c1fc8458831721746ae40c5803e01a4624827500ca2cb45fc83bb081e2cec83b4069803e0a6c0328b2d03160a5c62f80c518b201a40eec89118a901a60c5829718be007c0628c59052a31441478c4b04e22fe40328b2d18ba0f140ee820b188e47fc03441dd80fe017401b824d039e01cc326865321621aec11d90cd05120a94188857f0e8103160c5828f18960a5c62f801f17f201945968c5d0b5e23a462390a5051215bc35b8c570ca2121c8d08c5280d3075400f8065165a)) (q (ReplayFast.packedGroup 6 0x137c1fa43d586c60f5236aca9909862a52369cff922a6101235ec8590455178e2f189ec8d4b014c82046a384ea2c1211bc421046d1a3606e9215012519a60c9861918ed190e2ea85dd050d15960d881b711b1007e00f8668891b06cc6fc43c78dea3ef200fc6431396007c4fa868d0876283c21a83c713b6179c24689a50b8e0a6c3de84c30aca284a346c3c713b6179c00f89f5091a412c4d243c78d1a007c3218457137227d44e58a0f087612344d281b7210613e42f28b290e8627fc2ad86e1140e50ec1e3468d92ee190c4e5848d134a007c4fa88b9036626e49f187371f9e4e2c509868d097a12fc98892ed13d22bf48eb819f002604ac95c468d8c86272c24689a5003e27d445c81b313724f8c39d8721203617249b1467f861e1572339c49907124bda321c64313fe50743068977026a26e400f848d038626944fa88b90366201c40584990712506c7e3848510820eb48048a07074636e2321c8b90c86179424685651349190e2f2848d134a007c4fa81b30ce5123e261848e891b190c509801f13ea130c246464398fe190a339d3611425190e8298a108be304d42af45ef89ba45d22f5c601258208449434565803e4ec44fa448d803e27d45098565060a263c45c904f0e6e3f3c24690c08acb269400f89f51172123c4bb455f86320b24a23448f83661d5a062c1b709e5007e062801f142613544f4846918fe284425e849512ee276c2fe81350bce123a00fcc7f1422031425e801f251e12544bb89a50f96276a00fc6171372031400f8a0f0b3e281c8ac85810ab60e8c7d5455d859240ba2acc5e724d5123e391848e892323ec3d3448d863225da23cc50d23cd1116300850d2582431c83643c7a5ba24c2062c3c713b6007c50789b9018a284c24a8a110aca40fa062c0c5142212544ed83c78bce22e408f8642847706641a481be818b031421a85030bde06a4303801f141e26e4979849d08724cd44e587850f061e343a3871d0ce625dc09a8149029604741dd83c10922118c2e784850a3a0e244ff40c592ee007c1e385791f921e0c38e85f1026a031424885cf0ba21e3c4dc92f3061a464c18f8a06818b0f1c2bc8135003e283c7e487830d7e1e2c322839d047616d418686230abe031416b89ff03fe4a1a1e3c01f141e18bc4358a07266e1e0c35f871d061a17c4303813521260b5c81785d1059212444c78537064a0b8c6fe439b884e019a11dca0f25da18b4317831f142217a42bc80c50ab1007e246823b10da281c00f89cb13720e6c4ed849514220f1c1ba837913fe14942f785050baa4e3c23c43c78736276c24a8a11047619fc4d28fcd0f161bcc246886d140e26e42ae85ef078e10d428185c703520a6c86a423b873608ec4ed439b9372007c4e583770bce22e408f839a83b717942ab81da86374ebc36c41db8a0e076c680401f891a007c43686a3047712542f58a10803f007c508867f1172123450389b9134a157436989770476263a00fc48d2612201c40586d3003e4bb4a1e868d22e1007e2468a07261206a44dc831b134a0c24227848d13724c240d48a07092a1b4c18d89a51c72284c1d185f907ce16ac27686bd1ff21b542048375003d0c6e1d185f90d49007e4c789db100a202445c81250616047c00f83491ace36346bc80df099a064c18d84448dab276c4dc91f5228642ec45c811f262d1af622786bc8da74c24227830700261af66b0840500a24972352c977265a04d467686db06811a8e2469309089e276c403880b10da17ac50885bf21ae171c2c98bc724a6180430988b9024a25dc1ab811f026a26949968cfa8cff17ac4058807091a1a344dc886d140e157433f88b9139612344368a071372140c22a83091a2a24c405283a30122338a33fc501037a19fa346c44f261238e433fc1bb23a60d542e1448d891a19a650885e30f2d123625e8807101613ec24a89db13721234a1a85bf142615e433487111f16404499589fe8cd317d4903448d892a276c23289b909f612f4503848d0e3e1c4c9b989cb0b7e13ec403880b0cd2171c26a84db23a619f607883d68cf3141c2ab85388cdb026c1eb46698b7e10cc86f454981ce1522333c5e52069197626a85768ca70e441cb8051080918e631c8af10b062bda31cc57d0b022bba31bcaf515f615ec57c46319d1637f40a28c108c13109c54241eb839a094c01e869d0d2e07aa2e6c26f060e347a2c7ce2f0b8d130624184c08913122442a8c688b1b44b48bf412380aa120c091458b9cb6374c0a28bd08b130a541064573879a15ca2bfc20f0b8115ce39585708ac71c5416c45598c1216d22a4c68d0ef5151e5478a9306f22ae227fc62708664ffa27ac1dd0a2e407c00c8120898f180c26c859b0c5108062158200898b05940b581a10965130602a933d072d122604588551b8a094c6ed441d8116093c75c440ba2fe0ea21f8c29522d10f4e05f916e874f00a4016936f23c20e5a1d2c9b506fb26b41be89ae86e7328c65f8c83199a32541738cb4869722dc08f89d8866f03bc052431f8c0618b218ed11b0c590c5e5ab8b59049a2d4a188c30f063229aa173c0e7067a0b9c68842e9882e48ba16fc0b90186071216ac23526810aae2b9926905d10aa60858166854b32741f68e9a8527013496a428f821606540b3428981de01340504287a2fe0eb213dc4c110b500260048ae704f6) (q (ReplayFast.packedGroup 6 0x140a63dc4d70a05310600b838f18ba506c00685250bb617546204c77877a0ee45b24c7393120c4c4cf4c6f835e235a635c47f0bc131a6084812100a63172632d3930025317e9d4904698bb00342968527071e2e421b4c00d17220da42924c5b801a2cde2968385166d3166229844b01a9315e99c844f128a222262ac4250b7d314e57e842b10f913d627a824098a347c46378afc90fb11ac43e4c4f817a4e5a626c46b0bc1312e0a891b695f72bec2df4c4989d2068425c4c479bee05146054c45a3aa0352621c44f0ca6358233ec67d260931063528484987b015c9b64ab98792475a407c46b101d2936211840a9463069c06a4a238b3a166c06a480f90ae44da034c27700d11f2626586d486231f2451187c9062229323e4c80f061e1f245184aa1954217fc8288ab8895308d42544ae18bca389a55ccaa1157212544da85e5132e26cc57087350eed1f8e63387e295bb0c3c56e4c018bfe082c60085c6986f137c976819f15f930a643681590dc93046271831c89530f342348151205212a2600c453110919b626c866c97fb135445c4bf99a4618aa446c5e5111a4e8481a4bf38236081c0174befa3720cba5f6c0bf23152f9e15682b501a92f9605f829726a92f6e18f8bda97c720fc2d147c78f8e2d625edc5a30c5d2f6631692e70c5525364a68394979f1b242ae4bcd861e06dc938855c978b08a45e182248f6b08a43da8224978703dc03b4bc1a25a102a5dfce89181e05146fd4b3d90da136c59e498f81e202923f1c7e3131d233e3f188ce94231f8c508493f8fc624fa49ec7e312791e3e3f1878e8d4b1f8c35248918fc622420fbc7e303ed0e6e3f1839a8b1f1f8c2c74b9f8fc644420c4c7e303110e9e3f183a68fff1f8c3ff4b938fc6421a1b4c7e306d102b63f180ac80cf1f8c03348858fc622125c8c7e323b52e3e3f18d04971b1f8c6d34b858fc634ea5b6c7e31bdd2d663f1942896af1f8ca164b538fc650ba5a7c7e323a52d2e3f18dd0968f1f8ca0143218fc60c8259ec7e323692cee3f18fd296731f8c970481d8fc6207259bc7e323c12cd63f1924c96631f8c9104b2d8fc6494a157c7e3055d2ca63f191ac96071f8c7f84afb8fc64452159c7e305652bde3f18ff281ab1f8c06a402f8fc600ba578c7e31f8d2bbe09a8dc095d7208c4554ae7835e4b72572c4d528ca4f7c25b42bb85762a12570c1b30eed2ae655c89ae95bb08d41554ab988ca47ec4554aa7a31a12da550c9bd18f62a8212cc3c904b12a963f18603098e3412551c0f1080919b63f1927f089e136c15785c30cda474a148c2491a3e0a443154aa198fe2a8a42cc8590a9a10bc2054a9f8af20fda54cc57b103111d60148474952b3e5c7c88a938946392a468c0a70f72013424247bd91a21ef44714a8f859e0482542c4d50c51191e32384f894ff0bfc0b4437f81fe44020abc35d06fd041e083815687bb12841ee41578942055a539c1b709ed29ae7c28ef50a6a3dea52eccf91ada122c6b94a578a0e154c28e4a5388d63f2a118c5e1060208c237fc6ff187a48dc7d1473185221cc237fcfe90dfe30c251bc2c912e128863d2909325d9124e9d0849294370bcc9774a13942605cc0b88d369427000c0b78c989423021497c43a5874a275c1bb89c6941f22ac45d85611169230697e88c113c5281e75681411b3527fe1268c9e93eb18a419c49e986c603041d4427f93d23d0c13f8f1093d309cc13c8f2893b7337c7cc83ed1f11272e07580e91ce5247648e84cb120126e61528ea8934b10341f584412192025a4cac07f00f6020465b498f9f8e12124bbcdc11c0a0cf46f649419282383c20b8e129283106c20a8e18927f178449ec47308e200ba49cc1af19dd1e3e2ed878e89d718ac2754447882616c4223434f81f60d3c16249318a1615ec252490b88aa170a483c3a3011923de241812491d313ec22b48dd95c22b7246cc42d07bd233e04392a4919701f484642fd833e0bf43e947cb817a034422f47838f961e0c46748c1899627ea45cc01323ad15b62b68002912318ac6e8862c8c7303fc22f46378c7218da447c0e101b23252444c44f10bb171c20280f110a9216e85692fe90b317642ee854a90ab10141328400908b05442b9483f818203440df48338aae141c6804831856e4c123c6c78d11b9158e2b1834090574674845869a901f1f2452b480b884e117a3bcc779193a05bc643460b802a182a279d0330e721b640db903b26f213ca2e6c1f9056e14b42e081f50b8e1bcc2e6480983320c72403c08304dd2016022826e9003203c4f047e9835e23da3eac01b23d11f2e3c188c083ef07c40fb802e8f071e0c46f831911851ebe08f89848f3b22f408f89de8f2f0c5418989648f2350444ca478f82361ffa3c6c1b712151e2e18782ea8f0b4d4c9eb478386260c3c46547759a7251046e0476f8ede39d42d78eae8edf16cc2d68e7a8ed31f4c81081648eb306cc862427d850209f476e45658aca29fc0d789068e6b23440db88e28e67378425947318bb2177c5de472b822642d2391c4bf086e03221cdc0fd07351c8614087348e2b17d43f446ff87721eba37ec413221d1bb62ed86ec8dcb1b9436246f7882a4a52304c0ff0c111bd62a28bc4803b03fc00e419d8066350a0b6c19d02d91bce0798fc28de3037490b46ed88e2503a375c5f520311b9694993b487eb) (ReplayFast.packedGroup 6 0x2444e84ffb81f24fb27fbd12d1e5932465a38c90934b037c4d24fb9828636e2707c1631c1d062e23e8fb903153fd600a8b9e9fe747c443ec1dd10f93fc618883a311013fbe0d080d49fdb074c5504fe988ea415a7f2cb91127d297e52c83cd14bd3f7601280270a2d325e21384250c5d01160228c9703a52a365368a8d079a29e2008c36100221bda134c04f04d13f6e93182909fab0c9ca1b478f8bba1e3a422c50b10892f2672b8dcd028a2f227e9c0ff08b1163e8b5858e9fa335d46fd8143181d1d2e2b0874a9b8b31642e346838d06208a6b9cf5b1eaa37146b947038e06089a7e6d43d0b4531466808aa0922b3144633891495d317948784a6194c22ba27e5c42d0c5123b621e843911d932063d2831c98fb320463e80029f934a4494f4def841a16246f74b3380062ccc0a18c629f8f02341de88509b67436c6d94fc3865e2fe27dec1990c5936ce85a862c9a5705a40cf8ba9834218b23d0c7a11a562ea40a18db296fb05045be4fbba3d20134035809f0802030499d4d3d8ada34f27d9cb9f26092a0e0138397284922660db88988b6f16042db4899835e22623c6ca830f19242e9f7890a918b23145b4475789861d5a7ccc1b70c8d35869778d60900b08844024f8b8bae1212748cc1d1d220514702485b835e216a5f3cbe7044d3dee1048226958f12240a188028eeb1dd45638b6898a7492468a85be949f293c6294f4fa81a1702412c82508093d0e84d93049e53490c10e8c92949f293c60983bd1ed9293e1e183b518292896a1c86a08e07012c7f1870300ed01be0378400943b287418c8315149d287650e831314492986530823512b13c7e07c86bc9e33102420387cb01f22e4a780d1a926513bd69ab8406920f1e0c188890711013146290946718a24ae2765c0d32695307e7c28f7b077a307a760c5330a623bc273ec0bf0182169a56dc28d058904c60988ada8d8f1b1c1e292a9185d34c607f82c4944f30747c083bb1ef11efe3df8a1f944e0c4c18a8a1e8d4308b4350822897af3eec5eb4b1d83862c72541c1b1035e2a0a58ec5e511aa2c72697cf1f1e66093c6694cbd81a632f268cc0cf017a0b12569c1511a5d04c609884bf15a52b6e0988ada929738341d98e14820b0de41bd894a800f04140034cf7894630e25c3cead07763a8a3bac775028e33da416c5c70b82114c2258299225e20b406a4ab5956a2e1a421c08d10a20edc64080031a6205c468c43e987d2210c6c24d319a620edc6994bff97922ffc1268bf097c300ac1cb4bd795662a4421d8a9a87c30f849d19174958f51045c34ab59c3a0f047064aad958e132c55d4963a172258a555cff903a51bfe37f8aac81b32f2c87580d9199101e603c8bd70a622f82318c63128b6162a03cc53300f12a761db8efe8f9302fc06781c084bb09748f146d58f921b5425f8a9c806b00d401980028dff2aac55a41d383a61bfa680cd011cf93ade1c484569d5f07340f590009d17122c7ae4e7d981e3d941dd8f5a9cf7456492485769cc7424c3d2862c956b4c6455a4ac3886e2b0a3e8c5e50fa1392e7ae8eef0a6a3daa717cffd26512ac66808d728e97179c3be874b06f614742e78d16955b2ab45584e27973e171a6d7ce5d1cc6122c6d74e19889e19b42814863805605923a3c7470ebe218c8e693d49c1f11ac6ed83650971382e55089be9bf321b42c888589bdf0a5c3154de989aa21aa33ec67d15ed376e23593f915f937461ba8726928706c44a14dc9835e236a6e3cff7002531ce63989fa9b8b1f341db8c0e9b77047c4554dab87a62ca26d4d0910f4a065c2814cb9812208d465c4da3835e368a6d3c315205d29ee1c4852c91b7236c0db890891ab23540d7934d14f51f1e19287c68cdb1354336444781d6111a1d3c025074d06e607481b890f7176443d4a7f833e29fa654c44f08110d3e145834e847308e437247318a1e32a217dc2fb0e6133b623693bc80cb018403240cb81ba032a5bcc5fd19d90e8601e83a084070734101441d853610721d3c019074d039e0738b788017061c0054007831a001a0dcc1870371240e63a909091ab23540db89029b4706dc4594d739eaa3d6c1d98f649ad33e5c7d383b7187d314e7bc8c1d076e3dc243ec87d07be03440958c5290f7177c43d94649ac3347c2a64c5181a23142112d40d0449357618c855c99d704d46754d5789aa509c404c8090c59354e09a89768a97180c2a542ef85920bba134c2692411152e2ce854a9a9f06c427c49f5884a109c4fa4d4b801a175c28a8af09a9306940d1862c9a87300c73e81471ad135060b084b8910700341578b4f0b81220644088829a7f0b8c35e4d3b859e0cb40ae83029a5f0b249394131899604c2691c2bf045a08ac2d08a6f852e170252dca6f061e296a688c4d7173d343e10a85c49a1b15349af84b30bae3f6a334c41f0cd1342e029802e9a0b006c04f47338baa1cca610c20b041921ee26a82fd0c59074e0e9887b18420efc6164d01a7e2302c1de8f56992f03cc9c14b3d801a325a362c6030b221b1443684db10b20a5459e832e99f304940014ccd8b7e454c2a64c6b8a4631aa399c5db09aa1ccc5424cbd81820b1264bcc9701a932de8fc915d0c5132a61c28524994b1434943836320d9327e2cb85be992f2e7c649c4550b8d324649e84b2990f07ec0f9802e9017465c4054c8386aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26fc491898106223c824c6ca0d125e2204790898c93b3285c4bc89a7141226ec2c18315183d24de1ba8265126e1d7e3af89d8926f179c68b90330ba21b0418b8921923e24dc80989208ebf27742ad89ae866f04b41718211066e17fc7868dee8d1f267c4fb82a312550cde30b83370d1e27f4500855b1c151a3e705863b8ac2155c5044337801a15b4096821504320cdc9828aa10416171c2e0820d18b20064016884f0c1e17fc6f39057072a3204138855711a90e5623f8396866f0034096821504321a3c2c4833705c6077c0168019052a17fc24a863b20ae32dc1ca883708ea15dc55081d315ca0e6c0cf8c44866f1a3c2c481df005204b410c83370bfe42d465b81c30ebe25cc4d089f111aa235e09a8b110eed1d7e0e18aa11bb2155c1388c808d1f007c2b6868f0ebe4bb43178a0b1406273c4fc8579052e142c106802d11ae12944f691d714dd129623484a48ebf1a3c096875f05c529be4ef90bf26b51d7e30b82190bfe40ac6f781df03c2213c70584991bb2313483881d28d1f04b410a821905c64bb431dc49522b213ec3a98aa08adb181c19bc2e3025b31fc7e082e1042a08641088309126a2f240969083066e04fc24443378422086410a82e106122f2409680ef10260cdc92e8af50032407c1068a6f15bd0c5e56382dd8ada34f216ac0190c7504b649a8fc106760b5409682dd028a2ffc40142dd926a3f0416e8e511cce09445ff8c8c85bb24d47e082dd1c9e094c5ff8c8a85bb24d4127824d17fe3222096c12d0f420b740a281431a4a309469442dd825a1e8418b8141174e09345d142d5926a25ec7e08d110d1e0b541068d471a121e845b8824d16e90b5649a8a0b0bf607fc00c830513260b2416e86c10ebe359450a82d5003d359603585c69a130a5c6a387a11a1216bc2e08a149a13370c0a38d089a8f033c05f813b002e027a347cfc109121a3c06790908d1f1a3c1064d11926a3f045ff848920ea033c106801920112ffe0269081024202fc77c4bc985c20c2449a8bc91f820cec10a821904222ffc01b8d651a2240f40a38d470d5e0c1482f812b1c0a37346f18ded05ce36b26b2cfc11bc224d26a3cd471ab609346b24de192f604fc09a8dcd1bc609346f64bc985c22f2418489349793162401490b5069a3f0419d8215043208448438bc917fe40f46f050878b1207841708a0b0422149c80f85571379420e170813512f540f6688814517fd407e170900198fe280a6f0cde3184a37b2688cbb91cae39e46128e6c970f2e1c68883bd07722ed2688ce9f078a2ec2686c015004e0e4a4a2c5ad088524f625084e08f330d2428144e79ec20fac66542d98bee0b649f0903c85570c6415540ab81560c643cc44738bca26d21f1d32507c623242e39325127a29f423984e71a22251410783df085a34325c3cb871771251653e88c9128a16fa6e4cd011379344646485271bc216fa239cd110a4e4c94044939508e5344699285db272612d2606d001126d11ce25a8473190d2a0659c8302927b232404485c70b7e435c2168de10a4a149c8a48057127a12bc80f8502927b344425a81f3127929f699288d787be4e4c216862e84e3235c13881b114f9236e46d81b11b922a020d1c5ff0f4a068c9764b95981230342518b949cdf47e48bb85be9903420c1da83c31761295e52b931e97832f041d441a3834632020ecc47503b1379e0cc819b25d932de8bf8cb695f313f48c784b4949b102c5268af887e340ac1f8857697eb39bc6f3814517e9420e74983bd175d30561e283b9182941de2ab8036a0e716f45c64f2d9e5a4d9a838cfff27d52f8600b8be0a0df02fc8b6504f851640aa6dec5ff209e3f0a533cd37176a050c6de47358e6a06c40d78a66a0cb214448483bb0119413e06884db1425159e1d783ad0182159a813c3d507593f363048b8c9d67456492486289c67109c2bb4225a80a089268ec535204d3216014801703f92cde0ea88010b020d2a57cc42f0a0516c63b78ead1d6616c473c464b8c36192a509cfcd0aed24265098e331426321468e48ed91c623b44844a07940e38720fbc1f704dd129625f84a495eb027c00b804f166d29962c1861a8c972be4532864b15e94136306941d0e6200ba825c583003d192e285864aa047408c93c46c78d8e4fca788c2511e2141062f389aea07f190c9ec85249deb179c4eb4ae1968e10122e7cd170b9e2b82278c4f909e2130c4864d559dea115a2b6c0030ada094c6aa43d583ba0f52676c1dd19d919e61bd867897af0dec4e047d18aae1f42047c5e5011d0f1e1bc83c710652b7e50a855314151d4e98287178722074a33cc3a30bf240446b38717097a1d4c33c86289587013c03546d39ff21b4c2034a57a13e295a559cbd715be2b0c559503b80a607f233cc5790cf140de0d09182a05f4c4c00f5029802a2a0a810c0cf01a216a2403c087100d407e07d8a10a037012c1cb4fcba1a606720c4c1891f9521ae26e859b10d540668a184068cc707fc33150179ef214dc7795015839e497a801c05322820482675cdd928c131be04883cd19cd31a62fe8cea988b02146224bf399da2fca5f2cc69024919a61468be4850b0a143344065808201923b6c0e90ed909c619d8c6e83030604138486390c64d9a7f9d3850c51254e285891588d2129243ec46b10fa24547f9489b92a61ca444d5001917e) (ReplayFast.packedGroup 6 0x3b8c5378a1f1dd2035c1f783611dbe03ec07b8e5b17a20d940c08eef026e47fc9d68ee70c4220d42d58fe68303104c4a241379dc6287c77483ef0116017c53780d7017a14ec1b88ee70806103422084ed189e3ffc43784a1095a31fc71b8f1b1466060409b8dd286cb396c3848659109a27621b0c05f143e3ba40608eed14de0a6c2d99159081626ec2a085c485ff29bc50f8ee901ae3bb40ce85b321cd017e02f8a1f1dd23bac2778e5b01ea03ec115416d94de3f2c3b5405f9dd6017c772836b195a05b472d80f505fe2b1c77342ff81ea2f440198a1f1dd21044537907b143e3ba406083e707de442c771416d80f6018c50f8ee914de05b43b6874117a203dc1fe8ede82db111c50f8ee908221d045e880f71dbe09dc1398ee11dba269438486f90cb20d94773836107d60ba41e8848b1c6e12846e982ff02d90d9650f8ee901ae02fc1b2919d1d6a075c8df8d1f04960bfc4f4809886cb0f9c1f78ee306ca23623a0c06d035202f44a544479dde111c76f80fb1cb603dc5e880bd0916233c6e9444780f6018c50f8ee9082229bc06b8279088e1c1c3a088cb0f63064452543fd8b663bb21b5c0f101da08aa02fca1f1dd23bac208805f0f623b9c1b58adf195a03b40788bd11dbe09e44d28eef0e16236432883fd15e92b7e7758a1f1dd2104456f86610e1e269476f80fb01ee2c2e72d8b0b17a12b7e775805f0f623b9c1b580b915be2f4407b80f51dbe396c13c82731dde3b7446c83e7201646749628eb51a9a043c0eb8d0a95bf287c774841115be3b7c07d8e5b161721340a38d4c95bf29bc4d2870b14ff19440ce49e982e238da426c06d017a27a23d8ca1f1dd2104405e8adf0e121be432c87b11dbe03c407d80f7195a396c1f592c5109927a683a858a8f63287c774827704e63b8476e87b113d23b8a3d8c7b10942128c53f8e3695eb054c7714adf94de287c77480d708820fac65680f115be3b7a02fca1f1dd23bac2088a6f00be32b407680f101de3b7c56f8bd100ba287c774841101ae1c1c465858b156b484471b49a594de287c56f8ee880bf287c7748eeb082229bc06b80c100f626946e9805f03221d0455a49a5943e3ba4775841114de035c06080bf0172269472d80f5178e2f4476f803300e619543878adf965e3bb2563cbd10066287c774841114de3c0a4d2c07b143e3ba4775841114de02fc563800b00ba00045e880f71dbe3fe477389a50496094c1278eb5237e3b72563ca6f143e3ba406b80c1156b1c1c22083ef156929be50f8ee9018229bc77683bf156b451c7714a6f943e3ba477283b91dd9292e71b92111ba528c68e08edc943f03e407f822a9407162c0a390e11a99273632891a11dd91a964e686a4909b21342c549d9a58a35324c6ce5b17a2252e2c588cf828e213683a8d4c907717fc2bb91690c5520867eb8f4e867f17ec18a8581067d1bfe2cf8f6a838f379c0e341f183e2079a339cb9f1b8919a6300849c871b50ec2e681f903ea375c2968a7b0baa0dd41c68309060e4f6433981251042184c334884d06621bfc4dd81d5107635e46bf83bd07722d747f18d7a907722043df85f90746359c6c98619142d1bfe19881251076233c37f88810ab60c4237fcd811af216bc37f83bd1abe08845ae48cf8696156c31d483b8662049441d8801166e3e143c1943f143d20ee6d0883b0af6007a426cdbd1bde02fc156935490770cc44408d7e8cd3167c3348dbc904329ec24e401180c6020400844eb9662233c27540ab8bee02aa3d6c3f908ae12541c8475f9ed23a2c6fe475998fe1e72324c5fb0be6292a31dc8ab023e26ba307d31b137d16c6261884d0e2915b62128a3088e7176c2ee811a824f120c09343a184ea094c03d8063081e3f6421c83a0866f0cdc239894b1c3911ce1da83b91c110cde70a8e11077e381a13dc135025b04b42b393d9075a3454015813d156904b670a813f0d5e51ac7518d91028e30c2059c5e51de9029e19b856d025a085410c8211016626a450589bd14324ccc30785f3142a149c00f88bd0bba1444287858327f6029c980847318b64c144fc87590366264c13d89ed02c6162405744738a5a0dd445e89cf0b9a1ee449a879310060f1441d40a78a5a0dd445e941314f6273c2e680a7126a1e4c4018091078a0ef4585882081670cdc0968215042202cc23985b1126e18ea2d8c211042a04b419b80b308e6086453d860d041a034c05f845b092a167c00f820d0b1202fc06780d3038e0ebc4ec85b104e2156c39a447383fe11cc293852d0b8e144424a838920de0832239c4731c16265c4db8969062a04d416b86490f5a1d7a239c4730aae28144d08973062a0e8c09a8b790f521d7e825925488e725d450689a3062a04d416b86490f5a430424a89f281670cdc096821503fe1d7c49b863b08e625d450689a3062a17042bc933f0f521b0c059447388e6155c50289a112e63bd44c644739c16265c4db847312d2263618a905b003d24de49b89b70aa626d249bc5610ab627f231dca010c7626ea3afc2110a5a08441d3820d052e08542e08211025a0cdc1d3820d052e034c2c4801f1f82085410c875f0a4e143c1d889d9126e09bc18383d311ee1bcc24c8503097a26342ad897524ee22da4c6c6ff062236ec6c049378bba0e9c2c4820d052e02fc00f8fc103fe2634057921111ee24da4c6c98d0ab6)) (q (ReplayFast.packedGroup 6 0x83406a81e103be178431093ee81b7036c06e8e7882e301349a1416d8a1a14948a385ea82a72e7c600414396421dda09cc5db0a46121209bc02d003607f2094c601273a210208cc67f0d924b3a086c5a1052e15fa034d2110f4a01a2083c4d5150a0a6431640f7846a0b2415540ef8bda1922072c0e5000103b67828fb70a6e3e8a073cf070a6a3e92072d45b1c9503666c28e9502ea335a04ac77b01ce1aca049cc4909c101b625083e480d34e9c25a405f89423f82019c5c7043a149a007c0470241002e2df886f0866209c86f400180be2f440058e5b0002003c77485010382070c3e48033195a4ea41f3830906aa0c1476f80690ed646741278eb5248a3b72034c00b1cb600040078ee90a0207040e1805f17a2065c6e981431a9a0d5476f812509063b8c4e6865a80bf003c774800b1cb63f8c3e68501093e140424c8f8b0c2500ce0078ee90016396c00080330a020702019d14317a201740078ee90de63b8c0058e5b02fe06540cd8199032e38dc7758ee11ba601f40a18d4d22fa0a2476f83e707f6038c13b8ee706be105c33282e8801f00040058e5b0066003c0df403380663b94005805f1cb5003e034800f0016396c00081bb00da2f4404990bb24ba353400b81430276374a049c0010016396c03481bb224d01b6893863e80d300cc772800b1cb600040e0805f832e374c0cd94428067003c8a1800f0016396c02f8d4d217600cc18483808067003c0058e5b00be353485d824b17a200cc771803901ca01740008dd3223e3bac77684110322449c0ca81991c6e3b8403e80691dbe09dc9df406984c209f45ee405f8016396c02f8bd08067003c0058e5b000200cc6a6805f828604fc6e94033a176449c0689146801f00040078ee300be374c0198bd1028623dc6a6405f801604fc72d40438212049a007c00f077e3bb2007ccad07de0dd421a800f0086017c04484030fcd017e14d8bd100ba0fbc01f80df0016396c591805f02a641ec32786550ca213b432c870f0ed6110c12585ab22060d3c0bf8ee116ee512c12a4043801e2f4476f8cad14fe0fbc32d870b0ed6467437e824b049e3ad45188eee801f32b403480150092011c75a8d4d1dda146c1f7803f0016396c00093d300be01b434c86e9001e010a036c3ef01be002c72d865b0e164544220817309da046471b4069800201da02fc41308223bbc5a58eea801f003c0f7400b80be374c0a08d4d00162f44000943880bf002c5e8800128d204f2019c04b178a08749e9400b80da06a40a38d4d0d5e162a000c0bd0126000465680ed131900060838eeb0126396c50f8ee909de104453780d700f6017c22087090e0e1c3432c869100d206e404a8001007a00cc0058eb517a2087476f829d013101a606c8d4d0126396c03480bd02e2060206cca1f1dd2041c77580931cb613bc2088a6f01ae00ec0ba81851dc603649dc809481b301a450f8ee901820f9c1f591491dcd024e0498d4d01ea2f4409b81430272374a049c069020e3bac1478e37031a04dc05e80bf01822ca4656807b01ea2f4401980fb1dbe287c77481071dd6104453780d904ee09cc77082fb1db901a608381370bbe128425a80bd00d232b407680ef131901a609b8069022e02f40b283011dba01fc17e8ee104fa041c775819301262f4407a8e5b02ea04a46a64093943e3ba40838eeb082229bc0198bca80d3287c77481071dd604dc53780d702da32b403d80f71cb603d407d8bd11dbe0174019810d0272374c19e82331c6e08c415480931dc201a432b433d94fe19ea154c2fd026d04e60898138821b041c775818d0f6103de0b68cad143e3ba40838eeb082204dc53780d709de03dc770872b1ba606140868ee2830b0fbc9dc915081ef041c7758a1f1dd206a409b80bd030a06e419e8edf01ee162c089813a830b041c7758187143e3ba4277841114de1a2c34a81c90e1e13443c086170c3216ac8cb8eee82db287c77481071dd6104409b80d701da03c40778bd11dbe396c02e816d0e563b8419e827703721a2c4658ab482db03bc076858a820f0aa40b68e5b026e02f40768cad020e05c40ba8e371a9a1f4c094c047151d041e0948ee3143e3ba40768cad07de03dc76f813702da396c0c28a6f22a2195c33086770e1e1bf477783610e560bf431a8dd3020e38da1b0c0f71dbe04dc0b68e5b0bba176405e8ee106b20cf45cd8dd305ff04d4461412982da396c17f8bd1009603b4656812901ee04dc53783610e5604346e943619dbe396c770835921fd04a60b881751c6e35342418128830b06140c18ee10e56374a17fc06d05532c2c0b6c1370bba176406080bd01ea2f440b68ee31736374c0a1906709fa3534241886f093505b605e80bf01822ca465680f517a202e459a8edf026e17742ec8b9b1ba6050c6a6816d04a6403475a416d943e3ba41f7816c846304dc2ee85d90bbe02fc125824f04623b72086c137021a03d41548e5a821b04dc5e8814302190aa60a0810d9a9a0434093405f80be287c77483e706c906061548e36826f04dc07b8edf14de287c7748eed0b66171c4dd413786c232b450f8ee9026e3b94207805f018202fc05c8bd10302396c59a8edf05fe0f9c02f8361195a287c774836587d63b9c1f794671dc506060d4818086c3017c07680ef0303396c5018bd0826f04dc1b58cac826f030402f8eed22ae) (ReplayFast.packedGroup 6 0x5bc7418147028a35bc5f28df482df31fc11c8a0b0196055c464845501520b8c1848c530c1a082c052820d02de3a7429a8e5e82df032c006845505c6002c226849d171e1754292830902ae23240b780b719c905be0c38239019600340ab88c908aa11340058b8f0baa314c18283510c1a082c2928247041a265424e80b7198233743c48cae8197055c464845518fe075c00580a90b5605bc7d88ea91872061c02e819d0c1a173415f92f1014a3d147958ce7049e032c2648950833b0b8c0f3416f83ae002c0f78c3f01522ee40ab8c7f03ca06bc546816f16d20a4c1848b4903be06720b7cbb9023a05bc3ba932f174107be63f81d7001602a40f7811d028e1dd4758932f211e38d20f7c0a903de34e463f8157052623dc42082a51d36314c54883b71d4507be0ab8c7f03ce11540f281af151a0c141a283510612079402e80810b56029441081ef129e2b0455d8a59046a34bc1e780951e2507be02e808103de2b544af83cb012234bc04a8cc483df297c1e68cb912a1079648b8901079a23c20efc1e705c631fc22a8157014a23240ef844d001602a45c785d5093a149409181e483cf075c0ab88c918fe02a46078e891ec2051c6ba81dd0526332c091914d1eaa35cc1f68a9083cb34e405b800283c7501c29341d7801602a4794852d1fc6140a0cec91d12c60244556400b833a13ec2df84330b8e055c24a800b0252086c86f941909b63fd20cec4fb0b8e0b042df84bd02ae067426d81d704d2171c2df843309b62e7c15b81572746078a0cec60d0b8e0adc97885bf08663b1487e90df0342069c9608841041e455c18587730605055e054844f02ae509ca18930924fe19f20abc1572582113c0f2819d071a507404f41e582ae02a422793092582101421590de82af02a4984844f24fe3d0c20283d7085631ec024930504ce0acc18540a98a02171c0ab81fb04ba173415f81e501f616fc86b80a9061620fc50880671502506c24e41e58a02171c27e815724fe21d410d800d0112020c0428f671eca3d8472084e7094621820f1cc7f03bf00343eb87c3111621946378872815314040ef84fd0b8e03ec2df8c8325ae21bc41380a883bf055c2ea86130a0246f20abd2c102ae140427e85c7190603ec41f81bf1bce437a0ebd2c10af22d3c93f8c7f1416222c432895310e5055e0ab81d706ae0b8a0ebd2c10a4e14b428891310d41055e0ab8353033714b42e38fe30459055e2e08c932582055c0df84db033247ca0abc90b015340840df4073800635d42a88d6f1a3a35b2029c0d1017a033c0cd8a112511013e07882268093078c0ef837100e60c1c054813705720f6425e81b503ae0c142c78157101e44dc0598053009e015c0248ca9081210d47fc81e51086415445941e5a0aa26ca0ebc1d725e1077e0f18307015206d403981371112217422581df08d6078404941e380e60c1c0548137002622e442e81dfa6422b0c20340a9815221d49b4904c81530c1c03981f325e202a4235837111121262054c73100e607eca118b39209a058c25c830307b2069c5cf94210ce501ce18380730a4e14b4a0e85db0bba175428892f128463f940b1936909720c0c1ec8487034e389a039c30700e602a410583f510ba31640dac0151c4a2a0a054c073060e077c44486ab036a0b04158885518b2112c0b081e3015212da0dac30703be01cc44486ab0b82171c0da81e318b20a5c113863f0e06101a0f1c16123a235020dac45316060a6425b816118b106760788eba80e7077c04483d907b6004c257815700e6006416681e7150213fc0d38b9f0b86113c62c832b2305055e00980890bb20c0c0d38625173e079427f85c3089e460a039c1df002612bc18283db07b2022418381e30b1e079426b81a7034a0c0c5408c7f058e17740398157033a012c83683a9042a184c6e4419d89ae055c0d284090c7e1a142ee906d042a2eaa0abd14d0c124df2039c0890dca14bc1ed83c907ce171c2e083fb07f2453483685790062127c0ff8c7f0b56184c24c821908ee01cc0ab873b0ec21ea40ce93d51136256a0cec9610e2a25520abc6c3124101ce4018037091207bc2b593dd0eaa1d6c3738655033a01cc1b981b50542055c73841ef949e0ef41e18c811e463b3c72382e71e6907963398b9f1bd5078e9b8801306e20f6404483c9060e0c142f082f103c2437c62b81e5086a315c25e81e283cb179458e8973140a0c544d041e3a0aa007c4fd851f13e5078626f820b0ce5077e17c830703be4bc411f81e503c60f64043801306e207bc0f084d71f6507be26f8c590b7e18842f041e1860e077c1ed801325e20f640f085bf21be15e40f283070f2612f48368c7f0bd21804423861b1431078618381df00260dc497883d907f60fe493181e10c02127a0f0d2f1047e07940f180290032021c83085c1086a12f41b88b350bc204848f880b30c0a18443ee81e12066415438f88f5234a24120f0d05511c5077e18382f305f212e4235847103be1014203844f08960e5c00c81e083bf0c1c17c82f303be027c42a8019089e112c0f0d3ab0972175c25b862b15fe033c27441df81e2114c2e341c1837a06ec7ea84c701a906e615f83590b8e170419482990c4603e444241978bce25b20c9c79d19f10636683853519e506161df8b5e8303047c4b64175944e30547ba83bd183105ce04282970866))) (q (q (ReplayFast.packedGroup 6 0x67ca3284b71bce31ec436907910de1bb41088a1b00d1003e93e84d5001e509c0878127020e17fc976943d031216f422a8885033e019a0c4c4d5020e003ca13810f1425055617a831c825704ac472890e8257155c2ad8910820f041c007942709aa12748eb848723e1049e0079427021e002493e84d50aee2a1431785d7096651948ff819f05c608e41bf82951e3e2e4a087c4d50842109c15d4107801e509c26a810f2612112408385d728ca049c317819f05ea04aa093c00f284e043c26a93090892041c2eb84b3090e284c3e68009233608f414b849d05c6075c1114107820e168c542410f801e509c0938a85084e043c5724127a84e13542eb84b303ba4d9a087c00f09aa18b40838a85033e31142d1406789aa4c24572400f89aa019c0878009001e20242eb8af8801f13540aa85d7096647fc03380d9021e003c004850105c6049c5588ca682ab019c0048107150a20fc0928bfd0b45036624a812480d309bc1854067a4fa1354034815501b21254988865d25da39ec2808067165a2a8407a875281b300240aa8c7f09aa282c06c8199037a2a140c485d70966004c8ff832f052a0b8ca2d8000837b03640cc800902aa49f42cb8299169e2cb407a8d3e8313002426a8a850bae12cca3291ff24220b8c3af40d982aa1354316862f01b2175c2cb84b328ca004c8c7802b260a0f7a0aac1550312135431685d700124beca32418982aa135431685d7096647fc9768069001203f407a82e318a105560c484d5037a02fc06080f5142605520dec199001206fa0c4c00901f6459c06cc0fb09aa18b431785d7051a12cc21680d880d3002c00484d500d212cc2eb810717c62a12034c009107e01a489291f080d3002426a80690aee0b8c54285d728ca31fc90891ff0f3a2972034c00b085a01a42d14155801234fa06cd27d09aa2844033815528c901a605f916f001349f426a8305031203640dd8b57038206f40348aa701aa4bb4316862f0b32175ca329191231e005c01583df0e5e1274900800906a63f4206cc18906121354182942701b23fcc31783290f8e38e405440d9a84e062418284d501b202f471c80a915c90366a13818906121354182927d0f8e2e3c97685d70966519406c80cf0256121c242849c81b313540c4927d154a08f406c800b0b450366182887d24fa062406a9427060a036463a423d89aa4c242d1418989aa0c140688189284e1084553418990d6034406080d309aa0c14553842d08524d1c0c4862f0bae2be4014834d0b1208e6072823198fe282a0ffcea31d360edc5dc41ef8092371a0ebc46b096a47c442b9342833b16c40abc57d003d036622684d515ca02a40cf92ed093902a6431918c8017002c0ab80d9015212cc26984d728462e7c27d85c681534c94054418d8a5a14942878c8681b311ac8f540a982ae02a49c993670a0502de05b8417083e3e7a05bcf9b08323ea2005c0b703fe12540ce852701b2055c086823d0a42078c11c839306b608c40f781d7001602a428c85ab0246063411f83bd1a2508fe1ce8569145e04d44a0418d8a6a0634693814516a908f60f7863b074602dc0ff834a8463055c06c80b703ae02a411884950eea08e6807813c846718ec1d1834a83ff055c0ff41ef816e055c0f781ff892a04a20f7c157015202dc0eb8c53046212540ff80d9201e04f40f7423181b2055c09141ff83ae02dc629815701b202a424a8b611a66403c09e8c70833b055c06c80b7092a403c09e80d9016e12540ab85dd0baa45e4028850f28661434321860703ae002c0548775033a000c9668d130a3216ac40d419d8152075c2868643033a07be0ef8bb103cb05045bf41df828e3ee20cec5190152055c0eb80b70c0e036424a850f286617742ea917900a21dd42d5819d028e0ef41178b32833b02a40ab81d7016e144428680d9092a143ca198775033a14d429881df02822e949f38bba83bf2e249f38b72833b02dc24a850d0695046664d8c950916318a06cc0b70016055c29285d5047a1254309819d089a115408c80d9287a4bb41a292f7024a0c2c1968b3d01aa1fb46cb40d9a5ee02dc29688410a4a1754309819d043617048109091089a4ffc08c849502ae08f4629860703ae02a428c85ab09da35dc0ef81250eea1e840f28c810a9203641da83c318550796092863b000608bc5b141df9efa305c527822f199d046605b85250baa414497b80b70a5a210429285d50c26067410d85c1089a314c0eb815702324ffc0f2801f079a27bc4ce89b103be25ba0f2c96b13a226644d681df862a293a08cc0b70a5a14942ea861303be008c0ce845504361704005815725da2d3c19681e50232007a0f3c3a304f504664b58999124a04644c141e5803e0f344ce8929130e04644b741df816e14b442085250baa184c10d85c1092a144428785dd03ae02a491681fb190e0da437d8e630ee902de05b819d8152002c281416f9b2e36541e28b62816f31fc0ab934f016d032e1de8d82816f12740eb8157119205bc0548bb31812032c22a8c7f283631048a680a118562d0c0ce83b5184602dc171419d91ce2a440d7809114d20c244a4416f8196055c4648c7f001602a40b7819d1d4e077ca0d914d1d3a0ef454b84cb156d077e092879d1a6906760ab8c7f019623240a389bd07860ef424e941b229a3e1c0918d8a82df032c0ab88c90152) (ReplayFast.packedGroup 6 0xc1c00f822d046b06e43ef422d810201fc8f287650da201f48f787da844b06bc0bc41bb800a4d220dcc1b902f7204424a87eb0f661a0c03e807b023e05ea0dcc1b9060a019c3ed881700fa01ec3d987d9217a06c4367868702f106e6829881082070c14081419b8f9a3f8c24241038f6e0afc2e0819b057e06e42c985950b8e03e406a81b902060afc3e6914318fe06ec1ac819f0fba22f20dcc19b02060afc116822b0f6e1b948f685c70a8614f40dc835916da06ee0dd849e837341fc1cd8bab03ba049424086a48337348c08182bf0d5a08c40cd9243214202fc06080f90372016a0cdd1430612089408182bf03360c6c63f829d1d7229842ab8a55046a2aba18dc72d060331fc49a4103857e209c1848d23044a159c8a1946b003e0c044b4896512ea040c48f4301826a37946f98ddd18da373c12783a3124508963c9822485ff46ec3d942fd91e229b40d98abc800f1f746968e851d0e323c71580071d050bee7e48a6685e70b8c0e18e8905df31fc3c642e981c24b7a089d3a702261782173c0bf21b90b660308cc28303060445242d3875a0ebc0168886858f0f541d442bb965a224215cd06309090aae03b804b09090aa62a9855713750a9613792ef044d0a8624a81c2853b25242ab895885334984202429789b63ef4a18428d851a413a14ac1b105fd0a4e6f390a6851f1ce48ee42899bce51b213ec5ff182109ee44c8943112909de7e483c5077e2df45af4267823239dc1278e691cd6122c6d8426180ae44da12ed3af04b9097e47d825d8e721ca212ac06708764e942e49054848f46ac07580dd1689073e13981cf246507be41f81ee847f4d1c1ef423d809233b4900838903c23eec78a806e824f143409342399636088e1bc8bd6840b1804308903f1a0107fe09a8db883e332040ff41ef832a36aa0f0c1ef18c9076e1b383948393155c1e340a781a2029a089c113027906f663f8a148357008c416418990ea32420a9c21f1009029e06989f480cf019c18480a880cf019c05889f7014e27cc054943b13e215844d94067831202a41838067133e25c46d181c303462bba033c0a713e602a40a9899f13f625c418a85f7016227dc2f2806682a750ec4f840b1814e27cc05487f90dca27ec4cf83071b4617d44c48a9f2189029e0c48153016221bc29780a9014e06ac0de89f70ab626ca0ded2f703f20adc38141ab93e2155c4d940b181620c1c05440b193f6267c4c480b112e228dc99f87a90d86369a058c989146e267c4b889fb062a17ec0a980a90fe61fdc2c085850b0e14cc16c8315049650042b186c3030e1b6c05890ca831331fc4fc415393660e8c4b8852f04f5049e3008ca50a5102a663f89f9024e24ac05489f702a627c4947899f1b460c6c96e415590de1bfa0a9c97102a627ec00f80a913ee31fc4fc8127251e1a3c9c3899e82a731fc4fc812710de37542cd816c824f27cc05489f712e204d409389b2815331fc4fc80a913e6054c2f285e713e22754a0d844482a702a44f9815313f631fc4fc928f12e2267c6d1937e82a71fe437240a982aa27c42f281890152054c4e281db136502a64b885fb003e142c4fd858301522304532415582aa0626459943f13a9055663f89f90c1a4bc44b8852f003e24ac3fc941b282626cc73781350746055411a8989060a2ce44cf81c31b4636e4908816fa1260c0a0aac971026a1fe46ef8f172422424c51082e11e3a2a04639415398fe27e40aa89e3003e22cc0a9898902a2142c4958971146e17ec17786cb08d21d9a0a9c153060a267a0a9cc7f13f217fc9e087f902a60cb462c816f193e2e7a0b7c7f918fe30044fc415392e217ec63f89f902aa278c00f850b0a5e1fe481592ed276e15e40a980bd1bce0694234816f20e634544d98557074625dc31e82d31ef105be42a8cb11a0a07ba0a9cc7f13f24edc3fc815282ab17fc3fc80490bde414c0f0831d025b30dc24c41278ab60e8c09640a98f2a186c3ae84bd157215c2033c15720b101666cd83c11b1100c61d893d90a1e1492007c6010c2621042f58363088900261d1855b04f5001626a8009001e180c18f800500622bf2002c005093900c60cf8154800b003c263927d0c0602a443d840b1bd2167402c80d501ea2ca426a831f0736019c24a800901b2288443780310e662b942f0854f241a12c4108826f062e214c0018923118a05bc49283eb000a2d92018c00f001213546f4849524fa131c2ce805901aa019c0548603063e0e6c59480f510f6102c06c8d57144214549b482e501ae185c27683e7060e41341218aa103a61b1c8af923f006230f4093811482b700dc16e812f963615840ea412789420c5c4298003118a025c32b86770dc6072409384b103120644097848b02b6346a0c4cd03078a2d32093d2bb02de134437b819119fd02a6007886f00b249f43018de90b3a509c59d87331736131c26a8ae501aa03cc07c806701ae125418f830d001221ec05485e11e5a293490682e5024a1bb4108826f024e0c5c4298dcb0f42062409a8197040a24ea0c4ccef19ea33c44a081ab2029049e13783171125019e07d80ff284d016600784951bd2135418f860310da002493e80bd1bce31ec0cf9465096e176c2ef9079046e019c00e826704be07c4092893f10de088402c410f972e0ed45cc4107967e0ed45a040678012003c26a831f07ea)) (q (ReplayFast.packedGroup 6 0x49a058cc7f141625ec09c935b06ea14942ea8095007e4c0463f800b0c1a4bc4058801f1352204c0c6846508ba0b244c98d3b117a2e7c9b2923a827300fc086cc7f13bd041e04a80d5169e1704145862a81e3068418140bb8b7a03fc3158629034e0a2c2b68e2509c5027613480f124ce14b201fc00b007e127a04ac59718aa45d2040c2fb0eea2e1c1e283b903ca2d8201fc00b010202740e1886f012a0c2c9e0803f08fe23dc87d92f10176041c1108e6305820c6c2df8775001a317469d8b4e820f002c9f682850b8d02ee1c7941b001631ac10d9417167100fe040809d06164f0400581c3283630a473d886f012a12ac30385ab0a321494296852b0bb604e423390e508c2043410f821b20124d140808d3b27da171c6ed8bfb01ae083c01f89b1097e1cd41338946807f070c0f8827b030e02ec157803f1e823c9c1278ce2807f4b241db81a5007e2d2205dc10708360ef41da8bd517d214d405d4107844608f412781070786335211ecf3507862fda111cbeb07863c8a107c1c3023235a40f8827b02be3c94670824f1e7d057e1de83b5184d04660e18735176e3ac41178118812b027411e830a8103180c2ff8c7f14161754433941b0a4a149c737837502be148404085c10b7e086c10740818c0617fc311800b18fe282c2bc80810b2e16ac111919b20d227b463f8081003e0e8c28589cf122a1c8c43c84690ae6128c2648f3b1ee6025474e4081955e142c040415f8baa506c293852510ce02747128c871c1e0c2a019c527001608747fd8032813b057c2ff809c82bf098c18f8389070e002c3f282511bb617bc18282ff098a057c15982d9005217049f685c70a461664142c0f9105109461428325050a0ca400582510fca1b9419182c30b8e03e41a28d22864703545a780a70b7d0a16131800b07120a1218fc3870bb611bc29383050f6e321a17fd30b068e29f216cc389070e376c62685ef022e449426241a580c20edc20d835d17e24acc0e881a4855f3bdc54e8bde84c7002c1319051093d0a1631690711d89098e2ea852484a3033c06983270b32388a107c20f0b7a0392111c5c7043a086c68041e7937e0c644c0407b80f60b6204ac07b0129072603d8868838f01ec142406580f601920d2c07b0c65062e03d90d8828701ec3cf412180f63f6206dd0d10645028626c84ea813b002c24f404584460df2011c5ff0c2e094404e89b105fe02a43098221058239ec02292ed0aee036c2de8b4f010a00540118083024206fc83287ba808b185c4d8825105fe02740548e7b0bfe011430982210582050c24a8159038e41cc0e98b8704020cf442a80a0828717fc30b82510a3202744d886130442126427d82ed0e2d02a64138215039102763f88143013a185c12889b1180202a441989c281531d3439f8719008a0bfc4ce87f1013a185c12889b11802270c1bc93e5015212540c589d28287279c04e861704a221b42c88bfb0b89027630b8251136202740a1855713cd050e4b786171362094404e80db25da06946f382ff1aa6079a06dc61704a2027417f8045034e0cb42bb857913ce141c494896f133a007c4c382c915b90276131886c808b17fc828861704a2011406d831f055e379c37289b1013a23f447c88d30aae39ec1d181b71d4502760a1861704a2027437992e8813b01140a1809d0c2e094406d831f055e379c05e86e5136239ec03b81f1067b06c40d78a748287185c128804501b60c7c157834d1bce034437289b1067a0d541a8835718fa0dec4ea8a71159206cc2ab814286af0d54092435186a226c21aac40719da0f921a8c8fd11fe1f44479434d833e0684976433d8c2e094402280db063e0abc0688cb1086a17fc1838d2b06ea379c37289b1067a23f447f85570e4d0cf64d885ff0bca0cf46e88557159a48ec53b433d93624f64568867907462b2c241808c863f020c044800d10e2374420342af8c2e094402282af08964ba2157c2af1801036e2ff88371c3219b406d927f1bce50f406a41c98bfe37e2050c8fd11f2072447540458c2e0944974831f093213ec30b825108aa146418f83910bfe4bb4a1e886d0aee466c4378c530a020c1c695832b024a26c40a988b110860114050822700321622195cbbd08ea092218fc31f092a4ea218fc5ff05fe2fec183831c863711649f5931085ff185c14c42ed906e113c93f9305052e2e7a174c5ff0c2621b42c884fb1a1e216214ec71d0d7e17f409a849318d102b60568b8c8533414c4f7425193d609444e9874b136109464f5849513de019c4d885610bca4e420f3ca2903ce29da11acc7f13d9089612782531d79075e75c841d04a23b0a01cc039233d06e62e8861e82f710947f740db88aa026c14c4091939e22f4048893481032a4454b8aaf094a2a6a03fc2e901b6327203ec3890a5a149439881d71f7501ee63f823500fa1f1403d817b0f6606bc033880d05fe1a2434387430dbe4e3414d91d90b8d01ee3d9807b00fe473c35386dd15cd01f603e8081044a1a0439291cb03721fba112c23500fa01ec11287b2837306e418387da83731ecc14e81b9000a019a0dcc1b9102d0a7611a807d00fe46ec34090a905da0c340dc8811102e46ec344874325da08b625e83428373007c18381b9045a01f403f87db23de1f7a116c22d0d9a1b3c3b18687236606e43ef880d05fe1fec0058066845b) (q (ReplayFast.packedGroup 6 0x28600284db01410a7e04d826f092a02fc00285ff05330c1c19540f39e720ee479a409b892a450c04d80050bfe0ba414f409b813612548a182a90722023c079829903a6131c73d42a9800a17fca1d829f81da089a14cc08f22860e440e98185860e04ba02cc0590d2606145b2405980b22da2097c5ff1781026e4038831060e026c184838d025e0a2e6f381be825f12540479143000a17fc11380ed07e2398c1049229144650c437981f1050a0a2c09780050ab2008a145c9d7133615843f44285892a04943ba40f389f603cc719845a84d3001401142638f5e229a128c067117a38a44c941459c063a3c0a28c1a847b41d409d846f090908d600c801b0a2d08be21182c68447119c89b421d9562023a102c55b011d07ae1bc808e83cf10e404741cb86f6023a011c23503ce267445881af004625bc09a849513a6072c9ba8822804707ac11a8007040a22c403389e50366179401189ef26fe25ba102c1e7133907ae03388b112de07ac0f3899d13d606cc10290330b92023c21e864703ce2674186831513de4bb425e93a4840b1b6439c8341061a0c544f789b113d64bb421e847a83d7079c2f188b118fe29e45678ad725ea26c20f3cc7f13da079c24a88b1287e274a0f3c29900ce25bc09a855f060a261a0f1c0f90b71054e2a2884a823314d4118408f994e046404789b702a626fc70584c702da209a0a9cca70232054c24a89ae82a7054c4cb89691156077e0d788231c7e1f020a9c9690c2e0c140f389810aba1b043898aea8233329c08c928f132e077c0a989be83bf019c4b481d7836e1d5a0a9cca71542001c2ff8119108220e46ea86f5194904664db808f811e0c240eb81df1376054c08c860f132e216c45541df994e001c9d789b483af04640a987a703ae26ec97f8311060e023a0ebc119011e054c1fb857924aa0c1c188411982a626fa047cca70232001c4dd808f12460a8c0a98969067e26fa08cc9b5011e17940a989bf12464ebc3b887a7023226ec15485b68233054c4df833b0c1e25a492a85790d621702047c997011e26bc08c89b502a626fc2f9896908ca21fc1648305130104664cb8ca7011e26bc08c9050811f054c4df8ca7092a019c0478007137624643d5873f0e5222aa047cca7132e12540338153137e26d40c6808f1375054e0eb852f03be078c6538aa1000e17fc43784951bae07d40fc92f7071a398c0e18def09060c1c14881530eea089c62e82ad08e60d347e141e383ae265c4b48ca7154217fc297860d1bde39ec731813503c62c4c58b85351629077e0eb81df132e41040f1cca71542001c4dd892320661b6496e81af1155077e82081d7194e2a8400385ff0a5e07e497b838d0c1a50641ba8def187a0a6c1568bf9061a18ec7ef88c71335075e8298ca68313036c0334187918a31dc43b417583d60a7c96841318bfe125a08cc4650baa4cc468b40ed9fd237ba051ceb903ae27fc65d409d81ce03b203ec42d00c901e68e3862c80df131c7ea860308a22cec26d8b8e80cb3fdc1f2400f915a047c4e0400780ca001c005800f0ffa313c8c18af6801f003c037902123d901be00381a703420344061800f0c1a1734978806f0e625074540830a80df437c00584591fa65022018c18714d5001e01882bf0b9a001c0378049061501be018806f0436184c2ea8525000e07ec30681890062001c15f800b04461262037c031000e0afc0058499117229ec111400780de01940078c53000e183401882b1041a0b0415f85cd00161264a09807700f2007403e86af212248049d4407d80fa04c43188e17043614b4241877503c6077c963407d985e384c0a28ea080f300c4160800b0932504c03b8065001e314c00385bf00f2086c29690210906424404089690daa04d4709407980620afc00782c100161264a09807700ca314c003829b0b9a184c2ea852510ce120c04e8bab24220234102946f0f7901be01882bf0582003c037821b0c261754032800b2352126486f886708b101be032800f001614b48d4849921be0e2422c40078062001c15f800b0385001e0038031057e01949c4819f01860cc415885d31d960e74160860d0b9a181c00585190b5601bca09941b15e22bf404f8b39005e01dc08c811b090601f47e981d280cb17340058250800f17343068031000e086c97892d70bba14b411092ed073a0ac4007820d05820afc303800b0a3216ac24c941309060e2405183e323ae05d47f8830324220464040801d00f20e7c10e8edb1c3e367c0328f08843b0e741de81e280f30e740988775077a01e20f1c07902623c2a0bac39d02e9001e003806e82eb078c0ba801d183e061c098823c83c71b5411740078062184c2ea8527043a14940f1839d05820afc2e6800b0906219c05183e31756484484893a91a021cd4003423d98360ef47c1406f80161262018c06f0b8e17042139153108200c2037c5c700de4c949b3806f0112171c00583f9093218342e6941315e201f4242406f907208f49b585c10b9a002c24c803f27de01bc9f6423d8b8e170421385cd001608f483785a904a300fc24c423d80160e2424c41198daa0462117ccd1183608bc7c14223a836475c57e83e30956433c98540e781ce14cc2988efa83134da40c4420f82f6068457b41e58b8218ac57d8628834b2dac5ae861916cd06361708102830f3b0480b41398432) (ReplayFast.packedGroup 6 0x8c40059001011e20cc3a2872517050bfe1f3800507c2008c1e680090016400404783790dca00343058f9085fb10dc04742e9865a04c408342af85d240d415742f18016411a176d43b0461094663f8250812331fc04842e998fe0bf216ccc7f0c95064e63f819285a331fc9fa42c398fe2aca15acc7f0c6d0ace63f8812856331fc4e742af98fe29b2156cc7f11e10aa663f891a853f31fc451429998fe26a214bcc7f13250a3663f897a84ef31fc571426b98fe286211ccc7f117908062ab808e82af31fc50c81570379076e7228f8309463df20ecc46b004506ee151855512d9061e16885e0830747c4011415b8966008a087cafd0045041650e8a5a81e70ddc04740e99f5a105405b40c98b22170204dcec9011d01d608f937b1045013e01487e28013023c0878075009e074c0278075001213f426c84db021e023c24a915522c64cf43ba82fb04ee0f141df8bae809f002426c84db0d5a013c1468b80809f0324437821f0d5a450c03a804f0012043c0478495013617fc8ac8ff922aa3efc82882190d8a00b41b7933d0a96090c0ad8298819321bc10f914300ea013c087808f092a026c0af80e9019204140798f471db233a40c186b9043207347824183809e043c1f681bb1f5d03ce027809b011e01d40878925076a06ec4ed40c981d2023c0878075228621bc10f815f009e002425e809b000a008c7ca8f89124a03cc1d180c912ba3efc4ab40f38ac2155c49985c50b2203244ae40e9892a026c047810f00ea450c437821f02be002427e8123009e061c07980e9124a0ee466a83eb03763e1a074c86f043e450c0478cdb1da63e34074886f0432288477b833703060e820c3c3bf020a0ecc6718ed71e820fbc35c81cd04323bfa0afc15f030e0efc1d98ce31dae094c7a0418781e609ac1dc8cdb04a63b4a0afc15f030e0ed479b8ed104a633620c3cf471db2094c674415f99be3cf41298ed48247048c74f8ead076a3a5a091c1231d360ee47494123877e0ecc75140ed8102023a03ac009092a013c80790db22ae13f426c84db097a043c04d800501da02fc80781670f7234341c8800702464dbc04780230bfe01d45c0886f043e0864652824302be11a40ec8925126610e4484415f85ba00dc1a5855b03a903b600484fd009e043c24a900f22ae517486d807581da023a027c10f0136013c05f807504ca101403a8009000a080203ac10f011e10042048ff92286074a027c495021e002426c804f144220bc26d80d509fa023c03a815f155610020afc12522ae020203ad14300ea2094204404f801213f4087808f092a00140279157144203b48a183d681db0494040404f8012043c047809b0812210431f915903a5002600485ff0aee18b4087808f009e074c218815f05e2102a027c04f001221bc10f852c8013013c43785ff20a2001c316810f092a026c0028503069e20248988009030e084496080ec830f30f417891788013001c0478385024a111481f818703aa0604004834a809f17fc316810f092a21bc027886d1cf60bb41c882a8809f21bca1e85770bfe18b4087808f092a026c002804f0982140c14b834f22620164108884f01da0e9c0c384c70486214c594815a80b330f411381db226d013e2bb810f011e026c2ff80590c7e074c75990490a8a006c09b804f013d016624a812510de15dc2bc943d0bfe18b4087808f0136001401182ad1ff241240af8403005a00ac09b832d0486059c11c829f00b208840ad42ad90de17fc316810f05533fb48598502853f049414cc85307d224920afc4311781043e06c829881971dd40f8810f0786051c065410f853e057c251810e82bf057c617429f98460ed46154299813617fc27d862d0aee0a7c2138501011e1254437909305520ab43ba87a1001a0a641579051056225e44d388bb026a24e2158c2a3260e266a157c1d50ab615841a5816d16350ab604d849510a60014011846905590a6627d8577084e50f42ff862d013611541a28298855b47f449342a9813617fc27d862d0aee109ca1e86ad01f2414414cc29901a90a7e21380ff0f8e007214cc32d061509ae767825319a9076644f8897114224c444e4185972e128c611409b8136061410f886e830b026c0fc8495013600142ff81d9030a2f8491f830705a1061613584fb092a023c0c28b1b053215842ab81d510da0d2a14cc495024a17fc27d862d212614043ba4185892a049413584fb030a023c14c8b691b120edc6c84299892a049404d826b09f614040c28577084e09b4047829910da1154441834d108622d42ab88b6853309ac27d8005013612540c28577084e09b414c8307053d0a6643782110bfe0aa42a78505011e07a414c8a010a8e2ba2154c577084e284a0c2c577084e061214cc0230ac215644eb4239963608e40ea90c30ac220645498f9684d709ac73d84c7030909ae04d826d013600142ff849503b2023c13581d3050b0e4402b8be115c109ae0fc809b81360ad404d829904d60a1214cc5ff018e034426c8079015a140c3cc883e850b023c24a8285002a009c35683a905320e4c0e984fb08b616f42bb4299871a40a2142c28d0bfe035415d9431069a41cc22d86d305320e3424a81251442023c1428fc7141d0a7e00285ff00ca101a095c12b011d0a66110886e8143074c047409b800a17fc04d826f053e0284a1e84950531))))) (q (q (q (ReplayFast.packedGroup 6 0x6d60248307052e08e4134830902a206d20e2c307052e053c18481b585321854368878b0519023e1d9808e83470ee404741a1887e023a0c3c3b7011d05ee1dd808e82e70f04047407180e2023a0b5c3c5011d05a61de808e82cf0efc0474163876a023a0b0c3c3011d057e21e808e82b315840474153894205a209bc4a1066504c6250816a804712d4011412d896e008a091c4b90045046625d8022820f0f6401140f182c2008a06ac3db0045032e26f80228193137401140bb82c6008a05cc00517f102c60038dd8815f002414440838016020a055c005142502a6042817a81330a6c12340958ea6023a043c1a102e5016e002805a8107001c24f4049860e020c0de8309053209ac14b8313009215e4043884704ad01261848299010e4004024826a810709ac2d58082810f09ac2e6808382ae0c2414c82390bea06bc862804c810309ac00f829701560a32032d02d04610136183829680934ebc3d3933f051900fe0488b0c805b03240168cb5049a32fa016c2251e21009607c8fe3004a088430985d7004f50e424240259fc603e4a1c849500ee450c8f8801b23d24fb200ecf2f1c76128c7984005800a013200ac1f1011d0016002801d25d1001600285ff063d0016002801d015200542ef83270b8e0c1416080270442184c159802522b20192013c005003a02542e38305004e0b7c15d4027803a171c16080a9002a177c19382cf059a009c3098229005a2eac6a482b3020d00b681d803f2459009e00e8015059e02a46d9802711ee023c9ec8080804f005400e85c70bba4b5c160809501523fb40138f9d0049009e7f680a922b10056024801d005a4b2c05480950b8e021c00a8027010602241598fdd0c26178465b840504423fb423f8398810f0b045cf8025065a03c2024c01d005a4b2c9e08005007e171c16080b1004a0ba41078302805b183400e85c7000a007405482c1057e32dc0168049042e0884309806585de0bcc0e1800102323a02024cdd91fd900b600c801d013e00b4019c1e108090096314862d065a2d3a00ec307003a02a401993c11bde0b341828025065a2ea40574025815237bc01281e50b7a025400c806b062216847e08005020e31645a980f9011e054c6ec806503e100ce1828307000a04c401f85ff200202a41188005011e155c179401d860e007419680d1017a0124043803325da137c19185ff000e001422c805919da089c56191e8810f007406185bd03ca0cb431785d9009202f4067817b060a0c0c8df822920e60b8a024c01d065a02f431f803325da137ca2980771fc61f52019c005003a0c1401980490046021c423806704724c9c14c4087819e030c306904d048634ea019c01d000a4ea200ec20b060a0c1c019801d18b200148948c5f010e41cc18d80c10152026445b80070152089c67581370762001c2ff8c8521ca023c00281f11b66057c46a4099800e17fc00280a90132008c113880f093102662ff84a1011e089c02c8137190a43941d881671085021e019808f015208c400f808701fe02648008557288a4272043c01f003a316400280a904622d3c06a8b9327d6452c6638c970c520c34098803f010d00ce002801d18b202a407c8b4f01aa2e4c9f5914b0636325c3148231003e0c3419285d50262331c01980879172211c01183cd055d007618386ad010e0c1400680b9011200140e280bb003a0acc2bb81590fda49d469c8d5b1b42365c2b7856481770054012822703fa02c600382b2813302a400380b080fb50e42428498809b0014026849880cb2354138907704f501360da812d063e17fc002804d17b2379c5f7831c809b0c7c2ff861301520c7c2ff8e7b011e06d40968007000a01949768079262a3ffc1a68d49009a130423f945d1fb60c9c04085ff28ba02a473d8005063602ec04c404d836a0c7c05485ff011e04b40028065262a35249768fff205601f473d800701960c6c2039143009a08fc0f840cb811e4ba40e981230442087c8a180ca80cb0c7c2ff80070152019423f81a3129a37646338235030d068e18f81b5034602a42ff8e7b229e0194a2e847f064e3f6c00384c1011e00141058095065e0d3404c80bb010102661f380070982023c2ff80a9000a16ac3818059049609b413e87751f8e1e8459992570132197c35d82a704ea09cc72c427d811e08fe46a827102bf155c3ba4065863e06d48a785ff00ca0884356914300ee006400b801b052207dc18540cb82be09ea032c31f036a068c8a780a90bfe39ec047812d0046001c0028fed014e0c6c13e8065080e0d340d380cb009b013427a41b5a0a60c7a096c0a9063e17fc191846b036a08fc09680070ed212e2193d0571bdd0c8e0028498825b0c7c002812c847f17fc7fb823e836b0c7c00381b50646114c18f8005064e04b45a74327970a0c7a191c5c7063e20bc2ff85ef000a04b45cf431f800a127a188c0a90c1a3082127ce731ca639a475292311d39032675e8ca3049e3b1a054c6e5019202a41594005800a49fc004800b20020c44372820104610c460028009089e49fc0059001003e142499c86e50af208c43a385f90ea214e417fc3a3011d001600482b1000a008c004800b20020bfc2bc85910462007c1e693d50ec21d24419808e85ff007c0028023079a0024005900105fe180c118808f206220f217fc0050046002431484bd05fe) (ReplayFast.packedGroup 6 0x454c00c81f10c02125400e845707ce3c043d687cb0de6294c00881931956054c088810b1fc6008417b880b0a9a00ec6e5830705f20bd43098223009e05a444782150069013e5d8848b16dd00d60b48035005a36e405b8e8d192a09fc0c786ee80772edc0b48ea0802300640f88601092a00743e58a5322a6115c1c183e71e021eb43798055001a056c7f580b5230602fc07c886f09064844010802f02ca0404008402f81762072008cbbd061609bc1088010804323540ac88da80232ccc0278b5117662ec45d38ba500760744008401d80321254002847f090e0074091903702b500760f8915300aa003400e8021005d013e0b49296805f32ac02b8c66804307c400c860122a61454908814f092a00147f181c308fe16ac379852f086a003406793a9033e0f9c1c1802f02ba045c5de830b04960fdc15b8115009e0084054404f819a31ca010cbf524ae401c13a82a70d6e1ad48558659212a025c659401d803207c43008495000a24f47f1848722a6209c0e1848308fe1bcc02a852f001a013c01080cf27520e0c28a802f003a0b3c1838bf3048605ba00ec17f000a16ac185824b06621e0c15b82a5003a084492b80a900c2401c13a82a70d1a1acc667925b19a102a65e981691de1008600c81f10c02454c02a800d0042253402bc91318b1008600c81f10c0212540028fe322a6070c241847f0de6015400690910f1e178459c82cf0706008202ac01903e212541c5845708fe00149d480552306121c0ad915300a2012c00b928f18be0086655804f115a22fc4528021003d013e42881690119006600c804f071e1e14800404f809e0e2400c81f12876438c5f68c750a1a0e1c006805701fe03f407c81f315e207dc05481fd0c06398c1928fdb048241b45d58211035907f61828338815307dc0f880ff01fa006405441f383e63dea0fbc217093d02a6060838706b24b041089359232e180c65240578032013c1c48c7503e250ec1c3849f001a08dc22d84250846109c6a5854d1552056c1048793005e07f47f180570152054c241941e815300bc1828a81037e0b8c0858baa80af07c424f84c700320e245f68c752279013e8008159037a006600c844d093d0066054804b00ae1bcc00c8307056e0a9200cc1f10152454c114801900aa012c02b80170de604f40fb8215009d07de3c981ad862e0c0200cc0a9071e40041c586f303e200347e981ad0036005c00c81f707ee0c1c78741ad886a0dd40d640a9846a07c421a837522a6352c11284550016211c6338dd9168e007c107812302b6244c054422583e2454c6a58235000a10d41ba93a92306020c4238c671bb22d1c112815a848f06d414c4235889e127a114c54d0b7a30f2112c01f041f1df415887010efd06b62f2877d0e020ac418081ad047107c6112820f04523adc0f8422984520894002826a845308a4107806684530894107823503e20e2475b861720de0a6411491ec846b08940f88389041e3adc9d4833b05e21bcc2e68235047202440d98b06846b10d43d14229884e16a2112c225000e08a410784351fc608b411a89fd000a26845028067062a4e2c17f8135047f2de43d44235840200145068067098609c427b87371f9e4b644d14225841e3adc3d687cb045208942728435046a4144170847f212217fc8c1859f15da056c23484cb274a23743af4235841e3adc1128235047e08a4112820f1d6e2bb43d687cb08fe460c9e7815a847f08fc114820f1d6e1f2c112800d0bfe02b4149847f1fc642441938059060e236c18e8feb229e04d46db423f844a083c75b823504521f2c0068315061e2bb42ff80ad08fe3f8c1938059060e264211aca8904022a1a114c225041e08a475b8235148108a61148fe3045b0b846914229841e08a41168007000a10d411a8a2b1486130c53987371f9e4c3451f4235840208a2116c007040228e2114c225041e28ec5228005148e130c0038a3d086a063451687e114e508962d5820f040a056422b838913f9083e24a8231041e07c210bc2e3009d083e102800b037907c611882012001013e24185011fc62eac8c48495001a14042418fe3175607f4800815903e2113c027813c83e33f8c5d5921103e2013c63a813a83fb002c1c4890283e30ffc3ee82a883d705ec7b241e5893a19a43094193884a46120bec4cb097e09da0bcc4c30685055e1828080821b06d414c810d03e2083c0be817903ca112471c82b300de2d641188d1502ae0bfc7464179836a0a640e2810d041e44a404881f1047209ac30a868902f2053c0fe819282fb10d41808239000a002c227844d08aa09ac80082b1012244a40f581ad0e0a1a240be81790eb2053c159810f02a2132c14b832119a1083e0da82990a06083c1a481e502af0acc0e0862f051a08c409f9249026a0bfc700408182ae0202107c50306a6040a0fed351021d07c608681f101220ac40da8299038a09ac0d4877d0e0207f41f983c90a0644a40c99351041707640ad41fd886a140a0f8c1b5053207140d4930903cb1e547e7828d04d617dc0ab861c838b0a340e281d3860a0a5a0e2c269047205445e782ea836b08e40d781c5036a06f20e2c00504d6071481a8315051907160d78238836b043481986d925ba0c02086c309036a08e4819873900ce0a6411681c5036a1e54392823903a6008c23181d923f604320e9c30704a1)) (q (ReplayFast.packedGroup 6 0x19c06d8a17164e1e8a0b2c00b031a4a3c24a886f02ca019c49b815f1ec9059645d8067142e0974500415780523214350415580164a3c11641539f9a002a0a8cb930415053e00582e1251e414443785d70baa0c240a7815106b20c14292848520ba400c16a8a2482a3002c82885d7057a009c005830920a217542eb928f05c2121429282d520061a820a7c00b20a2175c170928f092a3ff41d7814f22060afc3e582b90439053e00584950f9241442eb928f05c20ae435e40ef9da63b640478ed681cf3fe41d480dd005603ba06ec0e70236053c0a8816101ba2e720a8cf8f094639220a7c16b02ce061208dc11b02d6059c613411b987605847c940e780de2a540b980e6822f019460341118222019607e80651eb504466078c07002203f2086c30704f5040e0b5828e8123269c50b81d712f1022e9ec8d151e9205cc7a640899476130c52340798f7e1e0c42f811f05b901960b58f5680c3058c0b08c0680930c7403c9117230900fe005800708ad002e086800b00920e3401f40498092002e0818299021a019424f800b00c208e403280910602043424f800b01120a8c0de408980ca043424f800b093a022c0ec88d1020604445868b0917da34c2042c0850111022e032808b036a00fc086800b02fa24f4158826b0122045c58787b91081022e032803f0562022c1354117807e0434005817d0462421400f408b837a172c00f406581160194180408b81060432032c117037a1914086849d00ca022c0f4847904624e6c00f4065893a01940864117822e06f2032c20500c9045e36e8ae70471022e151810d093a1a9c322825b1f8a022c21a8ebe822b3fe41054111835e185437092dd0379043608190010bca091a081c03b093d040681186ea809b072c026403f8cd600fa026c1590b9d00fe01f8005037900fe0268067003e0404423826908d200fc1588269189608e2080c2b1003e0bb413483cd007e15ec3e787630efa08e42e48844809b013414c803f05ca0b4418086410519013601d8066807f074c0268005060206f414c8091054606d4030803f131e44a4592403f800a2c2401f80ff2302325c22d4079a30a01e449e40fd81fa05a40d18c0a81fb07ac60740f781e630140bd8f5081e7023c0b98c068047048c9c9802281df065465540e79c9a3ed42518fae81bf2d946cd81691b19037661a84a31875035e0af85b4819b03cc68b40898112048a016c02d1ebd02e60858caa8103365c6cf84a31a41015e9d38022807702041848057007602e400281c5019a0c3405f80c117b502e601d83090602015c0ab826b0016211c08680b9051903361348005003e0acc180828d037a2a94118850b0af62b4c0e940b98632074a040c03b0471015e01d828d00ae00ec25e82390bfa04d4253815103a5015e01d801f060a0c24134830104d60a5c04085750016015c800408181020c0205bc0df01ba358a05accff169a05ec681403b892a4a3c170803b01530494051cd75014635ac9ec8d6d02d2068c5ad8fe31ae1028e0b381631ae234546b6403b80761d64170810300761d64004928f06960b8459b81d5040a055204bc1b91c5901860de81e7056100ee01d806123d900ee24a830506120c0401d808080df30fc67b8ba080d301a474f8ead02d22ed2034c06902f6068c5dc4069976205ac7514061892a007c2bc800b20020c24002826b0602074c02bc50901ee0a3201dc495000a09a40de8239051a007c1848301007608c42bd850b00ae0c1463c829680af125416481d280771254184828d026a180c1828e63052e0b24134849504720c1414b8151056607047ea801f0602091416884a91b4a0ac40a9806f28610036241945d017e087c06092c10b46207c2ea86ad071e18345789125017a00ec0a9815b001a1254828883b09d10036a2e80c1043e4494356838f0c1a2bc405e881f0baa00ec0a9815b097a2f0c8a180bf260609bc1c492c10b460eac10c8fe3046202741618269001a0ad40778b2b05b100ee1c7803b28ba1ab45c885dd0bb602f4848811a8077207c1c7824128ba030489280f5017a450c02b849520a221bc01d914708fe13a419a931d02b6463448381da80af0e3c120945d0182449407a80bd22863f8c1c4801f00ae054c3ee82ad05520f340f38f5e80af517407a80bd22863f8c1c481d90bc21f4c3ee810f055a0aa43d281e71ae201566fb81411d090036a2e800d092a03d405e80bf071e2f0c8a1847f09060154118850d287632941098219177a17843e980a30fba0a7a02ac20503790036a2e80bf071e2f0c8a1849f20a200ec2918511001a0924034402d9ec6128c71e400da8ba030401d9125017e00642d1800d071e2e44291847f21f6451c07a80d717860e24008848320a2450c183824328d60834239814f017600b40738271019a1dbc56c402d834600b4492827b03ce093a027d2ed276e02e40679184807711fc8288dd7070e0e3c00685e116720c2a00cc3870889004600c84950022001c75b401d900605a401640118032125400e842508fe00440028035890e024a008c01908fe007421281f10c0212543e587ad230a0044091401da2a600640f88495003a070c1a98826803b00d400c81f10c02414400c8495003a008201ac01903e2180401a8011a0a2004201acfe3021e017c01d803502d23a742518e30806b2e2c2518bb28023) (ReplayFast.packedGroup 6 0x34465541c183820344055407180e21e4406f422d91da0bf40af88ee83db179c0214105820a07b451a4229800e05ba086c4bf00cd02460c68514807700ec086407980760242027c03b00f1012601d8048804300ec010400b809e002a058c0b1001508969d8800a804b009400540098012002a097c12f0015041601d8104843b00ec7f8421b869a002a056c0ad0015085e01d9122842700ec149800a815f00ec057800a841f00ec14a4209888a002a0f7c03b03dd07fe01d827a82db05b400541298252002a0fec7ad001507de005803b051507ce01d8270815702ac00541f1807634620f6c03b143907ae01d8ada83cf39ec00541e3807615920edc03b11a9075e510800a83a700ec41f41d18076236a0e3c03b0f0507162f5800a838700ec1e941c180760c720dfc03b110106f601d885e837300ec48641b580764f6a0d9d3b7001506b69a3800a834315dc005419fa5da002a0ced02b0015065601d830a831f1844005418d8c02002a0c4c5ff0015061601d88c282fb00ec46f41798076266a0b7c03b1151056e01d833082ab00ec162415180760cba09cc03b037d044e01d89a281c700ec4d340e18076268206fc03b1355036601d8966816f184c005405d80762a2a01cc03b1199000e6cd8003007601746c6803916ca05840a8405d873a000c06f403980ba000e01682191aa2087c6a281cd0072358c13a8d9b2286000c05b8253200a367403d90250d4614bc9248d8c80f700f4129869d21561a5c35b81ed02b21a6a02ec00b0076002401c8d6316ca01740718d9b01be05846c393d906c6455c8a3852f209236647658d9d1af616bc0e34039801600b401c849504422d946cd813901be05847fc8d8706c6194a01cc00b005a08546a8821b1a8a00e4326907d01c2073411080d9212204f43d2909302fe00a46cc8d7b00f60a0420b91190c2204e40898d950a5e4dc206cc02d042a354410d8d450072193483e81cd0442340c3908d7b05f603ec06c403980760384016822116ca366c01c80df02a3361c8a380d12352424417d40e1807600b41108b6501c2070c69b413981be002c5b2802d0272358c0718d9b0c2205847fc8d871b2a4f64652943b0a8a08443c98d9d1a8a35642d792308273002c6cd802d027218040a8822116ca05846528d8682a30854016414f807632f209cc02d0442053a099c00b043e04e2093c00b042a086c0934109a58613e206cc03b230d01c601d879712fd015e01d899b062a25b202ad2110f4a015a021c071115d00b6005804300aa04cc06c803b005a070c742404382a200b602a8c0b028e311c6b880430212087486d8ff9242241d401680d1021e4cf41d44151827e3a1202ac00b02a251ac02a8d7101b20544a3580551ae212642418f53287203047b28163058e3d5a0a8c00b01ea052c03b945d00363d4c24a81511eae07941d6415182c63d920a5c03b038504560af8ac481af034406080d3084a054204dd1570229001e04d8007029606bc06b8a1702b6283410282ff02aa0596005803b0541056e00580d7000e059424a815a82cb050c01d809b01ae001c50b806702be13c48168739275e281206bc03b0016052c0d780070012070c06b816500160024033816f08ae062458f877682df002c0048067205a223450041658076002c0048067000e052c0e185ff035e057c8ee8f990e721cf4186864525da18ac9db8579206616d458f801103c60b1c00a40d7801617fc0d78e7b01ae282417f89791cc607fa06bc00b0012019c2ff815f23ba3e64246873d061a0a8c32292ed0c5612f42bc80d702b216d206bc00b0012035c102816504aa25d206bc00b0012035c0334165925e27f41c689c88297002c01d80070136269c4d580090386002c00480670362057c6a7873b0e6e19c401d800b0bfe259c7318135053a37040b4814a800f002c01d809b000a26ac0a180670366001c502881502ca06cc2f285ab0a5e007c9939035261e4b9425e81a10416071c12c41658076002c0028a0d0286070c0038a0505fe08040aad0271d45026e00584950136019c0b2816f02f21cdc7e7871502aa40ba0b7c03b134e057c0ce4165801600ec003935d0e521cdc7e787150af216fc2e08435053612349d789a082ab019c261801f0afa40b498785e51401026e0058495001600ec03381b10c2e056c003815505fa13c439c84c320724ebc2e4809a82b700ec03381b10386115c0c484f1163e410a0aacaf3138d050e24a800a80e300ec4cd807113aa050c247896c8287002c01d899b00e227544f085ff0286065c27941438076002c4f080710bfe266c4ea81b30386398c46b4071801600244f0803b0bea266c4b68315026a06bc04b87c1099a133c36d86d70ce21b0c5bc8fcf02960b6c16b82ff267e01c416582830285039e8a38ff90752006c1b6872f01ce056a0a7c0df1b362d949ec81611b0d04de63e808d02c6042e3bc88e0814f002c2ff80a7276d041e437800a81b7042c0b88137020e100a04dca0512e6130c9d24045808a0e9201dc09b0076126204dc00b05c2026a00cc0190015026e0a7809b0de6450c06d409b8612026a08bc8270015026e005814f01363f8c008849502aa38bc3e59091177d036e005814f104e03f49ec81168137002c947814f092a06340b29051071217fc0b7806701b63d945938cc9040a303404d89c882df))) (q (q (ReplayFast.packedGroup 6 0x3045e0807d0142084c027805c80fb120c00d818901822f040048e63029601de07680110ee90126039812e8017006c0c481c1001201240d3800a80df480401f4039927a04347d38f97030e30fa018c1d91ff200c41054035806a028c7d0816b185d00d67da8c3f02f63e9a018c42f1ff2024a00dc165006201bc07c8077003645347f187cd030600d407d84bf007201f2012c0250f9501f67508eb102c63a62037c035006203ec03e848300221dd402a921100be02040378147097e3ac203ec03100ba03ec01cc1b7036200e40be85f10309017604a80fd002900d607d84ed006224f40ec8035012a10945e08c4f00fa0054027c1b7045100c607d84ed006224f462781d9009e517403e404f812a00c407d84ed127a01743d28c4f0142120c027405d8b1a4552027c1d9090a026ca2e80ec8063025407d84ed02b600c42ed85df08fe12049d3846f03b211b402784bf00ba450c04c906d0262071c143813680bb046c3ba404f816e0264836828701e604347c1403181f600c4027805d011201a40d881c6811300c4027805d012a145407d84ed28d602448a1809900021534044807d232e35840e392e90362099c0de405d8a5e025407d815b00ba02448a1805301320004072854d01e60226356804b28ba02fc05e80c1129a37142d2405d80ba01a2027c09501f613b40ad8bc101820344848804f0112120ca2e82fb1d2205140b584ef1759022603e80b6809f02547fc8bc101a24244060820b01f613b425f804f05fa0414044848500fa036c06e4089890651743ba816b1e15013e7558e1b036e083a018c095006216341d6403181f6056c07b8485006201a402e821d009e30b40a38d8c809f13bc0278147185d017602e84ef1f06028c7bb405d9eea3e040b48c18806303ec0ad946b012251748a18053013202fc060805b0b4a041c01880e500ba3dfc0d18f7680bb13b4261808914c62f3402e40f781f613b40ad86af09060284048807d00a6450c04c80bf0182016c2d28107006203da083c1bf043a027477e8e17026a057c2618a4881fb108c5e04035884a00d207dc14300cd03d649e8eb1137203d201bc03703fd03d625f8abe800304cc00040e7824e0002006c00d000102d60e28000813308640004095831e0002048c2210001022e10a800080a7087c000405184220002001c003009f013c0d1816b16c1013e07a8b688057070c0a580090132085c0c68143011600ac1c8882f17c244c40e984fd01ce02446d48053012a4c7402780510ffd013e142804e80a700040c6814b0286022c0158391042e074c27e80e70012070c10a80fb0a9a153c09c85a50bb6144c0298c42809f002404a85a5009e0c1c152404f9b960494121804f048e0b7400180b5238a06940b580f582f6364204cc1992279013e0928ca110a636046be8d5f000633ec6bf841f0b5a09e40c88099024100ae000814b042e074c27e80e70122050c0928009038614bc01580a10432088410f90b301ea15343b98a110b4a2bfc18192e9009e03de07280f381e6059c0b18f7481e73dbc0d18f6c81cb3bcc6698ecd1d5e3cca05bc0b701ca059c0b98c1c81cb30640b08f80816f3dbc609816b1ee1028e0d181691875007600e8036805707bc8a1802b0141022e0458143013f04a43988208811700047fe816c80e7166c21781a080cb068421380aa805b109c0d040018002045c041802d28d6424409e8157019e0adc35e402b9ff2451c00bc0dd02590006016813d0056005c014909101a202f4067813f21261abc0eb8065016e063410685a7076201cc183809f000101ce07281bf1a850006016909101a204f401580b7031a0ec40eb80cf00520834849813f0d5e1e949d3921100ca1af414d81f1060e1a840f49289005a1e949d381190fba00045ca81c714a201ca032d46b005901862fa846509864a2a016c11700c2028c0fc80830116041c07b8065005a0b9c0aa406580c2028c0fc808305a60ebc0a7822a805b03f401680f300ca08da07bc1070116126403080a303f2020c05f80c10d7a0ebc07f802d022203da083c08b0932028c0308107010642842b39243228603e473e81b5189e3afc0168115047608d2051c061022e183429686a101461ed20aac0ff0d79028e10680bf28b90186045806102aa028c0bc806704be05ba051c08b00ce0554051806101661fd2051c06102aa022c033896d04be2292030c0610116052a030c11700c2159c11987cd1fc607940518e7f02c63a22051c11700c2159c11987cd03ca3f8c0518df102c637ea051c06104661f3408b8141014507966f981e51d0108ce08b80610ace00b411d8f5b02ce08ca11dc1a3011e37ec7448f550282120c05142339be63d44740848303cb05046b64061975613044248061005a059c5df40619756130442481171a2a01845df4155820e07940aa81170116019c0db82ff0476290c1008e8904663d6a08ac06708ae0454016423b85fe04d46f98db504673ff41d741e5822e041c5064155820e037a07fc0ff02a902a623292850189022e0f28249001202a42b383af0f36022c60140a9828602a41248233001237cc7a581b50476050474040a9828602a2124c143024a002405182479002060418a816f023e05e2122c79b075d07960a181e4848307f417a812284733f8c80c42379ea2517460342359eb23d7430c8f4a8463) (ReplayFast.packedGroup 6 0x4c242801102ca319c305813b01da00340c6800700961e1c00680990ee5005e0a18021006d00560068011002a005c041800700261214633813b02ca171c2df80910b260b1c0764017801633b401940158022004c003800b060e121487682648023050c009806f02ca001c242822f1fc60044633813b011100460038013090a00347f1822f00220594225845312262c640444011802600340c6814300de0594003800b05ca115c17383e7060e33b41038485045e098407f806b1fc6004403f926f103a00a4121801d03fe34e473c8e57193a39b4020906b039d004e0a18165000e002c2418017268605c402384670046028400a8027005a02e401891830026082a018c02d02ca120c00b9343008e008c00a80a1000e119c0b88c610286002c0568227060e1e4c00e81fe805b005c9a180470906008c050817103ba050c00593a90f9607842034027802e4d0c02384830046028406880b901ad008e00b81dd1ff20ea48aa820b01a202e200bc1dd0906050c0038017058e00b43e68091228602642048023004a009a016c017058e120c0b28015004b050c0124017801a120c005830703ba050c06094392102005c8a68427084235542a6840701164fb2013c0350059005e00681dd0906050c0508ff900e6455406e8030801b050c00680270122005a013c0070335005e00680532286005c1d7800b007207cc01382ff1dae338c7a08253007500e600680532286005c1d78165007e00f472a8e751d3e326404c8038807b00340299143002e0ebc0b2800b05ca068c64a8e531ce6272c01e82530b66026472e820304ea07340e7882b0de2401473483e71d3a2c04752403f801a014c8a18017075e05947518e791cae327404c8e6505fe3aba01ac0532286059401a8e551cea3a7c64c80399cc209d40e6807b160900d6029914302ca059c0d18c951d26394c739803d04a6120c2d98099011a1a3413a8e5c805b014c8a181651d5a3a8c73c8e57193a38d4031808f081e03ac74d848328ba026408580bd28d6399434f918504ea19646df818a804f081410081d10106076a00bc00d000e0304a2e8026801b002c0068095005a0a1c68a8ff927b245641d782cf002d00b6006802d006a24f400d4035805a02842418165012a398c076402d805a00343e5819300ca00b43e5800d02ca00d401f8483007200540f9820503a100fe016800d0f96064c0b2800700de12140fe8375002200fc0f981db037207440868a56806b05940039211017201dc242402da04e00d40b29211011200b201ac00d000a24f401a8d151ff24f6406e4035801a001449e8165005a00d4034805f002200fe7588ea9094638d201ac00d000a24f404181f303b6043417f82011f4d00b60028083001a059401c801503e608040ed400d801a082c8ff800b021e02ec0b28035005a012401f801521ca05c4009c307002607fc17c8639003900fe1fc803f02ed01260038487090900b6006820b23fe0594016810e806b003410591ff021e059406b802d8142120c90880ec801b0594006842f01ae03242198069037207cc17f904b1f563e940b58c32801b12f400380350246003462784e9005a47fc22c910b014100b68ff83c90016059406a81e10f9601a40dc81f30a3e078a006c007006a048c8ff83c900160c1c0428165031200143d2802d19da012453d838910ce07ec00a800d03a207cc0f1862705fe08142bd8faa809300140038189064e02140b28223044e054c03480a103a207cc0f181db00420dd454c403580160c1c0038085017603c417a92db09d206740438189000a36cc016904d0446089c0a98aa303d500b68ac816511d2028a00dc10d0069001e0a1814b028611fc003801b045e0054012cda30451006e00381d90bae050c00d893d08de11fc2ef80a11ff2102c00bc231002d001e00385d7005a02649c080cf01a2006c048802500b6169c0ec8143127a177c205846d00920f74074817f0bb611fc0298529228604ac11680ef01ea3c147a3809d039100960168143004900b60489143028611b423f800b005a03e46aa93ed03c208e2024c46d03b211fc0368400805b175c8a1848114a611fc11e85db00a614a4048814301324e0420485c7204e04dc095805c8037175c240814303b211fc2ed80051cc6012400d914300a60264294854f00a2013c52981ad026e04ac016840100bb08b4503402d832600b2028c5db0bae012400d80990a9e11fc02985292286398c00284810286033c10d813702563c6411687cb140d013e2ed85d7009202642a7814303b2461405540498bae177c0f380730815006e2eb8e63000a12040a1847f0142005403780210ee900360058a81203a18aa005c00d00160652006c01b0012052c0eb8189010201245e08001250e01440448fbe8017006c0248081000a06246eb81f903ea4bdc00581c10bb637bc006808501962f9a024c01b0012019c027801b009202bc0c48e63000a029c02e80d901c201f407140a792ca26444c5807d826a05646e0405d80360024002805d009202640299143015e01f44b9897902b216ec64e8e6502ea395a03ec01b0012001402e8067061e3e6202ec06702be25e40718bcd1321012600d80490312398c02e81f700fa028e0508089890601da040c0d301a205440d94049803601240f3407d800a0024053845e80bb006c00480670312)) (q (ReplayFast.packedGroup 5 0x4d406c40118016004400ac007260e2782008c011002a007c00b8019287e229200cc491273d005e003896d279a249a00ac0070016037c0bc80d9002204d408080550026027c08940138a5e412c10282ff1c42492470a4011800e00360058a1713ba038c4bc81df1175002e003800b0012019c00680d912da06dc0089044801b001c0048067001600340bc8135208a1c6c33a8149036205ba008c71b0e261b8439c80c5097a47240cf400d8012001c03381b7026a05243378713208a010a005c00703aa001c005800900ce07b4021811f02de2f340548263097a067c1869239060e214a005c0070012019c0cb822501b1001e00880d1058e00440058017000e0c1c0f84007802e005400880d10286001c002800d2752028488580930036082a006c00d0026050c003800b060e33b424281e1011621743048ccc802f00440618013001a0634003800b002e00646768207090a207459c85c102ba17840d592808033005c00c800d0106005400880bd031a050c0b28007275202940508069016209840ff92cb00390066183800a802f002c183801502ca00340c6814300221f2c03480a1017a033c0038265004207fc00e92630485005600880bd0026001c1554011804a1ab4006818d000e004c00c8485004a517405f91430122008c816800b060e09841038ced002a00440b2881d0052090c00b802d005e009c72981a31ca900be0168015001a00648168007002612140c6800b060e09840129143012233b4103881d0052517405f8243002e008c00881651cea068c7394027802a003400c902d000e004c242818d00160c1c1308025228602446768207103a00a4a2e80bf0486005c1f3816505ca009c32d86a9233a073c6454027804600540068019205a001c0098485031a002c1838261004a450c0488ced040e20740148b3928ba02fc121801702ca009c8488bf3005e050c8c280990a5e42ac8128dae805b002c00380130032081c006818d19da121440e8029004a0054816830704c2450c048945d017e090c00b80990a5e059472b8e79193a3abc7324025804600440b2802500d1009e011800700260064242800d031a40b4005830704c2081c67680150022059406380d30182053c40e945d04ca00a40348243002d008e003801300321214006818d205a002c183820719da00548a380c70182053c59c945d0a7e016200cc013001a0634003800b090a00648a38363018e008c652838f167214fa011c0070026121400c914701825174721809b002a00440b28c67027632ac17d801302860594116877502d62142010c007001a063405a82228033001c0098485004200640064021800e) (q (ReplayFast.packedGroup 4 0x47c93b8101097a0154984839119f90066283820120960bfc28e874f0a710056003800d01c2072c0bc4013800e003407081790396000400280df000e05e400b8060801b020c000400b88ca0332000c0070002003400582468003001c00681d5000e002c0068801000e005409a80190036002c006811d012e12f4265809500aa140c009801d00860d2c08f816f00022c6c0e581591c1a1dd4702901b06ce0902000c007023a0004a1d80e70f420a8c429401d82b603f46db8e051c02051c0b18b7b1fc637fa00dc015027e00ac005801b003a2834102813505fe38141228e14803b002c00a802b003640bc01581a9003a4f24089401d827e04d4009401b942e282482582ff026a08fc92a4019800e019c006800b003606dc0bc801901bd006e0338015001601e4005806702be13e439b8fcf0036191c06f401b8bee480c00f40199b1e05049024015801a001c0c0400d800e002c00f8019002a17d4006897912da4e64901400d800e002c006801f003200542fa801b13ba480c3d486c31aba0c1c4c2401b8016007c00c80150bea04d482287111f9e1afc38e861d05ae31a42bc866326250066983800700ae2782008c00700890036003800d000e0044059800b003205e449381bb13c1006600380110166002c0268a0501c225cc9e2892c802f) (ReplayFast.packedGroup 3 0x70012000c03381b70086052c09280011a7200140b08167021100160db847d029a1c4c0814001800e00240018067036e000400280831636091c3334003800e0004041804300060044006800b001d003600388c70085000e0038125001a000400280092672113c982885d0af236a40488ff901da000c0d4880127920602006c007000200140048043001a25f445f81af00e9003600385f5000220c4021808300220fdc2bc800520221c447e7861d060e01c2004c001000e05e400a80d90026019c00480df0bee003407080170032044c015816f024a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32076 : (runProg 6 (evenMask 217) (s32076,get4 s32076 0) p32076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [57] 0 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h43 h46 h54 h61 h64 h76 h78 h84 h90 h91 h94 h100 h107 h108 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s32076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4295 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z938 u20 20),(R (R Z5405 u26 26) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6838,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z3046 121),Z7258,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4688,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z5635,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2166 108),Z6924,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3451,(R Z7446 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z387,(R Z5034 u78 78),Z387,Z387⟩,⟨Z1490,Z5977,Z1490,Z1490⟩,⟨(R u108 Z2498 108),Z7047,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3675,(R Z7621 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5328 u26 26) u90 90) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,Z6758,Z1735,Z1735⟩,⟨Z2830,Z7144,Z2830,Z2830⟩,⟨Z3854,(R Z7789 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4332 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1013 84),(R Z5426 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2007 71),Z6856,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3254,(R Z7292 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R Z295 u78 78),(R Z4934 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1196,(R Z5695 u100 100),Z1196,Z1196⟩,⟨Z2295,Z6950,Z2295,Z2295⟩,⟨Z3505,Z7471,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5195 u26 26) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1581,(R Z6341 u116 116),Z1581,Z1581⟩,⟨(R Z2585 u54 54),(R Z7066 u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3719,Z7659,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5346 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1771,(R Z6777 u116 116),Z1771,Z1771⟩,⟨(R Z2873 u117 117),(R Z7172 u116 116),(R Z2873 u117 117),(R Z2873 u117 117)⟩,⟨Z3879,Z7824,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4408 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,(R Z5496 u91 91),Z1070,Z1070⟩,⟨Z2052,Z6884,Z2052,Z2052⟩,⟨Z3331,(R (R Z7360 u28 28) u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4952 u78 78) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1227 84),(R Z5748 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2404,Z6986,Z2404,Z2404⟩,⟨Z3574,(R Z7510 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u12 Z547 12),Z5234,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6724,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2656,(R Z7085 u28 28),Z2656,Z2656⟩,⟨Z3763,(R Z7716 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z5363 u26 26) u90 90),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1831,Z6795,Z1831,Z1831⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7200 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R (R Z4108 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4524,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5575,Z1105,Z1105⟩,⟨(R Z2082 u100 100),Z6901,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3380,Z7418,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4994 u78 78) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1438 84),Z5851,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2448 u107 107),Z7019,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3619,(R Z7588 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z641,(R Z5309 u117 117),Z641,Z641⟩,⟨(R u1 Z1672 1),Z6741,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2678,Z7121,Z2678,Z2678⟩,⟨Z3805,(R (R Z7757 u28 28) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5381 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1921 u117 117),Z6817,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7235,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4264 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z947 84),(R (R Z5409 u26 26) u90 90),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6842 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7267,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4708,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5644,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2206 43),Z6932,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3458,(R (R Z7451 u28 28) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z415 65),(R Z5039 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6057,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u57 Z2512 57),Z7052,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,(R Z7630 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5333 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z6763,Z1755,Z1755⟩,⟨Z2847,(R Z7150 u116 116),Z2847,Z2847⟩,⟨Z3861,Z7798,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4348 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5435 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2016 71),(R Z6861 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7296,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4939 u26 26) u78 78) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1207 u20 20),(R Z5700 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6957 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,(R Z7477 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5200 u26 26) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1589,(R Z6681 u116 116),Z1589,Z1589⟩,⟨(R (R Z2610 u116 116) u122 122),Z7070,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3737,Z7672,Z3737,Z3737⟩⟩,⟨⟨Z758,(R (R Z5350 u26 26) u90 90),Z758,Z758⟩,⟨(R (R Z1813 u100 100) u107 107),Z6782,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2877 u117 117),Z7179,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3883,Z7831,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4424 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1075 u117 117),(R Z5507 u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2058,Z6888,Z2058,Z2058⟩,⟨Z3339,Z7372,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4961 u78 78) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),Z5763,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2412 43),(R Z6996 u28 28),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3591,Z7516,Z3591,Z3591⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z5256 u100 100),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u94 Z1635 94),(R Z6729 u116 116),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2660 u116 116),Z7094,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3778,(R Z7733 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5368 u26 26) u90 90),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1871,(R Z6804 u116 116),Z1871,Z1871⟩,⟨(R u57 Z2936 57),Z7208,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4576 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R Z5596 u100 100),Z1114,Z1114⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6905,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3386,Z7427,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5001 u78 78) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5858 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2452 u107 107),(R Z7029 u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3635,(R Z7592 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R (R Z5315 u26 26) u90 90) u91 91) u100 100),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1695 65),(R Z6746 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2689 u20 20),(R Z7128 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3821,(R Z7767 u28 28),Z3821,Z3821⟩⟩,⟨⟨Z864,(R (R (R Z5393 u26 26) u90 90) u117 117),Z864,Z864⟩,⟨Z1925,Z6821,Z1925,Z1925⟩,⟨Z3018,Z7241,Z3018,Z3018⟩,(R (R Z4274 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4307 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z998 84),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1986 7),(R Z6847 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u108 Z3107 108),Z7273,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z267,Z4732,Z267,Z267⟩,⟨(R u71 Z1169 71),(R Z5661 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u43 Z2213 43) u44 44),Z6937,(R (R u43 Z2213 43) u44 44),(R (R u43 Z2213 43) u44 44)⟩,⟨Z3472,(R Z7459 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z424 65),(R Z5044 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1556,Z6173,Z1556,Z1556⟩,⟨(R u121 Z2542 121),Z7056,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3707,Z7636,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5337 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u100 100),Z6767,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2856,(R Z7156 u116 116),Z2856,Z2856⟩,⟨Z3866,(R Z7806 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z35,(R Z4359 u91 91),Z35,Z35⟩,⟨Z1024,(R (R Z5453 u91 91) u100 100),Z1024,Z1024⟩,⟨(R u71 Z2022 71),(R Z6867 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,Z7300,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4944 u26 26) u78 78) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1215 84),(R (R Z5704 u100 100) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2339,(R Z6972 u28 28),Z2339,Z2339⟩,⟨Z3534,(R Z7486 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u12 Z499 12),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1601 u91 91),Z6715,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2619,Z7074,Z2619,Z2619⟩,⟨Z3754,Z7702,Z3754,Z3754⟩⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1817 u107 107),Z6786,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2888,Z7190,Z2888,Z2888⟩,⟨(R (R (R Z4058 u26 26) u78 78) u90 90),(R Z7840 u116 116),(R (R (R Z4058 u26 26) u78 78) u90 90),(R (R (R Z4058 u26 26) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,Z5511,Z1082,Z1082⟩,⟨Z2071,Z6892,Z2071,Z2071⟩,⟨Z3353,Z7400,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4979 u78 78) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5828 u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2425,Z7006,Z2425,Z2425⟩,⟨Z3596,Z7541,Z3596,Z3596⟩⟩,⟨⟨Z609,Z5290,Z609,Z609⟩,⟨(R u94 Z1643 94),Z6733,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2664 u116 116),Z7102,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3786,(R Z7741 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5372 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z6808 u28 28),Z1893,Z1893⟩,⟨(R u57 Z2947 57),Z7216,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4224⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4636 u117 117),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1129,Z5609,Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6912,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3434,Z7436,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z363 71),(R Z5010 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1474 94),Z5866,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7039,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3649,Z7598,Z3649,Z3649⟩⟩,⟨⟨Z654,(R (R (R Z5320 u26 26) u90 90) u91 91),Z654,Z654⟩,⟨(R u65 Z1703 65),Z6750,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7132 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3827,(R Z7774 u116 116),Z3827,Z3827⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5397 u26 26) u90 90),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6827 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R Z7249 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4284 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4316 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1004 84),(R (R Z5417 u26 26) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1993 7),Z6851,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3231,Z7280,Z3231,Z3231⟩⟩,⟨⟨Z271,(R Z4930 u78 78),Z271,Z271⟩,⟨(R u71 Z1175 71),(R Z5686 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z6941,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3491,Z7465,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5053 u78 78) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1566,Z6245,Z1566,Z1566⟩,⟨Z2560,Z7060,Z2560,Z2560⟩,⟨Z3713,(R Z7647 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5341 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,Z6772,Z1763,Z1763⟩,⟨Z2860,Z7164,Z2860,Z2860⟩,⟨Z3875,Z7818,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4376 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R Z5488 u91 91),Z1044,Z1044⟩,⟨Z2042,(R Z6872 u116 116),Z2042,Z2042⟩,⟨Z3325,(R Z7333 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4948 u26 26) u78 78) u90 90) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,Z5714,Z1222,Z1222⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6980 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3548,(R Z7502 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5208 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1605 u91 91),Z6719,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2634,(R Z7080 u116 116),Z2634,Z2634⟩,⟨Z3759,(R Z7710 u116 116),Z3759,Z3759⟩⟩,⟨⟨Z782,(R (R (R (R Z5359 u26 26) u90 90) u100 100) u117 117),Z782,Z782⟩,⟨Z1824,(R Z6791 u116 116),Z1824,Z1824⟩,⟨(R (R Z2902 u54 54) u64 64),Z7195,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4068 u78 78),(R Z7852 u116 116),(R Z4068 u78 78),(R Z4068 u78 78)⟩⟩⟩,⟨⟨⟨Z87,(R Z4484 u100 100),Z87,Z87⟩,⟨(R (R Z1101 u30 30) u54 54),Z5540,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2078 u100 100),Z6896,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3373,Z7411,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4987 u78 78) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),Z5844,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2435,Z7011,Z2435,Z2435⟩,⟨Z3615,(R Z7559 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z623,Z5301,Z623,Z623⟩,⟨(R Z1657 u128 128),Z6737,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2671,Z7113,Z2671,Z2671⟩,⟨Z3799,(R Z7751 u28 28),Z3799,Z3799⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5377 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,Z6812,Z1899,Z1899⟩,⟨(R u121 Z2957 121),Z7226,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4255 u26 26) u90 90) u91 91)⟩⟩,⟨⟨⟨Z194,Z4665,Z194,Z194⟩,⟨(R u7 Z1139 7),Z5630,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6919,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3443,(R Z7442 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z367 71),(R Z5029 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u94 Z1481 94),(R Z5871 u117 117),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7043 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3663,Z7612,Z3663,Z3663⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5324 u26 26) u90 90) u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1724,(R Z6754 u28 28),Z1724,Z1724⟩,⟨Z2825,Z7138,Z2825,Z2825⟩,⟨Z3833,(R Z7780 u116 116),Z3833,Z3833⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5401 u26 26) u90 90),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1951,Z6833,Z1951,Z1951⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7254 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R (R Z4288 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4296 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R (R Z5406 u26 26) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1972 u110 110),(R Z6839 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3055 121),Z7262,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4696 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5636,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2177 108),Z6925,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3454,(R Z7447 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z389 1),(R Z5036 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1499 u125 125),Z6001,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7048,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3677,Z7622,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5329 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,Z6759,Z1743,Z1743⟩,⟨Z2836,Z7145,Z2836,Z2836⟩,⟨Z3858,(R Z7794 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4340 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),(R (R Z5431 u91 91) u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2010 71),Z6857,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3255,Z7293,Z3255,Z3255⟩⟩,⟨⟨Z296,(R Z4935 u78 78),Z296,Z296⟩,⟨Z1197,(R Z5696 u100 100),Z1197,Z1197⟩,⟨Z2310,Z6952,Z2310,Z2310⟩,⟨Z3506,(R Z7472 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z5196 u26 26) u90 90) u100 100),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1582,(R Z6409 u28 28),Z1582,Z1582⟩,⟨Z2596,Z7067,Z2596,Z2596⟩,⟨Z3722,Z7660,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5347 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u43 Z1773 43),Z6779,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2874 u117 117),Z7173,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z3880,(R Z7825 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4416,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),(R Z5498 u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2053,Z6885,Z2053,Z2053⟩,⟨Z3333,Z7367,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4953 u78 78) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1228,Z5750,Z1228,Z1228⟩,⟨(R u43 Z2407 43),Z6987,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3575,(R Z7512 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u12 Z548 12),Z5240,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6725,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z7088,Z2657,Z2657⟩,⟨Z3764,Z7717,Z3764,Z3764⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z5365 u26 26) u90 90),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1834,Z6799,Z1834,Z1834⟩,⟨(R (R Z2928 u118 118) u128 128),Z7201,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4540 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u94 Z1107 94),Z5580,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2083,Z6902,Z2083,Z2083⟩,⟨Z3382,Z7420,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4995 u78 78) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5852,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2449 u107 107),(R Z7020 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3620,(R Z7589 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z644,Z5312,Z644,Z644⟩,⟨(R u65 Z1689 65),Z6742,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,Z7123,Z2680,Z2680⟩,⟨Z3806,(R Z7760 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5390 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1922 u117 117),Z6818,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7236 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4266 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z950 84),(R (R Z5410 u26 26) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,(R Z6843 u28 28),Z1977,Z1977⟩,⟨(R (R Z3093 u28 28) u64 64),Z7269,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z247,(R Z4716 u117 117),Z247,Z247⟩,⟨(R u71 Z1163 71),Z5646,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2207 43),Z6934,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3469,(R Z7452 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z418 65),(R Z5040 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 (R (R Z1547 u78 78) u90 90) 94),Z6073,(R u94 (R (R Z1547 u78 78) u90 90) 94),(R u94 (R (R Z1547 u78 78) u90 90) 94)⟩,⟨(R u57 Z2518 57),Z7053,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,Z7631,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5334 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z6764,Z1756,Z1756⟩,⟨Z2848,Z7152,Z2848,Z2848⟩,⟨Z3862,Z7800,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4350 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5437 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2018 71),Z6863,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7297 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z4940 u26 26) u78 78) u90 90) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1208 u20 20),(R Z5701 u100 100),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2332,Z6960,Z2332,Z2332⟩,⟨Z3522,Z7480,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z5201 u26 26) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1594,(R Z6709 u116 116),Z1594,Z1594⟩,⟨(R (R Z2611 u118 118) u122 122),Z7071,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3738,(R Z7676 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5351 u26 26) u90 90),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1814 u100 100),(R Z6783 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2878,Z7185,Z2878,Z2878⟩,⟨Z3885,(R Z7832 u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4446,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z5508 u91 91),Z1076,Z1076⟩,⟨Z2059,Z6889,Z2059,Z2059⟩,⟨Z3341,(R Z7375 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4965 u78 78) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1250 57),(R Z5764 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u43 Z2413 43),(R (R Z6999 u28 28) u116 116),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3593,(R Z7520 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z5258,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1637,Z6730,Z1637,Z1637⟩,⟨(R Z2661 u116 116),Z7096,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3780,(R Z7734 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z811,(R (R (R Z5369 u26 26) u90 90) u117 117),Z811,Z811⟩,⟨Z1873,Z6805,Z1873,Z1873⟩,⟨(R u57 Z2939 57),Z7210,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4200⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4584,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u94 Z1116 94),(R Z5597 u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u121 Z2115 121),Z6906,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3388,Z7431,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z344 7),(R Z5004 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5860,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2453 u107 107),Z7030,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3642,(R Z7594 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z5316 u26 26) u90 90) u91 91),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1698 65),Z6747,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2691 u20 20),(R Z7129 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3823,(R (R Z7768 u28 28) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5394 u26 26) u90 90),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1928,Z6822,Z1928,Z1928⟩,⟨(R u57 Z3019 57),Z7243,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4275 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4308 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1987 7),Z6848,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7275,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z268,(R (R (R Z4921 u26 26) u78 78) u90 90),Z268,Z268⟩,⟨(R u71 Z1171 71),(R Z5669 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u43 Z2214 43) u44 44),Z6938,(R (R u43 Z2214 43) u44 44),(R (R u43 Z2214 43) u44 44)⟩,⟨Z3473,Z7461,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z427 65),(R Z5046 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1557,Z6181,Z1557,Z1557⟩,⟨(R u121 Z2547 121),Z7057,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,(R Z7641 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5338 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u100 100),Z6768,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2857,Z7157,Z2857,Z2857⟩,⟨Z3868,Z7809,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4360 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z5462 u91 91),Z1025,Z1025⟩,⟨(R u71 Z2023 71),Z6868,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,Z7302,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4945 u26 26) u78 78) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1217,(R Z5705 u100 100),Z1217,Z1217⟩,⟨(R (R Z2342 u110 110) u125 125),Z6973,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3545,(R Z7488 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R (R Z5205 u26 26) u90 90),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R Z1602 u91 91),Z6716,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2620,Z7075,Z2620,Z2620⟩,⟨Z3756,(R Z7703 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z774,(R (R (R Z5356 u26 26) u90 90) u100 100),Z774,Z774⟩,⟨Z1819,Z6787,Z1819,Z1819⟩,⟨Z2897,Z7191,Z2897,Z2897⟩,⟨(R (R (R Z4059 u26 26) u78 78) u90 90),(R Z7842 u116 116),(R (R (R Z4059 u26 26) u78 78) u90 90),(R (R (R Z4059 u26 26) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4464,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,Z5516,Z1088,Z1088⟩,⟨Z2072,Z6893,Z2072,Z2072⟩,⟨Z3357,Z7404,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z332 71),(R Z4983 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1353,Z5831,Z1353,Z1353⟩,⟨Z2429,(R Z7007 u116 116),Z2429,Z2429⟩,⟨Z3611,(R Z7544 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z615,Z5292,Z615,Z615⟩,⟨(R u94 Z1644 94),Z6734,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2667,Z7106,Z2667,Z2667⟩,⟨Z3789,(R Z7743 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5374 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1895,Z6809,Z1895,Z1895⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7217 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4236⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4644,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1132 7),Z5616,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z6915 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3437,Z7437,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z364 71),(R Z5013 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1475 94),Z5867,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7040,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3656,(R Z7603 u116 116),Z3656,Z3656⟩⟩,⟨⟨Z657,(R (R (R Z5321 u26 26) u90 90) u91 91),Z657,Z657⟩,⟨(R u65 Z1704 65),Z6751,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7134 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3829,Z7776,Z3829,Z3829⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5398 u26 26) u90 90),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6828,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3029 57),(R Z7250 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4285 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4318 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),(R (R Z5419 u91 91) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1995 7),Z6853,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7284,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z289,(R Z4931 u78 78),Z289,Z289⟩,⟨Z1182,(R Z5691 u100 100),Z1182,Z1182⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z6943,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3498,(R Z7466 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z436,(R Z5054 u78 78),Z436,Z436⟩,⟨Z1568,Z6281,Z1568,Z1568⟩,⟨Z2576,Z7061,Z2576,Z2576⟩,⟨Z3715,(R (R Z7650 u28 28) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5342 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1764 u100 100),Z6773,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2868,(R Z7165 u116 116),Z2868,Z2868⟩,⟨Z3876,Z7820,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4384,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R Z5489 u91 91),Z1046,Z1046⟩,⟨Z2044,Z6875,Z2044,Z2044⟩,⟨Z3326,Z7344,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4949 u26 26) u78 78) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,Z5730,Z1224,Z1224⟩,⟨(R Z2347 u125 125),(R Z6982 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3550,Z7503,Z3550,Z3550⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5209 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,Z6720,Z1606,Z1606⟩,⟨Z2651,Z7081,Z2651,Z2651⟩,⟨Z3760,Z7712,Z3760,Z3760⟩⟩,⟨⟨Z794,(R (R (R Z5360 u26 26) u90 90) u100 100),Z794,Z794⟩,⟨Z1825,Z6792,Z1825,Z1825⟩,⟨(R (R Z2904 u54 54) u64 64),Z7196,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4486 u100 100),Z88,Z88⟩,⟨(R (R Z1102 u30 30) u54 54),Z5541,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2079 u100 100),Z6898,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z336 7),(R Z4988 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),Z5846,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2437,(R Z7014 u116 116),Z2437,Z2437⟩,⟨Z3616,(R Z7564 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z625,Z5302,Z625,Z625⟩,⟨Z1659,(R Z6738 u28 28),Z1659,Z1659⟩,⟨Z2672,(R Z7116 u116 116),Z2672,Z2672⟩,⟨Z3800,(R (R Z7752 u28 28) u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z6813,Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z7227,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4259 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5632,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6920,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3445,Z7443,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z368 71),(R Z5030 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1484,Z5872,Z1484,Z1484⟩,⟨(R u108 Z2485 108),Z7044,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3666,Z7613,Z3666,Z3666⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5325 u26 26) u90 90) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1726,Z6755,Z1726,Z1726⟩,⟨Z2826,Z7140,Z2826,Z2826⟩,⟨Z3837,Z7781,Z3837,Z3837⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5402 u26 26) u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1954,Z6834,Z1954,Z1954⟩,⟨(R u57 Z3033 57),(R (R Z7255 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4291 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R (R Z5407 u26 26) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6840 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7263 u116 116),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4700,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z5637,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6927,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3455,(R Z7448 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z392 1),(R Z5037 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z6029,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2507,Z7050,Z2507,Z2507⟩,⟨Z3679,(R Z7625 u116 116),Z3679,Z3679⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5330 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,Z6761,Z1744,Z1744⟩,⟨Z2842,Z7146,Z2842,Z2842⟩,⟨Z3859,(R Z7796 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4342 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5432 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2012 71),Z6858,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3256,Z7294,Z3256,Z3256⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R (R Z4937 u26 26) u78 78) u90 90) u91 91),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1203 u20 20),(R (R Z5698 u100 100) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6953,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,Z7473,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z5197 u26 26) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1583,Z6513,Z1583,Z1583⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7068,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3733,Z7670,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,Z6780,Z1788,Z1788⟩,⟨(R Z2875 u117 117),Z7176,(R Z2875 u117 117),(R Z2875 u117 117)⟩,⟨Z3881,Z7826,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4420,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1073 u117 117),(R Z5500 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2054,Z6886,Z2054,Z2054⟩,⟨Z3335,(R Z7368 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4954 u78 78) u91 91) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1232,Z5751,Z1232,Z1232⟩,⟨(R u43 Z2408 43),(R Z6990 u116 116),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3579,Z7513,Z3579,Z3579⟩⟩,⟨⟨(R u12 Z551 12),Z5246,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u94 Z1633 94),Z6726,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2658,Z7090,Z2658,Z2658⟩,⟨Z3775,(R Z7721 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5366 u26 26) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1837,Z6800,Z1837,Z1837⟩,⟨(R (R Z2929 u116 116) u128 128),Z7203,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4548,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u94 Z1110 94),Z5586,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6903,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3384,(R Z7421 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4997 u78 78) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1447,Z5854,Z1447,Z1447⟩,⟨(R Z2450 u107 107),Z7024,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3632,(R Z7590 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5313 u26 26) u90 90) u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1692 65),Z6743,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2683,(R Z7126 u116 116),Z2683,Z2683⟩,⟨Z3809,(R (R Z7761 u28 28) u116 116),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5391 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1923 u117 117),(R Z6819 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7238 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4268 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4303 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),(R (R Z5411 u26 26) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1981 7),(R Z6845 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7270 u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z261,(R Z4720 u117 117),Z261,Z261⟩,⟨(R u71 Z1165 71),(R Z5648 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u43 Z2210 43) u44 44),Z6935,(R (R u43 Z2210 43) u44 44),(R (R u43 Z2210 43) u44 44)⟩,⟨Z3470,Z7454,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z421 65),(R Z5041 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,Z6081,Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z7054,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3692,(R Z7633 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5335 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z6765,Z1757,Z1757⟩,⟨Z2849,Z7153,Z2849,Z2849⟩,⟨Z3863,(R Z7801 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4352 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5438 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2019 71),Z6864,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7298,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4941 u26 26) u78 78) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1209 84),(R (R Z5702 u100 100) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2334,(R Z6961 u28 28),Z2334,Z2334⟩,⟨Z3524,(R Z7481 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z493,(R (R Z5202 u26 26) u90 90),Z493,Z493⟩,⟨Z1595,Z6713,Z1595,Z1595⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7072 u28 28),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3739,(R (R Z7695 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u12 Z764 12),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6784,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2884,(R Z7186 u116 116),Z2884,Z2884⟩,⟨Z3886,Z7834,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4450,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z5509 u100 100),Z1077,Z1077⟩,⟨Z2064,Z6890,Z2064,Z2064⟩,⟨Z3351,(R Z7390 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z329 71),(R Z4966 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),Z5818,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2418 43),Z7002,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3594,(R Z7537 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z5265,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1638,Z6731,Z1638,Z1638⟩,⟨(R Z2662 u116 116),(R Z7097 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3782,(R Z7736 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5370 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z6806,Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R Z7213 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4204⟩⟩,⟨⟨⟨Z141,Z4588,Z141,Z141⟩,⟨(R u94 Z1119 94),Z5606,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2117 121),(R Z6907 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3390,(R Z7432 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z361 71),(R Z5005 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5861,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,Z7037,Z2454,Z2454⟩,⟨Z3644,(R (R Z7595 u28 28) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z651,(R (R (R Z5317 u26 26) u90 90) u91 91),Z651,Z651⟩,⟨(R u65 Z1700 65),Z6748,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2692 u20 20),(R Z7130 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3824,Z7769,Z3824,Z3824⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5395 u26 26) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1931,Z6823,Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R Z7246 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4276 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4309 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1001 84),(R (R Z5415 u26 26) u90 90),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1990 7),Z6849,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7276 u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z269,(R Z4924 u78 78),Z269,Z269⟩,⟨(R u71 Z1172 71),(R Z5680 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2280 108),Z6939,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3475,Z7462,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z428 65),(R Z5048 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1560,Z6205,Z1560,Z1560⟩,⟨(R u121 Z2548 121),(R Z7058 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,(R Z7643 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5339 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1761 u100 100),(R Z6769 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2858,Z7158,Z2858,Z2858⟩,⟨Z3873,(R Z7810 u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4364 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R Z5463 u91 91),Z1032,Z1032⟩,⟨Z2030,Z6869,Z2030,Z2030⟩,⟨Z3321,(R Z7305 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4946 u26 26) u78 78) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1220 84),(R Z5706 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6975,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3546,(R Z7491 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R (R Z5206 u26 26) u90 90),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1603,Z6717,Z1603,Z1603⟩,⟨Z2623,Z7076,Z2623,Z2623⟩,⟨Z3757,Z7705,Z3757,Z3757⟩⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1821,Z6788,Z1821,Z1821⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7192 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R (R (R Z4060 u26 26) u78 78) u90 90),(R Z7846 u116 116),(R (R (R Z4060 u26 26) u78 78) u90 90),(R (R (R Z4060 u26 26) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4472 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5530 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2076,Z6894,Z2076,Z2076⟩,⟨Z3359,Z7406,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z333 71),(R Z4985 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1358,(R Z5833 u117 117),Z1358,Z1358⟩,⟨Z2430,Z7009,Z2430,Z2430⟩,⟨Z3613,Z7547,Z3613,Z3613⟩⟩,⟨⟨Z620,(R Z5294 u117 117),Z620,Z620⟩,⟨(R u94 Z1646 94),Z6735,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2668,Z7107,Z2668,Z2668⟩,⟨Z3794,(R (R Z7746 u28 28) u116 116),Z3794,Z3794⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5375 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z6810,Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z7220,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4648,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1135 7),Z5625,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u107 107),Z6916,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3439,Z7439,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z365 71),(R Z5014 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1476 94),Z5868,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7041,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3658,Z7604,Z3658,Z3658⟩⟩,⟨⟨Z663,(R (R (R Z5322 u26 26) u90 90) u91 91),Z663,Z663⟩,⟨Z1712,Z6752,Z1712,Z1712⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7135 u28 28) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3830,Z7777,Z3830,Z3830⟩⟩,⟨⟨Z897,(R (R (R Z5399 u26 26) u90 90) u117 117),Z897,Z897⟩,⟨(R (R Z1949 u46 46) u54 54),Z6830,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7251 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R (R Z4286 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4322 u91 91) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1008 84),(R Z5420 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1996 7),(R Z6854 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7285 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z292,(R Z4932 u78 78),Z292,Z292⟩,⟨Z1184,(R Z5692 u100 100),Z1184,Z1184⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R Z6944 u116 116),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨Z3500,Z7468,Z3500,Z3500⟩⟩,⟨⟨Z440,(R Z5056 u78 78),Z440,Z440⟩,⟨Z1574,Z6313,Z1574,Z1574⟩,⟨(R Z2581 u54 54),Z7063,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3716,Z7653,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5344 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z6774,Z1765,Z1765⟩,⟨Z2869,Z7166,Z2869,Z2869⟩,⟨Z3877,(R Z7821 u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4392,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R Z5494 u91 91),Z1049,Z1049⟩,⟨Z2047,(R Z6876 u116 116),Z2047,Z2047⟩,⟨Z3327,(R Z7357 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4950 u26 26) u78 78) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1225 84),Z5736,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2401,Z6983,Z2401,Z2401⟩,⟨Z3551,Z7505,Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5221 u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1614,Z6722,Z1614,Z1614⟩,⟨Z2652,Z7083,Z2652,Z2652⟩,⟨Z3761,Z7713,Z3761,Z3761⟩⟩,⟨⟨Z804,(R (R (R Z5361 u26 26) u90 90) u100 100),Z804,Z804⟩,⟨Z1828,Z6793,Z1828,Z1828⟩,⟨Z2914,Z7197,Z2914,Z2914⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,Z5550,Z1103,Z1103⟩,⟨Z2080,(R Z6899 u116 116),Z2080,Z2080⟩,⟨Z3376,Z7416,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z337 7),(R Z4989 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),(R Z5847 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2441,Z7016,Z2441,Z2441⟩,⟨Z3617,(R Z7568 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z637,(R Z5303 u117 117),Z637,Z637⟩,⟨(R u1 Z1663 1),Z6739,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,(R Z7118 u28 28),Z2674,Z2674⟩,⟨Z3801,(R Z7753 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5379 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,Z6815,Z1919,Z1919⟩,⟨(R u121 Z2962 121),(R Z7228 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4260 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4668,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5633,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6922 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3446,(R Z7444 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z369 71),(R Z5031 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1485,Z5961,Z1485,Z1485⟩,⟨(R u108 Z2487 108),Z7045,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3668,Z7615,Z3668,Z3668⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5326 u26 26) u90 90) u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1729,Z6756,Z1729,Z1729⟩,⟨Z2827,Z7142,Z2827,Z2827⟩,⟨Z3839,(R Z7785 u116 116),Z3839,Z3839⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5403 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1957,Z6836,Z1957,Z1957⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7256 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,(R (R Z4292 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R (R (R Z5408 u26 26) u90 90) u117 117),Z943,Z943⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6841 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3071,Z7265,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4704,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5640,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2200 43),(R Z6930 u116 116),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3456,(R Z7450 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5038 u78 78) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6041,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u57 Z2509 57),(R Z7051 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,Z7626,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5332 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,(R Z6762 u116 116),Z1746,Z1746⟩,⟨Z2843,Z7147,Z2843,Z2843⟩,⟨Z3860,Z7797,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4344 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5433 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2013 71),Z6860,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3257,Z7295,Z3257,Z3257⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4938 u26 26) u78 78) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1205 u20 20),(R Z5699 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6954,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,Z7476,Z3519,Z3519⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5198 u26 26) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1588,(R Z6549 u28 28),Z1588,Z1588⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7069,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3735,(R Z7671 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5349 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1803,Z6781,Z1803,Z1803⟩,⟨Z2876,(R Z7178 u28 28),Z2876,Z2876⟩,⟨Z3882,(R Z7830 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4422 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u117 117),(R Z5502 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2055,Z6887,Z2055,Z2055⟩,⟨Z3337,Z7370,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4960 u78 78) u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z5752,Z1235,Z1235⟩,⟨Z2411,Z6991,Z2411,Z2411⟩,⟨Z3589,Z7515,Z3589,Z3589⟩⟩,⟨⟨(R u12 Z557 12),(R Z5251 u100 100),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u94 Z1634 94),Z6728,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2659,(R Z7093 u116 116),Z2659,Z2659⟩,⟨Z3776,(R Z7725 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5367 u26 26) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1839 u44 44),Z6803,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7204,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4560,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 Z1113 94),(R Z5591 u100 100),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u57 Z2089 57),Z6904,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,Z7423,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5000 u78 78) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,Z5855,Z1461,Z1461⟩,⟨Z2451,(R Z7025 u116 116),Z2451,Z2451⟩,⟨Z3633,(R Z7591 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5314 u26 26) u90 90) u91 91),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1694 65),Z6745,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2688 u20 20),Z7127,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3818,(R (R Z7766 u28 28) u116 116),Z3818,Z3818⟩⟩,⟨⟨Z859,(R (R Z5392 u26 26) u90 90),Z859,Z859⟩,⟨Z1924,Z6820,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7239,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4272 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4304 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z997 84),(R (R (R Z5412 u26 26) u90 90) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1984 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7272,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z265,Z4724,Z265,Z265⟩,⟨(R u71 Z1167 71),(R Z5660 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u43 Z2212 43) u44 44),(R Z6936 u28 28),(R (R u43 Z2212 43) u44 44),(R (R u43 Z2212 43) u44 44)⟩,⟨Z3471,Z7458,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z422 65),(R Z5042 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1554,Z6089,Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z7055,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3696,Z7634,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,Z6766,Z1758,Z1758⟩,⟨Z2850,Z7155,Z2850,Z2850⟩,⟨Z3864,Z7803,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4356 u91 91) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5449 u91 91) u100 100),Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z6866,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7299,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4942 u26 26) u78 78) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1212,(R (R Z5703 u100 100) u117 117),Z1212,Z1212⟩,⟨Z2336,Z6965,Z2336,Z2336⟩,⟨Z3531,Z7482,Z3531,Z3531⟩⟩,⟨⟨(R u43 (R u12 Z497 12) 43),(R (R Z5203 u26 26) u90 90),(R u43 (R u12 Z497 12) 43),(R u43 (R u12 Z497 12) 43)⟩,⟨(R Z1600 u91 91),Z6714,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2613,Z7073,Z2613,Z2613⟩,⟨Z3750,Z7699,Z3750,Z3750⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6785,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2885,Z7189,Z2885,Z2885⟩,⟨(R Z4056 u78 78),(R Z7835 u116 116),(R Z4056 u78 78),(R Z4056 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4452,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z5510,Z1079,Z1079⟩,⟨Z2070,(R Z6891 u28 28),Z2070,Z2070⟩,⟨Z3352,Z7399,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z330 71),(R Z4978 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),Z5821,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2420 43),Z7003,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3595,Z7539,Z3595,Z3595⟩⟩,⟨⟨Z599,Z5266,Z599,Z599⟩,⟨Z1640,Z6732,Z1640,Z1640⟩,⟨(R Z2663 u116 116),Z7100,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3784,(R Z7738 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5371 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z6807,Z1885,Z1885⟩,⟨(R u57 Z2945 57),Z7214,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4216⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4624,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1125 u118 118),Z5607,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2119 121),Z6910,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3433,Z7435,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z362 71),(R Z5009 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5864 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2463,Z7038,Z2463,Z2463⟩,⟨Z3645,(R Z7596 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z653,(R (R (R Z5319 u26 26) u90 90) u91 91),Z653,Z653⟩,⟨(R u65 Z1701 65),Z6749,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,(R Z7131 u28 28),Z2735,Z2735⟩,⟨Z3825,Z7771,Z3825,Z3825⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5396 u26 26) u90 90),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1937,Z6826,Z1937,Z1937⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7247,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R (R Z4283 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4311 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1002 84),(R (R Z5416 u26 26) u90 90),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1992 7),Z6850,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3211,Z7277,Z3211,Z3211⟩⟩,⟨⟨Z270,(R Z4926 u78 78),Z270,Z270⟩,⟨(R u71 Z1174 71),(R Z5685 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z6940,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3489,Z7463,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5052 u78 78) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1563,(R Z6225 u116 116),Z1563,Z1563⟩,⟨(R Z2556 u117 117),Z7059,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3712,(R Z7645 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1762 u100 100),Z6771,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2859,(R Z7161 u116 116),Z2859,Z2859⟩,⟨Z3874,(R Z7815 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4372,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R Z5472 u91 91),Z1038,Z1038⟩,⟨Z2041,Z6871,Z2041,Z2041⟩,⟨Z3322,(R Z7322 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4947 u26 26) u78 78) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1221 84),(R Z5707 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6976,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3547,Z7496,Z3547,Z3547⟩⟩,⟨⟨(R u43 Z509 43),(R (R Z5207 u26 26) u90 90),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R Z1604 u91 91),Z6718,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2632,Z7077,Z2632,Z2632⟩,⟨Z3758,Z7707,Z3758,Z3758⟩⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1822,Z6790,Z1822,Z1822⟩,⟨(R (R Z2900 u54 54) u64 64),Z7193,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z4064 u78 78) u91 91),(R Z7848 u116 116),(R (R Z4064 u78 78) u91 91),(R (R Z4064 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4474 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5531 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2077 u100 100),Z6895,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3372,(R Z7409 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z334,(R Z4986 u78 78),Z334,Z334⟩,⟨(R Z1362 u28 28),Z5835,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2431,Z7010,Z2431,Z2431⟩,⟨Z3614,(R Z7550 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z621,(R Z5299 u117 117),Z621,Z621⟩,⟨Z1649,Z6736,Z1649,Z1649⟩,⟨Z2669,(R Z7108 u28 28),Z2669,Z2669⟩,⟨Z3795,(R Z7749 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5376 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,Z6811,Z1898,Z1898⟩,⟨(R u121 Z2956 121),(R Z7225 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4248⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4654,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1137 7),Z5627,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z6917,Z2136,Z2136⟩,⟨Z3441,Z7441,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z366 71),(R Z5018 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1479 94),(R Z5869 u117 117),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7042,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3661,(R Z7610 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R (R Z5323 u26 26) u90 90) u91 91) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1723,Z6753,Z1723,Z1723⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7136 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3832,Z7779,Z3832,Z3832⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5400 u26 26) u90 90),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6832,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3031 57),(R Z7252 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4287 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4328 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1010 84),(R Z5421 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1997 7),Z6855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7290 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4933 u78 78) u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1191,(R Z5693 u100 100),Z1191,Z1191⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R Z6949 u28 28),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨Z3501,Z7469,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z453 12),(R (R (R Z5193 u26 26) u90 90) u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1578,Z6329,Z1578,Z1578⟩,⟨(R Z2582 u54 54),Z7065,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3718,(R Z7658 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5345 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u43 Z1767 43),Z6776,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R Z2872 u117 117),(R Z7170 u116 116),(R Z2872 u117 117),(R Z2872 u117 117)⟩,⟨Z3878,Z7822,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4404,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1060,(R (R Z5495 u91 91) u117 117),Z1060,Z1060⟩,⟨Z2048,(R Z6881 u116 116),Z2048,Z2048⟩,⟨Z3328,(R Z7359 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4951 u26 26) u78 78) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1226 84),Z5737,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2402 43),Z6985,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3572,Z7506,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5222,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6723,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z7084,Z2655,Z2655⟩,⟨Z3762,Z7715,Z3762,Z3762⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z5362 u26 26) u90 90) u100 100),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1830,Z6794,Z1830,Z1830⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7199,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4508 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u94 Z1104 94),Z5564,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2081 u100 100),Z6900,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3378,Z7417,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z338 7),(R Z4990 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1366 u28 28),Z5850,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2443,Z7017,Z2443,Z2443⟩,⟨Z3618,(R Z7578 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z638,(R Z5308 u117 117),Z638,Z638⟩,⟨(R u1 Z1666 1),Z6740,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2677,Z7119,Z2677,Z2677⟩,⟨Z3803,(R Z7754 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5380 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1920 u117 117),(R Z6816 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),Z7231,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4672,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5634 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2164 108),Z6923,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3449,(R Z7445 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5032 u78 78) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1487,Z5969,Z1487,Z1487⟩,⟨Z2489,Z7046,Z2489,Z2489⟩,⟨Z3670,(R Z7616 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z705,(R (R Z5327 u26 26) u90 90),Z705,Z705⟩,⟨Z1734,Z6757,Z1734,Z1734⟩,⟨Z2828,(R Z7143 u116 116),Z2828,Z2828⟩,⟨Z3841,Z7788,Z3841,Z3841⟩⟩,⟨⟨Z917,(R (R (R Z5404 u26 26) u90 90) u117 117),Z917,Z917⟩,⟨Z1963,(R Z6837 u116 116),Z1963,Z1963⟩,⟨(R u121 Z3045 121),Z7257,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4294 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32076 ok32076)
