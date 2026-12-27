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
private def s34914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 7453376406470775062560) (lf 57349)) (node (lf 15235063971) (lf 1117019159478976523) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 8486457142587358347328) (lf 125907840311429) (lf 125907840311429)) (node (lf 110621361578709332299202606) (lf 5682272791614206427148) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1155211) (lf 126453166161948) (lf 909828291207708714) (lf 1155211)) (node (lf 1417261) (lf 1026937269984591900) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 9371972933313251541088) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 7305586274501646270484) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252833928) (lf 105562176487478) (lf 1071967769371410506) (lf 7674638256168252833928)) (node (lf 16174686353) (lf 9150666019036560490540) (lf 16174686353) (lf 16174686353)) (node (lf 6375923735) (lf 5534689829625983565832) (lf 6375923735) (lf 6375923735)) (node (lf 3375389) (lf 6272586621870053474326) (lf 3375389) (lf 3375389))) (node (node (lf 981886983751221386) (lf 1144019867797536832) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200686117039) (lf 954865381221548086) (lf 140200686117039) (lf 140200686117039)) (node (lf 6778806307) (lf 828753600028393480) (lf 6778806307) (lf 6778806307)) (node (lf 3342661) (lf 828750302701420570) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335431) (lf 3449251) (lf 7453277329477995986980) (lf 1335431)) (node (lf 11611185315) (lf 1008900880973791260) (lf 11611185315) (lf 11611185315)) (node (lf 14027382921) (lf 9371972915721065496640) (lf 14027382921) (lf 14027382921)) (node (lf 62129856716849) (lf 7453178237092054122508) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 918828891648401546) (lf 954857688331354156) (lf 909828291610361904) (lf 918828891648401546)) (node (lf 11879686285) (lf 1144037459110920220) (lf 11879686285) (lf 11879686285)) (node (lf 62127843434573) (lf 9372063014101892137072) (lf 62127843434573) (lf 62127843434573)) (node (lf 140204310257855) (lf 8781343814799604269076) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7748434236364146507923) (lf 126453166161974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461588500) (lf 1008908577555300404) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1558295504352788506) (lf 6051207670890045292552) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326247) (lf 720658410730946582) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 1035944469373550603) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 116555346772022) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909249589412) (lf 828759097586614280) (lf 125909249589412) (lf 125909249589412)) (node (lf 3260753) (lf 909828290133966874) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 828759099599880230) (lf 4630618117)) (node (lf 1035923583015338118) (lf 131948911951900) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 9371927890719907987540) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 7453223273088327909388) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 102263641554996) (lf 108864000032838) (lf 1695889)) (node (lf 12819243183) (lf 864785690750533676) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579089) (lf 909815093511405600) (lf 132505178579089) (lf 132505178579089)) (node (lf 3416479) (lf 828752501322055700) (lf 3416479) (lf 3416479))) (node (node (lf 14228299908) (lf 1035930178205564986) (lf 14228299908) (lf 14228299908)) (node (lf 1414164371814629402) (lf 981901273039798324) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701855) (lf 6272586614173472079880) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326257) (lf 8191120063133374562326) (lf 3326257) (lf 3326257))) (node (node (lf 8191210140627843104918) (lf 1080983766665396314) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 125351439925302) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 8191210127429340741640) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 6272640670563140157472) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 102258473926667) (lf 8191246172719034187814) (lf 319495)) (node (lf 1400875) (lf 1116994970222805020) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1144030862041235540) (lf 114912724082885) (lf 114912724082885)) (node (lf 958517) (lf 8191210129628363997196) (lf 958517) (lf 958517))) (node (node (lf 2214731785) (lf 126452897726516) (lf 999903577860980798) (lf 2214731785)) (node (lf 91882494649641645491191824) (lf 8265096202707324796972) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569875) (lf 5460866824533992112136) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 999900282278887444) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 1008911876090232843) (lf 1269787) (lf 1269787)) (node (lf 12886425772) (lf 1117015860944044084) (lf 12886425772) (lf 12886425772)) (node (lf 1144036915530023070) (lf 7453205256490795139080) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522875) (lf 7453340372176197894166) (lf 3522875) (lf 3522875))) (node (node (lf 123158188531870) (lf 1117015860944044043) (lf 123158188531870) (lf 123158188531870)) (node (lf 11953868503918561476612) (lf 8265096210403906191418) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61030076604459) (lf 5534689831825006821388) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457381) (lf 7453277327278972731424) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548869) (lf 3457393) (lf 8781559994178788212768) (lf 548869)) (node (lf 12013887651) (lf 1144040758518464614) (lf 12013887651) (lf 12013887651)) (node (lf 5302181955) (lf 8265123235300205346880) (lf 5302181955) (lf 5302181955)) (node (lf 140203907735727) (lf 7305586270103599759372) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1155085) (lf 136348502523932) (lf 7453340383171314171946) (lf 1155085)) (node (lf 26941055082509) (lf 1117009263874179100) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 9150666047623862812768) (lf 14027448523) (lf 14027448523)) (node (lf 206716307144808) (lf 675621314945531924) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1812127763) (lf 116557292929078) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 116553870131252) (lf 3691421747) (lf 3691421747)) (node (lf 1540295950055555094) (lf 6272559592575707807752) (lf 1540295950055555094) (lf 1540295950055555094)) (node (lf 3490077) (lf 8191048005539336503318) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 1035940073810214988) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 954868679756480566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789635) (lf 7453232278088559411208) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 7453205266386399789082) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 3187075) (lf 101166076461092) (lf 1597579)) (node (lf 15369347237) (lf 1116987273641295900) (lf 15369347237) (lf 15369347237)) (node (lf 1613961) (lf 8486457149184428113996) (lf 1613961) (lf 1613961)) (node (lf 1657386792661942320) (lf 6125039685380314759180) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 385041) (lf 1035922479140667403) (lf 8191237171017337569328) (lf 385041)) (node (lf 3288719403) (lf 1144039658134208540) (lf 3288719403) (lf 3288719403)) (node (lf 12396716465226540220432) (lf 891787500862357512) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140204243140798) (lf 6493974571253223391252) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 29139004465171) (lf 136348502523958) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437260579116744491030) (lf 981890277923356724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245001371) (lf 828744803935240200) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 8781388851895389683734) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 1117009264881107028) (lf 6375596055) (lf 6375596055)) (node (lf 12953526433) (lf 1008926169741606966) (lf 12953526433) (lf 12953526433)) (node (lf 61029942616135) (lf 7674638242969750470664) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424597) (lf 8191210137324945391642) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 9060122635) (lf 855785095410728998) (lf 9463472261)) (node (lf 12416589991) (lf 105557411676188) (lf 12416589991) (lf 12416589991)) (node (lf 981897982156300426) (lf 9150593983432754987092) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 679987) (lf 7010528436916257636364) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 105557411659787) (lf 111063023288394) (lf 1302663)) (node (lf 16040452267) (lf 1026915279751790636) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906966672) (lf 101166210785318) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3547567) (lf 828753600833699860) (lf 3547567) (lf 3547567))) (node (node (lf 450583) (lf 1116994970222805003) (lf 450583) (lf 450583)) (node (lf 12819325099) (lf 116555346772020) (lf 12819325099) (lf 12819325099)) (node (lf 123710025195727) (lf 7305604282303086018568) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473717) (lf 7305703369191469744150) (lf 3473717) (lf 3473717))) (node (node (lf 4362346525) (lf 1144034161448697946) (lf 4362346525) (lf 4362346525)) (node (lf 14161600707) (lf 1117019159478976566) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 882780300735184904) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277151) (lf 7231871362397781671968) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 112159514787868) (lf 909818391173873702) (lf 1368199)) (node (lf 58827831861283) (lf 1026926274868150300) (lf 58827831861283) (lf 58827831861283)) (node (lf 114362968260804) (lf 8486511200076538052698) (lf 114362968260804) (lf 114362968260804)) (node (lf 991351) (lf 7674755338759085572108) (lf 991351) (lf 991351))) (node (node (lf 5436088337) (lf 9329000500) (lf 8191264204709729747014) (lf 5436088337)) (node (lf 132503030849709) (lf 9150539918246993887276) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531287650685304900) (lf 6051162634893771505672) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3260687) (lf 7453367392674450538516) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 1035933474257109003) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 1080989262411497524) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556818464) (lf 6125057697579801018376) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309887) (lf 882787997316579350) (lf 3309887) (lf 3309887))) (node (node (lf 1335331) (lf 1144037459983581280) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 9150566947541339553850) (lf 13758931139) (lf 13758931139)) (node (lf 1630363545428901930) (lf 6124985642184786214924) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3211625) (lf 882806692772347936) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 548899) (lf 3424627) (lf 7453232293481722200100) (lf 548899)) (node (lf 55528357404707) (lf 139647305891946) (lf 55528357404707) (lf 55528357404707)) (node (lf 12027736546106338197510) (lf 8412724209487914467392) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1144046262788341934) (lf 5903651734897633214476) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 80999653353768227677749252) (lf 139647305891868) (lf 882798992432857130) (lf 80999653353768227677749252)) (node (lf 1351106279510409228) (lf 119853881704476) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198023) (lf 1144039658134257764) (lf 13893198023) (lf 13893198023)) (node (lf 2089087) (lf 6272586620770541846548) (lf 2089087) (lf 2089087))) (node (node (lf 10403094675) (lf 119852807667723) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 126450682740788) (lf 3959873587) (lf 3959873587)) (node (lf 2040033) (lf 7231790284410349322248) (lf 2040033) (lf 2040033)) (node (lf 3326241) (lf 6493974572352735019030) (lf 3326241) (lf 3326241))) (node (node (lf 1279039888305635340) (lf 1117004866834595916) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1144019871287591070) (lf 105560230330422) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1876069) (lf 6494019600652427411464) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 828753601236353050) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 891802893152731172) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 105557411659804) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829174317131) (lf 1008918473831350348) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507124760752) (lf 7231844329804901122060) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 385055) (lf 1116987273641295879) (lf 909823888732012592) (lf 385055)) (node (lf 3154468903) (lf 139646433312796) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 792710508083281932) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 7305631310497920057364) (lf 3195139) (lf 3195139))) (node (node (lf 5704425477) (lf 139647305891894) (lf 5704425477) (lf 5704425477)) (node (lf 11437512784544503480342) (lf 1116998268757737524) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060489179290) (lf 7453160220494521352200) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391789) (lf 7231871356900223533078) (lf 3391789) (lf 3391789))) (node (node (lf 12819112095) (lf 1144030862041055243) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 1144034160575987766) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 855785093397463048) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 7674755346455666966554) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074117765) (lf 136348770959367) (lf 936849888703545382) (lf 11074117765)) (node (lf 11879620745) (lf 123151745204252) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 9150611997831264501844) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 7010555458514021908492) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 116553870114827) (lf 1071978769453793374) (lf 1695903)) (node (lf 1450033) (lf 9150422824656682041388) (lf 1450033) (lf 1450033)) (node (lf 745555) (lf 111063023394890) (lf 745555) (lf 745555)) (node (lf 3227913) (lf 7453250299084138692628) (lf 3227913) (lf 3227913))) (node (node (lf 10134634630) (lf 918839886160166976) (lf 10134634630) (lf 10134634630)) (node (lf 105015911276715) (lf 1008926169741606964) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202833862815) (lf 693629116385280008) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408183) (lf 855785094336987158) (lf 3408183) (lf 3408183))) (node (node (lf 6509830161) (lf 1035951068658057312) (lf 6509830161) (lf 6509830161)) (node (lf 8338874188302428700867) (lf 1144046255204073526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 891787499989942280) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408225) (lf 8191102054232423186464) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1188959098322862084) (lf 119852807454731) (lf 8781650069469870669862) (lf 1188959098322862084)) (node (lf 90068884532267569981440010) (lf 1144019866924613660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968211596) (lf 9150612001129799385178) (lf 114362968211596) (lf 114362968211596)) (node (lf 8523800631) (lf 5903633724897170210836) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 136347495333899) (lf 936857581124190278) (lf 11879456909)) (node (lf 12953460909) (lf 9150566939844758159404) (lf 12953460909) (lf 12953460909)) (node (lf 14295916741) (lf 828739306377019400) (lf 14295916741) (lf 14295916741)) (node (lf 3424537) (lf 891794097059708948) (lf 3424537) (lf 3424537))) (node (node (lf 85232590957989897410068490) (lf 105562445267008) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 1080990361923141684) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321425) (lf 7010501413119470108680) (lf 15101321425) (lf 15101321425)) (node (lf 3440961) (lf 8191264178321450680342) (lf 3440961) (lf 3440961))) (node (node (lf 6644080675) (lf 1117018060974129252) (lf 6644080675) (lf 6644080675)) (node (lf 125908377182403) (lf 1116994970223198266) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856929895) (lf 7010429357724455305228) (lf 62129856929895) (lf 62129856929895)) (node (lf 3359083) (lf 999900283084193824) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7453250307880231714852) (lf 1204357)) (node (lf 55528357404677) (lf 94561490010140) (lf 55528357404677) (lf 55528357404677)) (node (lf 14027382981) (lf 9371954901322555981888) (lf 14027382981) (lf 14027382981)) (node (lf 1144045712428351662) (lf 828747003226963980) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 112711552868493) (lf 94561624227851) (lf 909820590197129258) (lf 112711552868493)) (node (lf 11611234469) (lf 1035951066443415580) (lf 11611234469) (lf 11611234469)) (node (lf 16040714439) (lf 9150666050922397696102) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563509310) (lf 7231817312605183361044) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013723795) (lf 123154631229494) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 139646432886836) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033349713947) (lf 8191020976244990836744) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 7305631311597431685142) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 981901276328181844) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 981901273039798326) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604253569890156580) (lf 7453250292487068925960) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490125) (lf 7453250302382673575962) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 6494019617145101828134) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 123151745187868) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 9150666036628746534988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958563) (lf 8191075021639542636556) (lf 958563) (lf 958563))) (node (node (lf 1187979) (lf 1144008872681259052) (lf 999903583229689918) (lf 1187979)) (node (lf 7449468967) (lf 954857684640104492) (lf 7449468967) (lf 7449468967)) (node (lf 16174948557) (lf 765696606900404250) (lf 16174948557) (lf 16174948557)) (node (lf 3293443) (lf 720657311219318804) (lf 3293443) (lf 3293443))) (node (node (lf 116558232961156) (lf 981886982677020730) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576115739) (lf 1035940071326974004) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338139) (lf 8781325793804024987656) (lf 6510338139) (lf 6510338139)) (node (lf 3178801) (lf 828755799991205910) (lf 3178801) (lf 3178801))) (node (node (lf 14966579355) (lf 1026940571136852058) (lf 14966579355) (lf 14966579355)) (node (lf 6644342851) (lf 1080987063388209206) (lf 6644342851) (lf 6644342851)) (node (lf 131407143526567) (lf 999900281473581064) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539287) (lf 828752502127362080) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13221798021) (lf 3489890315) (lf 7453340380972290916390) (lf 13221798021)) (node (lf 96768164659336) (lf 136347495350300) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495239061920104516) (lf 9150621005030519259220) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 135255098540210) (lf 909828289194442764) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1140957193) (lf 123154362794036) (lf 891817186803892286) (lf 1140957193)) (node (lf 62125695672337) (lf 7822338316140471222316) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698586323) (lf 111058526994506) (lf 14698586323) (lf 14698586323)) (node (lf 3195149) (lf 7453277320681902964756) (lf 3195149) (lf 3195149))) (node (node (lf 2214780937) (lf 954868683447631936) (lf 2214780937) (lf 2214780937)) (node (lf 855786745484361882) (lf 1117012562409111604) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008928926708908190) (lf 6493974564656153624584) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391803) (lf 936849887629803542) (lf 3391803) (lf 3391803))) (node (node (lf 123708011454623) (lf 123152416636939) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042086981) (lf 8265006138411358617658) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621357445551800420) (lf 909801898499457032) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3539297) (lf 7453250305681208459296) (lf 3539297) (lf 3539297)))) (node (node (node (lf 106507) (lf 123154631229468) (lf 7453277332776530870314) (lf 106507)) (node (lf 783720904639398026) (lf 1117004865827602460) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 9372063002007264231514) (lf 6376005711) (lf 6376005711)) (node (lf 17114800375) (lf 6493929535256949604372) (lf 17114800375) (lf 17114800375))) (node (node (lf 14026940553) (lf 139647305891892) (lf 8191291228506517274698) (lf 14026940553)) (node (lf 132504104607917) (lf 8486529189186280128556) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376022087) (lf 7674476113383164837896) (lf 6376022087) (lf 6376022087)) (node (lf 3244315) (lf 8781559987581718446100) (lf 3244315) (lf 3244315))) (node (node (lf 120409073868947) (lf 1116998268757737483) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251527134608856825886) (lf 1117024657037197364) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709957996704) (lf 8191093033839028895752) (lf 123709957996704) (lf 123709957996704)) (node (lf 3547567) (lf 6051252716781923729434) (lf 3547567) (lf 3547567))) (node (node (lf 6644129827) (lf 126450951569419) (lf 6644129827) (lf 6644129827)) (node (lf 15369674949) (lf 9150503900445091135552) (lf 15369674949) (lf 15369674949)) (node (lf 69826572574799) (lf 7674512144379207122956) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506539) (lf 7453340377673756033056) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 90117) (lf 3309935) (lf 7674755349754201849888) (lf 90117)) (node (lf 11476983971) (lf 1117019160754192486) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 954868681233039424) (lf 125908377182341) (lf 125908377182341)) (node (lf 140203907735783) (lf 5903633720499123699724) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269899) (lf 9060565020) (lf 936849888971980842) (lf 1269899)) (node (lf 26941055131685) (lf 1035944469373550620) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 9371981940512506298464) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 7453160227091591118868) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1204243) (lf 105557411676171) (lf 999913473465630800) (lf 1204243)) (node (lf 132504104607889) (lf 9372062976718496792620) (lf 132504104607889) (lf 132504104607889)) (node (lf 1540295950055653446) (lf 5682263782215928414216) (lf 1540295950055653446) (lf 1540295950055653446)) (node (lf 3391773) (lf 7010456384819777716246) (lf 3391773) (lf 3391773))) (node (node (lf 8043618172539877081226) (lf 981896878281670732) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117023) (lf 981886979388424246) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181492323) (lf 7010510420318724866056) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 7010483408616565243930) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 3473785) (lf 855785095276511268) (lf 1597575)) (node (lf 15369281699) (lf 1026915279751708700) (lf 15369281699) (lf 15369281699)) (node (lf 1630345) (lf 1116998268758081600) (lf 1630345) (lf 1630345)) (node (lf 62129454063665) (lf 7674539165976971395084) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918828891447050372) (lf 981879286095626284) (lf 936849889374634032) (lf 918828891447050372)) (node (lf 11611185293) (lf 1035953265466703900) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192781) (lf 675614718748180488) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773386943) (lf 6051252713483388846100) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1220629) (lf 9329000502) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 1116994970222805044) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765570287405265141786) (lf 6124994647185017716744) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162411) (lf 8781370837496880168982) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 116557293109332) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 1080980466318344246) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909249589412) (lf 7010555456314998652936) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342673) (lf 999900282681540634) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 7010555472807673069606) (lf 2483200005)) (node (lf 11879637157) (lf 136347495333916) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 8412724220483030745172) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 828753600296828940) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 102258474123275) (lf 1071965575314260038) (lf 1302667)) (node (lf 16040468655) (lf 918828887084285996) (lf 16040468655) (lf 16040468655)) (node (lf 16175079633) (lf 936836691275677728) (lf 16175079633) (lf 16175079633)) (node (lf 3449251) (lf 7453223277486374420500) (lf 3449251) (lf 3449251))) (node (node (lf 3691175955) (lf 102261695397899) (lf 3691175955) (lf 3691175955)) (node (lf 1414164371814563866) (lf 1008922871206674484) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376087631) (lf 6493947543058389352456) (lf 6376087631) (lf 6376087631)) (node (lf 3375413) (lf 8781415873493153955862) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 1117012562409111563) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1117018059967332406) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 8781505937789120135176) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 6494001599448057430048) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 102263909990428) (lf 891803992664358950) (lf 581639)) (node (lf 58827831877675) (lf 954868679756480540) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 9150666041026793046100) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023543) (lf 7453367388276404027404) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 126450682724363) (lf 909834883848290372) (lf 3288473609)) (node (lf 11216124835161333678096) (lf 8412670155297269645356) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 981901281160872082) (lf 5534653800828964536328) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162383) (lf 101165002719252) (lf 3162383) (lf 3162383))) (node (node (lf 32437673631771) (lf 1026926277217255488) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 1144037459110920244) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7674566185375712411656) (lf 1843297) (lf 1843297)) (node (lf 3211583) (lf 8191210135125922136086) (lf 3211583) (lf 3211583))) (node (node (lf 1008911880453079184) (lf 1117015862219309152) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953940561512599404548) (lf 9150539925943575281722) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 58830516477995) (lf 5682263784414951669772) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506533) (lf 8191147090228696973344) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3482023) (lf 936836690403262496) (lf 286731)) (node (lf 15235113123) (lf 131950724382826) (lf 15235113123) (lf 15235113123)) (node (lf 56630151012419) (lf 8855419045659984740416) (lf 56630151012419) (lf 56630151012419)) (node (lf 140203773452495) (lf 7453160222693544607756) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 24740957921293) (lf 136347495137291) (lf 8781505956480817807402) (lf 24740957921293)) (node (lf 1351106279510458404) (lf 1144030862041055260) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448519) (lf 9372063005305799114848) (lf 14027448519) (lf 14027448519)) (node (lf 16712130745) (lf 5903651739295679725588) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570224147) (lf 116553870131211) (lf 5570224147) (lf 5570224147)) (node (lf 3959857203) (lf 119852807667764) (lf 3959857203) (lf 3959857203)) (node (lf 1843413) (lf 6493920521460625080328) (lf 1843413) (lf 1843413)) (node (lf 3522845) (lf 6051252714582900473878) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 112159515033676) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287689390) (lf 981890277923356726) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15369789603) (lf 7674593206973476683784) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 7674566195271317061658) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 3219847) (lf 7453340379872779288612) (lf 1335443)) (node (lf 15369281669) (lf 1144008871808172060) (lf 15369281669) (lf 15369281669)) (node (lf 1712265) (lf 954875278302806092) (lf 1712265) (lf 1712265)) (node (lf 132507191877809) (lf 6272613637970259607564) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 647185) (lf 1035922481624170540) (lf 7453376415266868084784) (lf 647185)) (node (lf 3288719399) (lf 126450951569436) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473473078771728) (lf 909801899371872264) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203706269886) (lf 828750302298767380) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 3557007381) (lf 136348770959414) (lf 3557007381) (lf 3557007381)) (node (lf 11437512784544503578662) (lf 1026926274868150324) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 7010438362724686807048) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309867) (lf 6272640665065582018582) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 1117009263874179083) (lf 6375858207) (lf 6375858207)) (node (lf 12953460897) (lf 119853881704502) (lf 12953460897) (lf 12953460897)) (node (lf 61029942616103) (lf 8191147077034557440008) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473749) (lf 7453367395972985421850) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000343173) (lf 116557292929035) (lf 882806693175001126) (lf 10000343173)) (node (lf 11879637129) (lf 112155286749212) (lf 11879637129) (lf 11879637129)) (node (lf 981896882577490058) (lf 9371954912317672259668) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13651122103079349665842) (lf 7231889365801174908940) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1433735) (lf 105562444922932) (lf 114361558171728) (lf 1433735)) (node (lf 12819226791) (lf 94565113970732) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 909818392046288934) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 7453232284685629177876) (lf 3383707) (lf 3383707))) (node (node (lf 3691175955) (lf 1116994971498381370) (lf 3691175955) (lf 3691175955)) (node (lf 12819325083) (lf 1080980466318344244) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862875) (lf 7453178234893030866952) (lf 140202833862875) (lf 140202833862875)) (node (lf 3506485) (lf 7453277321781414592534) (lf 3506485) (lf 3506485))) (node (node (lf 6509830173) (lf 1026943869403299936) (lf 6509830173) (lf 6509830173)) (node (lf 15235342531) (lf 1144040757645852726) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 7453376393276635529224) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 7305658338692754096160) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 116557292929052) (lf 8781559997477323096102) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 1035933474257109020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 8855446081551400173658) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147447) (lf 8191264172823892541452) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 131950455947316) (lf 909835983359918150) (lf 5436219409)) (node (lf 12953460911) (lf 9371900847131911159852) (lf 12953460911) (lf 12953460911)) (node (lf 1531287650685304852) (lf 6124949611188743929864) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3293455) (lf 7674728321559367811092) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 1035933476740448320) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211743) (lf 1117018059967332404) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457250336) (lf 6272631650169745866760) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3350935) (lf 7453376400973216923670) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 1035953267949748324) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 9150593969139103825978) (lf 15369543875) (lf 15369543875)) (node (lf 1630361895557480490) (lf 6272559594774731063308) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3228009) (lf 891813892027105312) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 7674593222366639472676) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 1117024658312331376) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 8486511185782886891584) (lf 15503777987) (lf 15503777987)) (node (lf 1080995317645164718) (lf 6051225687487578062860) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000833945388945089052676) (lf 94567060111404) (lf 7453376411968333201450) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 1080983764853276700) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 9150666049822886068324) (lf 14966972619) (lf 14966972619)) (node (lf 69826438225983) (lf 6493947549655459119124) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 119856096297014) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 7113982004) (lf 12550824099) (lf 12550824099)) (node (lf 16644833492) (lf 7305577260705321746440) (lf 16644833492) (lf 16644833492)) (node (lf 3178789) (lf 828750302432985110) (lf 3178789) (lf 3178789))) (node (node (lf 1279038238836817932) (lf 1117004865827602443) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019321196232862) (lf 1116998268757737526) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731139018789) (lf 828755799051681800) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293515) (lf 7453232287984164061210) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 3441021) (lf 7674755351953225105444) (lf 1089541)) (node (lf 10846928735012479320070) (lf 112155286732828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829040083011) (lf 9150593979034708475980) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507124760752) (lf 7305631306099873546252) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 647199) (lf 1116987274648551468) (lf 8781560002974881234992) (lf 647199)) (node (lf 4228243499) (lf 1117024657037197340) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 999876090942701580) (lf 132505178595533) (lf 132505178595533)) (node (lf 3227907) (lf 7453205263087864905748) (lf 3227907) (lf 3227907))) (node (node (lf 5704687637) (lf 864793387331960843) (lf 5704687637) (lf 5704687637)) (node (lf 16711688377) (lf 1144019866924613684) (lf 16711688377) (lf 16711688377)) (node (lf 120410617757850) (lf 7674521149379438624776) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440941) (lf 7453232285785140805654) (lf 3440941) (lf 3440941))) (node (node (lf 14966595743) (lf 1144030862913814612) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 1026943867054456886) (lf 4765294659) (lf 4765294659)) (node (lf 65427854647335) (lf 891813890416492552) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408215) (lf 8191264180520473935898) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221601413) (lf 94560953008139) (lf 999900283486847014) (lf 13221601413)) (node (lf 12416491657) (lf 125351036895260) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 9371972926716181774420) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 7453277316283856453644) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 116557561364532) (lf 130854232637544) (lf 1695919)) (node (lf 35737416622125) (lf 7527136367765052981292) (lf 35737416622125) (lf 35737416622125)) (node (lf 680003) (lf 1071961172771455038) (lf 680003) (lf 680003)) (node (lf 3293449) (lf 7674611227969055965204) (lf 3293449) (lf 3293449))) (node (node (lf 10604437638) (lf 918839886428602432) (lf 10604437638) (lf 10604437638)) (node (lf 105015911276699) (lf 1026940568519524404) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612367) (lf 6051252706886319079432) (lf 140202699612367) (lf 140202699612367)) (node (lf 3424567) (lf 882806692101259286) (lf 3424567) (lf 3424567))) (node (node (lf 6510092321) (lf 1035951066443415563) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 1144050653250650166) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 8781541966586139164680) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440993) (lf 6494019613846566944800) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122437) (lf 119856096296988) (lf 828759099868315690) (lf 1122437)) (node (lf 96218878664867) (lf 1026932871938015260) (lf 96218878664867) (lf 96218878664867)) (node (lf 1695823) (lf 9371972930014716657754) (lf 1695823) (lf 1695823)) (node (lf 974951) (lf 6051207677487115059220) (lf 974951) (lf 974951))) (node (node (lf 14026940557) (lf 136348770959412) (lf 999907975907491910) (lf 14026940557)) (node (lf 11879686289) (lf 1008900881645305900) (lf 11879686289) (lf 11879686289)) (node (lf 14295916693) (lf 7010393326728413020168) (lf 14295916693) (lf 14295916693)) (node (lf 3522841) (lf 7674755343157132083220) (lf 3522841) (lf 3522841))) (node (node (lf 102815008776339) (lf 1080969472745799744) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576148527) (lf 1117019159478976564) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321377) (lf 7305649318299359805448) (lf 15101321377) (lf 15101321377)) (node (lf 3473729) (lf 909809595080851478) (lf 3473729) (lf 3473729))) (node (node (lf 2886000675) (lf 1117018059967332363) (lf 2886000675) (lf 2886000675)) (node (lf 14295867589) (lf 9150666026733141884986) (lf 14295867589) (lf 14295867589)) (node (lf 69826572574827) (lf 7231790286609372577804) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391851) (lf 101165808025632) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 7674611236765148987428) (lf 1335429)) (node (lf 55528894275589) (lf 864785690750451740) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630405) (lf 8486529200181396406336) (lf 1630405) (lf 1630405)) (node (lf 1974385) (lf 7010456379322219577356) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 94567328563244) (lf 8781559999676346351658) (lf 774698310208405636)) (node (lf 95119232770189) (lf 123152416636956) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 9372063008604333998182) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884026638398) (lf 7305604288900155785236) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14161207443) (lf 125351036895243) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703204) (lf 864793387331960884) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558297154224275530) (lf 666607518621007880) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 7453205264187376533526) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 1008922873824018516) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 1008922871206674486) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909316706469) (lf 7674611221371986198536) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 7010555466210603302938) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 828755801064947750) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 125351036878876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 9372062994310682837068) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958547) (lf 720652913172807692) (lf 958547) (lf 958547))) (node (node (lf 1187975) (lf 9060139060) (lf 909834889216999492) (lf 1187975)) (node (lf 7449600047) (lf 1026915279751774252) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 999883787524096026) (lf 14027432081) (lf 14027432081)) (node (lf 3318163) (lf 8781370836397368541204) (lf 3318163) (lf 3318163))) (node (node (lf 14228299922) (lf 1008908580441292858) (lf 14228299922) (lf 14228299922)) (node (lf 34638576050203) (lf 112157300195380) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 5903651732698609958920) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211569) (lf 7010528442413815775254) (lf 3211569) (lf 3211569))) (node (node (lf 12819095703) (lf 1035947767908483083) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1117015860944044086) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 1071957875511640072) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 7453223284083444187168) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 9328558108) (lf 7453367402570055188518) (lf 1105927)) (node (lf 101166211170440) (lf 954865381221548060) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495239061920104460) (lf 9371981933915436531796) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 991349) (lf 936849886958714892) (lf 991349) (lf 991349))) (node (node (lf 2214731789) (lf 123154631229492) (lf 7674755366246876266558) (lf 2214731789)) (node (lf 62126769446929) (lf 8265060173910305767468) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916739) (lf 999913474338046032) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 891813891221798932) (lf 3244301) (lf 3244301))) (node (node (lf 2214764553) (lf 981890280943468608) (lf 2214764553) (lf 2214764553)) (node (lf 1581243) (lf 1144034160575987764) (lf 1581243) (lf 1581243)) (node (lf 1144037465621479582) (lf 828750301493461000) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3440955) (lf 999900282413105174) (lf 3440955) (lf 3440955))) (node (node (lf 123708011454609) (lf 1080987065200279648) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412128261) (lf 9150449853951027707962) (lf 46734412128261) (lf 46734412128261)) (node (lf 1621361844068098150) (lf 8781559980984648679432) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375461) (lf 8781415878990712094752) (lf 3375461) (lf 3375461)))) (node (node (node (lf 221195) (lf 125351036682251) (lf 8191147095726255112234) (lf 221195)) (node (lf 837765199746654346) (lf 1144026463994478620) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449747535) (lf 8486529217773582450784) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 828744804740546580) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 102263641554998) (lf 936859780147445834) (lf 11879587985)) (node (lf 132503030833297) (lf 9150611975841031946284) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376022039) (lf 8190984947447971807240) (lf 6376022039) (lf 6376022039)) (node (lf 3277083) (lf 999880488116797460) (lf 3277083) (lf 3277083))) (node (node (lf 837756402512576650) (lf 1116998270033264704) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 96114251527134608588390430) (lf 1144046255204073524) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859683) (lf 8781388844198808289288) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 6125039693076896153626) (lf 3178821) (lf 3178821))) (node (node (lf 11208532131) (lf 126453166194790) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 8043735284817523802176) (lf 15369543813) (lf 15369543813)) (node (lf 69826438324327) (lf 8191020978444014092300) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539307) (lf 7453367399271520305184) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 8191264183819008819232) (lf 155653)) (node (lf 12013854883) (lf 1144040758250029158) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 9150539929242110165056) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192058031) (lf 6124994649384040972300) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1400971) (lf 7113768971) (lf 101166479114282) (lf 1400971)) (node (lf 26941055131661) (lf 116555346771996) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1117015860944126048) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 7674521155976508391444) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1543675923) (lf 105562444922934) (lf 1071978764487688286) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 102258474139700) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1540295950055653398) (lf 5903624711100845686792) (lf 1540295950055653398) (lf 1540295950055653398)) (node (lf 3440925) (lf 7305604289999667413014) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236565) (lf 1008918476045942860) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866543) (lf 1008908577555300406) (lf 140200551866543) (lf 140200551866543)) (node (lf 6913024067) (lf 7231871349203642138632) (lf 6913024067) (lf 6913024067)) (node (lf 3211591) (lf 7231844337501482516506) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 3506553) (lf 891813892295540772) (lf 1204363)) (node (lf 125905692565667) (lf 1035922479140667420) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712325) (lf 9150666030031676768320) (lf 1712325) (lf 1712325)) (node (lf 1657386792662138960) (lf 8191048000041778364428) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 139275) (lf 1008900883859898412) (lf 1071957878195994672) (lf 139275)) (node (lf 792728653582860428) (lf 125351439925276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395921) (lf 720650715021967368) (lf 53331750395921) (lf 53331750395921)) (node (lf 140204243271902) (lf 6125039689778361270292) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3556941843) (lf 131948911968267) (lf 3556941843) (lf 3556941843)) (node (lf 30239992635415) (lf 918839882200645684) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066955) (lf 6272568599774962565128) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 828752501456273430) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 116555346771979) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 1117009263874179126) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369535652) (lf 7305703361494888349704) (lf 15369535652) (lf 15369535652)) (node (lf 3375445) (lf 101165405372442) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 7453277330577507614758) (lf 4630683653)) (node (lf 12416508069) (lf 139646432870428) (lf 12416508069) (lf 12416508069)) (node (lf 8043708269824413548682) (lf 1008922871877861460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 7453232280287582666764) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 102263909990452) (lf 936859785516154954) (lf 1433739)) (node (lf 11745452199) (lf 954857684640120876) (lf 11745452199) (lf 11745452199)) (node (lf 16174948497) (lf 999887086058979360) (lf 16174948497) (lf 16174948497)) (node (lf 3482023) (lf 7674584206371291693076) (lf 3482023) (lf 3482023))) (node (node (lf 3691241495) (lf 102263910383674) (lf 3691241495) (lf 3691241495)) (node (lf 1414162721943142426) (lf 1026937269984591924) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8523604059) (lf 828747002958528520) (lf 8523604059) (lf 8523604059)) (node (lf 3391797) (lf 7010555464011580047382) (lf 3391797) (lf 3391797))) (node (node (lf 4362346527) (lf 1117012563684425818) (lf 4362346527) (lf 4362346527)) (node (lf 15235326147) (lf 1144039658134208566) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 7305793433487435923464) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539291) (lf 828753601639006240) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122439) (lf 105557411463179) (lf 7674755353052736733222) (lf 1122439)) (node (lf 58827026554915) (lf 981890277923356700) (lf 58827026554915) (lf 58827026554915)) (node (lf 112713566560397) (lf 9372026969911710318676) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 882782499758440460) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957257) (lf 126453166161972) (lf 999906876395864132) (lf 5435957257)) (node (lf 11216124835161333661712) (lf 8486457131592242069548) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1744981) (lf 5682227753418909384712) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 1071957876316946452) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397651) (lf 1026926274868150283) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356244535) (lf 1035953265466703924) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 8191075019440519381000) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244351) (lf 7305793441184017317910) (lf 3244351) (lf 3244351))) (node (node (lf 1008911880453079184) (lf 1144037459715145824) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953940565910645915652) (lf 9371900854828492554298) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1630363545429098570) (lf 5903624713299868942348) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539301) (lf 792721502327144480) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548875) (lf 3359091) (lf 828753601907441700) (lf 548875)) (node (lf 1351717) (lf 136347495776267) (lf 1351717) (lf 1351717)) (node (lf 6912794691) (lf 9150566950839874437184) (lf 6912794691) (lf 6912794691)) (node (lf 140203773452463) (lf 675616916899020812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 42333143932933) (lf 136348770959388) (lf 7305793452179133595690) (lf 42333143932933)) (node (lf 1351106279510458380) (lf 1008926169741606940) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966989007) (lf 9150621013826612281444) (lf 14966989007) (lf 14966989007)) (node (lf 16712122552) (lf 6051225691885624573972) (lf 16712122552) (lf 16712122552))) (node (node (lf 5570256915) (lf 116557561364534) (lf 5570256915) (lf 5570256915)) (node (lf 3557187619) (lf 123151745204276) (lf 3557187619) (lf 3557187619)) (node (lf 16711950549) (lf 828743704423596040) (lf 16711950549) (lf 16711950549)) (node (lf 3178785) (lf 6125039690877872898070) (lf 3178785) (lf 3178785))) (node (node (lf 10477894764999764770828) (lf 1080976070084001868) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1144019871287689374) (lf 1008911876090232886) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15504007363) (lf 8191102041038283653128) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 7453223280784909303834) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 3375485) (lf 7453376408669798318116) (lf 1597587)) (node (lf 1026915284114751620) (lf 3624304668) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114362498449544) (lf 9150539935839179931724) (lf 114362498449544) (lf 114362498449544)) (node (lf 16175186128) (lf 828750301761896460) (lf 16175186128) (lf 16175186128))) (node (node (lf 385035) (lf 94567328989228) (lf 7674755358550294872112) (lf 385035)) (node (lf 4228259887) (lf 1117019159478976540) (lf 4228259887) (lf 4228259887)) (node (lf 12396716473473078755344) (lf 666609718516678668) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3162371) (lf 7010483405318030360596) (lf 3162371) (lf 3162371))) (node (node (lf 5704491029) (lf 139647037456438) (lf 5704491029) (lf 5704491029)) (node (lf 11437512784544503578646) (lf 1035933474257109044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244874) (lf 7231799291609604079624) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326251) (lf 6494001593950499291158) (lf 3326251) (lf 3326251))) (node (node (lf 10805829787) (lf 1117009265149542484) (lf 10805829787) (lf 10805829787)) (node (lf 106115288670369) (lf 1080983764853276726) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 792708308187611144) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 882790196339834906) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 123154362793995) (lf 891813892429758502) (lf 11074084997)) (node (lf 12416508041) (lf 116553870131228) (lf 12416508041) (lf 12416508041)) (node (lf 981897982089117834) (lf 8486529211176512684116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 112159514787892) (lf 1071971072872398928) (lf 1695879)) (node (lf 16040452263) (lf 1116987273641377836) (lf 16040452263) (lf 16040452263)) (node (lf 696403) (lf 855777395541000234) (lf 696403) (lf 696403)) (node (lf 3178761) (lf 8191102047635353419796) (lf 3178761) (lf 3178761))) (node (node (lf 86871553228934) (lf 1144016568389681163) (lf 86871553228934) (lf 86871553228934)) (node (lf 12550824091) (lf 1117009263874179124) (lf 12550824091) (lf 12550824091)) (node (lf 123710025195679) (lf 7674539163777948139528) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522869) (lf 8191147084731138834454) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293661) (lf 1026943867054456843) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 136347495776310) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 7674737322161552801800) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342687) (lf 7453232291282698944544) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122313) (lf 116553869918219) (lf 8191291208715307974694) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 105560230330396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362968260748) (lf 9150593986731289870426) (lf 114362968260748) (lf 114362968260748)) (node (lf 8523800679) (lf 909804097522712588) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 131948911951883) (lf 8781560015069509140550) (lf 9731940489)) (node (lf 16174686383) (lf 8265123224305089069100) (lf 16174686383) (lf 16174686383)) (node (lf 12544308434414017740820) (lf 6272523563778688778248) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326223) (lf 882786897804951572) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 105562176831552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 1144039658134208564) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457250336) (lf 6493992579054663139336) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375425) (lf 891795196571336726) (lf 3375425) (lf 3375425))) (node (node (lf 2885984291) (lf 125353386131556) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 9371954898024021098554) (lf 117111747289283) (lf 117111747289283)) (node (lf 13355938164155175485482) (lf 6493920523659648335884) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3309929) (lf 909828290536620064) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 7010528450110397169700) (lf 1106053)) (node (lf 29140078338053) (lf 1144046256076603504) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503843527) (lf 1008911876761583680) (lf 15503843527) (lf 15503843527)) (node (lf 1144046262788145326) (lf 6125012663782550487052) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 81000834017446539126980612) (lf 94561490010123) (lf 7674755355251759988778) (lf 81000834017446539126980612)) (node (lf 11879686315) (lf 1117012562409111580) (lf 11879686315) (lf 11879686315)) (node (lf 16040714443) (lf 9372063007504822370404) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563640414) (lf 828747003763834900) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161191059) (lf 123154362794038) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 131948911968308) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 7453151213295266594824) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 7010483406417541988374) (lf 3195173) (lf 3195173))) (node (node (lf 1279039888305586188) (lf 1117004867103031372) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 954875276826345526) (lf 1581121) (lf 1581121)) (node (lf 13134604255219359170628) (lf 7010528434717234380808) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3342667) (lf 828755800259641370) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 3473789) (lf 909817291662245924) (lf 872488965)) (node (lf 10847144907794593103878) (lf 116553870114844) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 9150611993433217990732) (lf 58829979623499) (lf 58829979623499)) (node (lf 16174940336) (lf 7453205258689818394636) (lf 16174940336) (lf 16174940336))) (node (node (lf 647215) (lf 1116987273641295883) (lf 891817192172601406) (lf 647215)) (node (lf 7449468971) (lf 1144050653250650140) (lf 7449468971) (lf 7449468971)) (node (lf 16174948559) (lf 720658411603361814) (lf 16174948559) (lf 16174948559)) (node (lf 3252619) (lf 7674566191972782178324) (lf 3252619) (lf 3252619))) (node (node (lf 46732801187861) (lf 864793392365174842) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644571321) (lf 954875276826345524) (lf 16644571321) (lf 16644571321)) (node (lf 999919527894007962) (lf 8191029983444245594120) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457325) (lf 8191102048734865047574) (lf 3457325) (lf 3457325))) (node (node (lf 10671579287) (lf 1008926169741606923) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1035951066443415606) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798918) (lf 909828288926007304) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424599) (lf 909811794104107034) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074183301) (lf 94567328481308) (lf 101166210678822) (lf 11074183301)) (node (lf 12416589961) (lf 7113981980) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 1035944469642133588) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 855785093665898508) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574581133446) (lf 119852807651339) (lf 7453367415764194721854) (lf 7600842271574581133446)) (node (lf 35737416605713) (lf 7822284272944942678060) (lf 35737416605713) (lf 35737416605713)) (node (lf 679955) (lf 999907976779907142) (lf 679955) (lf 679955)) (node (lf 3326217) (lf 765693307493105684) (lf 3326217) (lf 3326217))) (node (node (lf 2214780949) (lf 954868683179196480) (lf 2214780949) (lf 2214780949)) (node (lf 105015911211163) (lf 119853881704500) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612319) (lf 6125039683181291503624) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522871) (lf 891813891356016662) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293649) (lf 1035951068926492768) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530505150531) (lf 7822284280641524072506) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642341) (lf 7674755336560062316552) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490145) (lf 7231889376796291186720) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1187977) (lf 123154362794012) (lf 7010555475006696325162) (lf 1187977)) (node (lf 102816082649251) (lf 1035940071326973980) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 9371981937213971415130) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 6124994653782087483412) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 139647037456436) (lf 8781650087062056714310) (lf 10805715081)) (node (lf 16174686381) (lf 9150593961442522431532) (lf 16174686381) (lf 16174686381)) (node (lf 14295802005) (lf 7305541231908302716936) (lf 14295802005) (lf 14295802005)) (node (lf 3162395) (lf 8191264177221939052564) (lf 3162395) (lf 3162395))) (node (node (lf 120407194820755) (lf 1116998268757737479) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705591) (lf 136347495776308) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025113761) (lf 7453223270889304653832) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506497) (lf 8781559988681230073878) (lf 3506497) (lf 3506497))) (node (node (lf 3422871587) (lf 1117018061242564708) (lf 3422871587) (lf 3422871587)) (node (lf 15369609413) (lf 9372062984415078187066) (lf 15369609413) (lf 15369609413)) (node (lf 69826572574823) (lf 7305577262904345001996) (lf 69826572574823) (lf 69826572574823)) (node (lf 3441003) (lf 7231979448788838760480) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 828759099465662500) (lf 1597573)) (node (lf 10773132750418740527108) (lf 918828887084204060) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13356277897) (lf 1026926275271098432) (lf 13356277897) (lf 13356277897)) (node (lf 62129856913489) (lf 7231817308207136849932) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918813498284261508) (lf 837764098019508268) (lf 855785096081817648) (lf 918813498284261508)) (node (lf 11879686309) (lf 1080987063388209180) (lf 11879686309) (lf 11879686309)) (node (lf 1712209) (lf 1117024657037197418) (lf 1712209) (lf 1712209)) (node (lf 14093884494345342271550) (lf 7453178241490100633620) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12013756563) (lf 125353654517814) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703188) (lf 954865381221548084) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1558297154224275482) (lf 5682272789415183171592) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 7674566193072293806102) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 1026937269984591883) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 1026937269984591926) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369781444) (lf 8191120055436793167880) (lf 15369781444) (lf 15369781444)) (node (lf 3211601) (lf 7453277323980437848090) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 7453250308979743342630) (lf 1409392645)) (node (lf 15503515811) (lf 126450682724380) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385788735498) (lf 8412697198885266473044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958515) (lf 7010501415318493364236) (lf 958515) (lf 958515))) (node (node (lf 1302673) (lf 3624304651) (lf 909835988728627270) (lf 1302673)) (node (lf 11879702699) (lf 94565113954348) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353741) (lf 792721503199559712) (lf 132506252353741) (lf 132506252353741)) (node (lf 3326211) (lf 6272631656766815633428) (lf 3326211) (lf 3326211))) (node (node (lf 116558232961156) (lf 1026922976333217803) (lf 116558232961156) (lf 116558232961156)) (node (lf 32439015923739) (lf 1117004865827602484) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523620447) (lf 6051225685288554807304) (lf 8523620447) (lf 8523620447)) (node (lf 3244337) (lf 7231889371298733047830) (lf 3244337) (lf 3244337))) (node (node (lf 14966579351) (lf 1035947770391609434) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 1144037459110920246) (lf 6644359235) (lf 6644359235)) (node (lf 135805726941383) (lf 7305766411889671651336) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391835) (lf 7674584212968361459744) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 3624108043) (lf 8191237165519779430438) (lf 73735)) (node (lf 101166882275464) (lf 981886979388424220) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495237412451287052) (lf 1080980466318524500) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958565) (lf 101164465848332) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 125353386082356) (lf 8191264200311683235902) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 9150503889449974857772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 1071971068376105040) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 909828289731313684) (lf 3260685) (lf 3260685))) (node (node (lf 153933775552532) (lf 981890277923356683) (lf 153933775552532) (lf 153933775552532)) (node (lf 1532077) (lf 1026943867054456884) (lf 1532077) (lf 1532077)) (node (lf 9371954918371161129118) (lf 7010483398720960593928) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473723) (lf 101165136936982) (lf 3473723) (lf 3473723))) (node (node (lf 105563922088080) (lf 1117015860944044039) (lf 105563922088080) (lf 105563922088080)) (node (lf 55530505150469) (lf 9371810782835944980538) (lf 55530505150469) (lf 55530505150469)) (node (lf 1621361844068098148) (lf 936823496263729160) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391845) (lf 7010555469509138186272) (lf 3391845) (lf 3391845)))) (node (node (node (lf 352267) (lf 125353654517788) (lf 855785095679164458) (lf 352267)) (node (lf 837764100167843978) (lf 981901273039798300) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 1026943867457142880) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 7010438369321756573716) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071633) (lf 102258474139659) (lf 8781587038866296668234) (lf 14027071633)) (node (lf 12953460881) (lf 1116987273641803820) (lf 12953460881) (lf 12953460881)) (node (lf 5570617367) (lf 630578721601978376) (lf 5570617367) (lf 5570617367)) (node (lf 3293467) (lf 1071938082557460500) (lf 3293467) (lf 3293467))) (node (node (lf 981871590588432522) (lf 1144019867529101376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96114251522628260181950494) (lf 1144050653250650164) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 6272640657369000624136) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 6272613645666841002010) (lf 3195205) (lf 3195205))) (node (node (lf 11476967587) (lf 1080990361923141643) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 8265096213702441074752) (lf 125908377247941) (lf 125908377247941)) (node (lf 110621361578709332567834670) (lf 666609717644263436) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3162479) (lf 7674728328156437577760) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 909815092638990368) (lf 286725)) (node (lf 15235080355) (lf 1144040757645852683) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 9371900858127027437632) (lf 1630279) (lf 1630279)) (node (lf 140203907735759) (lf 6493929530858903093260) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1663115) (lf 9329000476) (lf 7305766430581369323562) (lf 1663115)) (node (lf 24741897609229) (lf 1080980466318344220) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1144037459111002208) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161204) (lf 8191029990041315360788) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812111379) (lf 112159514787894) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 105557411676212) (lf 1466419) (lf 1466419)) (node (lf 1540295949250248726) (lf 6124985639985762959368) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 3473693) (lf 7453178242589612261398) (lf 3473693) (lf 3473693))) (node (node (lf 18143888236557) (lf 1026932874555457612) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866527) (lf 1116994970222805046) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504023779) (lf 7305658325498614562824) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 7305631313796454940698) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 3539321) (lf 909828290805055524) (lf 1335435)) (node (lf 11611185285) (lf 94565113888796) (lf 11611185285) (lf 11611185285)) (node (lf 14027366537) (lf 9372062987713613070400) (lf 14027366537) (lf 14027366537)) (node (lf 1657386792662138928) (lf 6051252709085342334988) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 253969) (lf 1026915282369413164) (lf 7453340386469849055280) (lf 253969)) (node (lf 1433647) (lf 1117018059967332380) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 747672312786239496) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140204243271870) (lf 6272613642368306118676) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5704425491) (lf 131950724382774) (lf 5704425491) (lf 5704425491)) (node (lf 34638307581975) (lf 954868679756480564) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 6493929528659879837704) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 7453223278585886048278) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 116557561544788) (lf 4228112407) (lf 4228112407)) (node (lf 12953526449) (lf 1144030862041055286) (lf 12953526449) (lf 12953526449)) (node (lf 1892455) (lf 7453277314084833198088) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 7453340374375221149722) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 8191147093527231856678) (lf 4630814725)) (node (lf 11208532105) (lf 102258474139676) (lf 11208532105) (lf 11208532105)) (node (lf 927853687049044106) (lf 8855446078252865290324) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 828755799320117260) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 105562176487476) (lf 999910180299456586) (lf 1695883)) (node (lf 12819226795) (lf 981879282806997036) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 909817292534661156) (lf 132506252353681) (lf 132506252353681)) (node (lf 3514795) (lf 738671709728833556) (lf 3514795) (lf 3514795))) (node (node (lf 253975) (lf 1080966172666970123) (lf 253975) (lf 253975)) (node (lf 12819325107) (lf 1035944469373550644) (lf 12819325107) (lf 12819325107)) (node (lf 105785658228184424664121374) (lf 7010456377123196321800) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424565) (lf 7231916392896497319958) (lf 3424565) (lf 3424565))) (node (node (lf 6509830175) (lf 1144034161180262490) (lf 6509830175) (lf 6509830175)) (node (lf 13624729795) (lf 126450951569462) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 7453367386077380771848) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162463) (lf 7010510433512864399392) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1237127) (lf 105562444922908) (lf 8191264187117543702566) (lf 1237127)) (node (lf 58827831894059) (lf 1008911876090232860) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 9372062998708729348180) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147495) (lf 8191246158425383026700) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 9060565044) (lf 7674755370644922777670) (lf 3288604689)) (node (lf 11879702701) (lf 954857686116761644) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 5903588682303826657288) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244303) (lf 7453340371076686266388) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 1035933476472012864) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 125351439925300) (lf 35738356244527) (lf 35738356244527)) (node (lf 193520556818512) (lf 720650714149552136) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277119) (lf 7453367393773962166294) (lf 3277119) (lf 3277119))) (node (node (lf 123158188531856) (lf 1144037459110920203) (lf 123158188531856) (lf 123158188531856)) (node (lf 11953940565911115702276) (lf 8855419042361449857082) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1630363545429098538) (lf 6051198665889813790732) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457383) (lf 855785095008075808) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 7305658340891777351716) (lf 286739)) (node (lf 29140078338083) (lf 136348770959466) (lf 29140078338083) (lf 29140078338083)) (node (lf 6912860231) (lf 9371927879724791709760) (lf 6912860231) (lf 6912860231)) (node (lf 1144046262788341966) (lf 8781325796003048243212) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 42334217805837) (lf 139646432673803) (lf 7453367404769078444074) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 1026940568519524380) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040730831) (lf 1117018059967381604) (lf 16040730831) (lf 16040730831)) (node (lf 3113076) (lf 6125012668180596998164) (lf 3113076) (lf 3113076))) (node (node (lf 10134659219) (lf 119855827861558) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 125351036895284) (lf 3557187603) (lf 3557187603)) (node (lf 2040021) (lf 7010429355525432049672) (lf 2040021) (lf 2040021)) (node (lf 3277089) (lf 6272613643467817746454) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305635348) (lf 1117004865827602439) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9371810785588751483038) (lf 1026926274868150326) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1035953273856082082) (lf 8781397851398063046664) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244363) (lf 6494001596149522546714) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597603) (lf 3391869) (lf 7674737337554715590692) (lf 1597603)) (node (lf 1368103) (lf 102258474123292) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9371900864724097204300) (lf 1663051) (lf 1663051)) (node (lf 16175186096) (lf 7010483400919983849484) (lf 16175186096) (lf 16175186096))) (node (node (lf 385031) (lf 1080958477897957420) (lf 8191264192615101841456) (lf 385031)) (node (lf 7449485359) (lf 136347495776284) (lf 7449485359) (lf 7449485359)) (node (lf 14027448525) (lf 720652914045222924) (lf 14027448525) (lf 14027448525)) (node (lf 3187075) (lf 7231844334202947633172) (lf 3187075) (lf 3187075))) (node (node (lf 3556941829) (lf 139646432886795) (lf 3556941829) (lf 3556941829)) (node (lf 11437512780695877238806) (lf 105560230330420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244826) (lf 7305586267904576503816) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375405) (lf 828753600967917590) (lf 3375405) (lf 3375405))) (node (node (lf 10805829783) (lf 1144030862645379156) (lf 10805829783) (lf 10805829783)) (node (lf 869299194036617376) (lf 1117012562409111606) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 56631493189671) (lf 8781442887394336833544) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539285) (lf 7453376403172240179226) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000375941) (lf 126452897726475) (lf 909828290939273254) (lf 10000375941)) (node (lf 12416589989) (lf 119852807667740) (lf 12416589989) (lf 12416589989)) (node (lf 1679437) (lf 1026937270387376212) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 8191120057635816423436) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 116557292929076) (lf 122058139566174) (lf 1433759)) (node (lf 16040583343) (lf 7527109346167288709164) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 855780694075883568) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 6494019607249497178132) (lf 3211529) (lf 3211529))) (node (node (lf 86871553228934) (lf 1144016569262653498) (lf 86871553228934) (lf 86871553228934)) (node (lf 12550758555) (lf 1144030862041055284) (lf 12550758555) (lf 12550758555)) (node (lf 140202833862863) (lf 8191047997842755108872) (lf 140202833862863) (lf 140202833862863)) (node (lf 3359031) (lf 792716004769005590) (lf 3359031) (lf 3359031))) (node (node (lf 4362346513) (lf 1026943869671735392) (lf 4362346513) (lf 4362346513)) (node (lf 15235375299) (lf 1117024657037197366) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243941) (lf 8191246156226359771144) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375457) (lf 7674593220167616217120) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1140924421) (lf 116557561364508) (lf 999890383721447462) (lf 1140924421)) (node (lf 90068884532267570048622602) (lf 1116998268757737500) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713499443340) (lf 8486529214475047567450) (lf 112713499443340) (lf 112713499443340)) (node (lf 1040503) (lf 5682272796012252938260) (lf 1040503) (lf 1040503))) (node (node (lf 10805715085) (lf 136348502523956) (lf 8191291226307494019142) (lf 10805715085)) (node (lf 132504104607919) (lf 981879283881033772) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531287650685190164) (lf 6493884492663606050824) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3408153) (lf 7453376399873705295892) (lf 3408153) (lf 3408153))) (node (node (lf 85232590957989897477251082) (lf 105560230330379) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956079) (lf 126450951569460) (lf 69823350956079) (lf 69823350956079)) (node (lf 193520556703776) (lf 828752500516749320) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408193) (lf 7674755344256643710998) (lf 3408193) (lf 3408193))) (node (node (lf 3422855203) (lf 125353654567012) (lf 3422855203) (lf 3422855203)) (node (lf 125907840311491) (lf 9150611983537613340730) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 828743704692031500) (lf 1957999) (lf 1957999)) (node (lf 3342697) (lf 936849888300892192) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 7305676355290286866468) (lf 1138821)) (node (lf 55528894341157) (lf 1144050654123114616) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 9150593972437638709312) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9372026984762097385646) (lf 6272586616372495335436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 81000834017453136398098442) (lf 94567328546860) (lf 8191264189316566958122) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 1026943867054456860) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1117019159479009382) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563640382) (lf 7010456383720266088468) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403111059) (lf 123151745204235) (lf 10403111059) (lf 10403111059)) (node (lf 102266595197074) (lf 136347495350324) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232909840411) (lf 7674512142180183867400) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 7231844335302459260950) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 981901273039798283) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 1117004865827602486) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604255219359170596) (lf 7305676339897124077576) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3457357) (lf 7010528444612839030810) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 936838889426518052) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 119852807651356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979639883) (lf 1117004865827848268) (lf 58829979639883) (lf 58829979639883)) (node (lf 974965) (lf 7674566187574735667212) (lf 974965) (lf 974965))) (node (node (lf 81605370723245044590002182) (lf 1116987274916986924) (lf 909831590682116158) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 918828887084269612) (lf 4228243495) (lf 4228243495)) (node (lf 15101206733) (lf 909809595953266710) (lf 15101206733) (lf 15101206733)) (node (lf 3260675) (lf 8191075026037589147668) (lf 3260675) (lf 3260675))) (node (node (lf 10000416900) (lf 954865384912748602) (lf 10000416900) (lf 10000416900)) (node (lf 1531963) (lf 1026932871938015284) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 675614717875765256) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 6494019608349008805910) (lf 3522861) (lf 3522861))) (node (node (lf 12819095707) (lf 1008926172627337306) (lf 12819095707) (lf 12819095707)) (node (lf 5570601027) (lf 123152416636982) (lf 5570601027) (lf 5570601027)) (node (lf 131407143526599) (lf 936849886690279432) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490135) (lf 6125057710773940551712) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221666949) (lf 9060122652) (lf 1071957877524906022) (lf 13221666949)) (node (lf 101166882275492) (lf 131948911968284) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388872717) (lf 8855473099850629562452) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 891813890684928012) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 119856096297012) (lf 7453376422963449479230) (lf 1187857)) (node (lf 62126769446957) (lf 9150449846254446313516) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107586627) (lf 999910175803162698) (lf 6107586627) (lf 6107586627)) (node (lf 3178765) (lf 828759098391920660) (lf 3178765) (lf 3178765))) (node (node (lf 1543675913) (lf 954868679756480523) (lf 1543675913) (lf 1543675913)) (node (lf 102816351084699) (lf 1080983764853276724) (lf 102816351084699) (lf 102816351084699)) (node (lf 1144037465621479630) (lf 6272613635771236352008) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3359035) (lf 909828289865531414) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919820304) (lf 123154362876000) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042021443) (lf 8043645209526441345082) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282196226605860044900) (lf 8191264170624869285896) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3514795) (lf 7305676353091263610912) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 123151744991243) (lf 7305703380186586021930) (lf 1138699)) (node (lf 6862972516324592599178) (lf 112157300195356) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 1117012562409242714) (lf 5436465223) (lf 5436465223)) (node (lf 974903) (lf 6272568606372032331796) (lf 974903) (lf 974903))) (node (node (lf 11879456905) (lf 139646432870411) (lf 1071965570348154950) (lf 11879456905)) (node (lf 106114751766673) (lf 9371954890327439704108) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112082825364) (lf 7453115184498247565320) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195163) (lf 909808495569223700) (lf 3195163) (lf 3195163))) (node (node (lf 120409073901723) (lf 1116998269764829248) (lf 120409073901723) (lf 120409073901723)) (node (lf 96111964126363120197550110) (lf 139646433312820) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101206689) (lf 7674584199774221926408) (lf 15101206689) (lf 15101206689)) (node (lf 3522881) (lf 1071939182069088278) (lf 3522881) (lf 3522881))) (node (node (lf 6644097059) (lf 1144039659006836836) (lf 6644097059) (lf 6644097059)) (node (lf 13758931077) (lf 7822338327135587500096) (lf 13758931077) (lf 13758931077)) (node (lf 62129856897103) (lf 7453151215494289850380) (lf 62129856897103) (lf 62129856897103)) (node (lf 3457387) (lf 7305766425083811184672) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 7010555471708161441828) (lf 1204359)) (node (lf 10773348923200854310916) (lf 954857684640038940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1712327) (lf 9150611986836148224064) (lf 1712327) (lf 1712327)) (node (lf 62129856913457) (lf 7305604284502109274124) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7527046280383705464964) (lf 864785695783780396) (lf 891813893100847152) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 1117015860944044060) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 1144050653250650218) (lf 53331750412365) (lf 53331750412365)) (node (lf 140204310388959) (lf 7674539170375017906196) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161240211) (lf 126452897726518) (lf 14161240211) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 981886979388424244) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558297154224209946) (lf 5903633718300100444168) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 8191075027137100775446) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 1035944471588290644) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 1035944469373550646) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369781412) (lf 8781415865796572561416) (lf 15369781412) (lf 15369781412)) (node (lf 3244369) (lf 8191147086930162090010) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 8191120071929467584550) (lf 2483134469)) (node (lf 15503581351) (lf 7113965596) (lf 15503581351) (lf 15503581351)) (node (lf 113813212455107) (lf 9150566961834990714964) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 7305649320498383061004) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 9328574516) (lf 999907981276201030) (lf 1433745)) (node (lf 11879702695) (lf 1116987273641361452) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 101165808132128) (lf 123709085556881) (lf 123709085556881)) (node (lf 3350935) (lf 6493992585651732906004) (lf 3350935) (lf 3350935))) (node (node (lf 116558232961156) (lf 1035930175722176523) (lf 116558232961156) (lf 116558232961156)) (node (lf 1414164371814629418) (lf 1144026463994478644) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338079) (lf 6125012661583527231496) (lf 6510338079) (lf 6510338079)) (node (lf 3309873) (lf 7453250300183650320406) (lf 3309873) (lf 3309873))) (node (node (lf 14966841503) (lf 119856096428122) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 1035953265466703926) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 7453340364479616499720) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 8191093047033168429088) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 9328574492) (lf 7453376409769309945894) (lf 188423)) (node (lf 101166882259080) (lf 1008908577555300380) (lf 101166882259080) (lf 101166882259080)) (node (lf 1495239061920055308) (lf 1117009263874359380) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 958549) (lf 7453340366678639755276) (lf 958549) (lf 958549))) (node (node (lf 5435957261) (lf 125351036878859) (lf 909831585313407038) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 9371864818334892130348) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 1071978764957499486) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 936849887495585812) (lf 3293453) (lf 3293453))) (node (node (lf 153933775536136) (lf 1008911878707740736) (lf 153933775536136) (lf 153933775536136)) (node (lf 1581229) (lf 123152416636980) (lf 1581229) (lf 1581229)) (node (lf 1144037465621381278) (lf 7305631303900850290696) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3506491) (lf 1071957876451164182) (lf 3506491) (lf 3506491))) (node (node (lf 123156108132496) (lf 1117015861950873696) (lf 123156108132496) (lf 123156108132496)) (node (lf 11953940565911115702338) (lf 9150503897146556252218) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 61030076801099) (lf 999873891047030792) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424613) (lf 7305703374689027883040) (lf 3424613) (lf 3424613)))) (node (node (node (lf 614411) (lf 126450682527755) (lf 891813892698193962) (lf 614411)) (node (lf 837765199679471754) (lf 1008922871206674460) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 9150612004428334268512) (lf 6375989323) (lf 6375989323)) (node (lf 139654621749478) (lf 7231799298206673846292) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 14027202705) (lf 102263909990454) (lf 8781650089261079969866) (lf 14027202705)) (node (lf 16174817457) (lf 1144008871808679980) (lf 16174817457) (lf 16174817457)) (node (lf 7986733127) (lf 8781280757807751200776) (lf 7986733127) (lf 7986733127)) (node (lf 3326235) (lf 5903651740395191353366) (lf 3326235) (lf 3326235))) (node (node (lf 981886983952621706) (lf 1144019866924613643) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 140200686117051) (lf 864793387331960886) (lf 140200686117051) (lf 140200686117051)) (node (lf 7181475939) (lf 6494001586253917896712) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 6493974574551758274586) (lf 3227973) (lf 3227973))) (node (node (lf 12013838499) (lf 1080990363735162982) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 8412670166292385923136) (lf 117111747289221) (lf 117111747289221)) (node (lf 110620845065368920025317422) (lf 8781316788803793485836) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3244399) (lf 882793494874718240) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p34914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbb406a52af8c4212a2956c32723914aae3c186cca5531de43bb839ea54f0a0416e527b877649ea8f4d1e9016d4a9615891c8a54703fc94f52a18f0a1e36415878ca53f021415e80d48893021c224529d81e20352371c05d016e1b8c41486cd00e2001c8e5529b85f6035294cc0fb03bd4a5e1d681dc889b021c226529580d20afc06a5293891a1582948c0f108e14a3e01a8094a51b485c393528b81c611f435a528988ea01741dd8410a50f0174208528581c6120c2d686b4a5071e6c254528189820352376c6ed016d49fe05b927d8dc620a43668070a4f7178421e52798aca44da93bd2170f3d1ad602e86b4a4eb0a0c16e52738dc602da8e5d1cb0469499693280b6901f20c4407864aa4e314e45de526f80aa04da936c33b06ed49ae90b873ca4d30e5c17152678aca12aa8f4d1e904714996374876790021d9a8edc013016e476c35852638f961caa930c10f24b9497e1618618a4bb019c0de814e8eff20643bf525b821e489a92cc76924af1f2c37e52558dca02da8eec33b016e47740b55137816e12ac89b86e2a4a70b0c3165251a42e1b6a135c33b04d5493e26885390a39493603e826aa473196c91c524b907e1d664188758a493200439452478f461dac37052458122490e39587cb0dbd490604080f1053e481291fc81f0ee148f691d8b49025a28fa91dc12b02662a12342c685105f1a3c40e8831105d48e633286848f7b20c43de481f9042207a91bc6eb016d48d63db87d710891e9e41887a6a4670c2c18e514d81e618d2391c723229a0b72900c1f3234b48048e44757873246943ab523186160c6e330831a8d3319bc29e8698a45f0c441ba8340a45b03bc8f2522b891e0352914c0ed0f0d470e05e80c32385489e03381bb029948961d180f503b9488e05b91db0e4948864148722a43f0e54171521d83e616c411d521b816e47a48e4521990321c7290bc8190da1485639c82e2a42720f43ab521181fa483e2bb81e4a41b1c948f682de8db320ac36c51c5a38a0b7a894c64b0d1e44a4406520b90761a62904c65b236147562cb864b23aa1f6a903d1450b2d4816028809aa40701f403081f323ea480613691ff8e3647f64158724a3d347a438e51e780c247d2512c199030e1e2e05b80930dc620a436b47878102012404d46bf944a28f410b8aa28d771e2c05b86bf0dd91abe38c871f0d5e1aec366878923cd1b9e37380b68d6b02dc37186e70d5e1ad4366878723cf479c03851fb816e104437391f990321e1a8fbc71f0f961e228fac1f3046947ce0dd91f180ce054a8f7c09105ba1b648f6c82b0e7547ae043848901a947a640c86e68e7f1aec39f51e7801210428f2c0812385478e40086faa29f453c16e51e185960e4a8ebd1d70e31477e41487188def20ac37b478390521e0a8eec6f723b720ac372417f810605fa8ecc10f0299475e41486cca3ab20f4406427b810a09ea8a1c0872285474e35d871ea3a315fc8e7c5e50d971b2c3f851cd907e1fce41887f2a3971c7c05b86bb0dd509ee163827a8307020c0c151c983e608ca0c1c1170305471e16e91c5816e1ce441486e2a387013c04d51c189ea04f2404c6270d8b1b1440451bf8cda46f641d8696871b1274234438b871a033c1c547558c061a9a364c6c90ea946468c88756a37708141038658a37346a42b351b78cf246d6199868ca367072c2b451b1907646be3328698a2632074360c6c1105e44c23a2c8310e8946b607e81e2a357197c26684eaa3331a3c2b59199105d20ee41d86cb8d9620b6416868ea353461c3e8519ba33615a28d3c1ff00614696365876ca34715a432f84cd0fa645fc27546c78faa1b1c3ba839aa34319c434c519f83a60e6a8cec32d0f531db43a7c83d0e9d1b0e3d486c3106720cc347519b8f4e466641887d0a32f07341cd519589a214723a3c74707361b0c3b851939076464641e8742a31f0c74100c68f04021d1a8c6c1cd23170e6c8c4c76f230f1b04417868ea30b127431646878cb61a1a8c1c14906592046408864aa3031c148bfc8210f511eee3dd883d0e0145f633c86a6a2f73f1c7bd833b1f8145e63d29177907a1eea8bac6c30ea60cb28b9c7a50f6320f43d851718e0a45be410874685df0c0c17780d4a2db00ac016858ea2d7082c1648278a2d319dc0a48504a2cf0b1c13b5165858a09e28b1c3fd08d14586341915f8ace207c41087d2a2bb19c41b6832aa2b7197c26684e8853307f414c8276a2b3044c09b5157810e12441e3844ca2ab043c09b5153800e0004155823522a30b7c8a7c719229b20a439c514b817a03042ac5149818203440ef5147818e033401851458d1e1f7c100c821106507fe0ff82010cb1450e249844ca28319e42ab513f81ea06bc0ee513d8c5a18d4161913b8936035289cc1b30ab11f1e29d856a83cf20a43e341e183ce02f40f0513790521e6a2adc2c30c2d155e2ad80d10aad44d60d98575091a1572899c68f073220bc418876ea263196c347512f886a44b628d912b8d1e1eec894c83d1059449e164827aa24b10d42f451238cb61a142cb881d0fbb20c43ee51218516447e3478735101620d288ec4350a41446e2e0910aa233206c88bc83d1075445632d86690d0d444e08f817ca223196c3358686a21f196c3438643063544361888365067d442e10182c50481442629c910789a2146a341c65b0d05) (ReplayFast.packedGroup 6 0x6cc0ee4409855a1bec8ff91a51f323cfc726807b0346042419384092032094c840440981ba01840f58289007e08cc38f87190f9620a437586b90dbe1ce405b8013012a0b7c20484a124e3424c2109094a34b0ab403e81f3234a3c1c705833b04e21c9c392881910561c5c38e873b1eae0a1406e81f300c2094c793803f23ea0b7c10f85cf1ee5469619381f300fa018415692711c420a148d25271864e07cc03e8061055a0cec93851ff855a40f47c98f331c8a01f40d1833b00be042406e828504de1c94395882b0f961b9439d86fd016e05ac0c38fcd01ea0b741ca81dd0366419c95e848323934194210905e8df70ab437d806123923e6479f807b03460c9c8ff8fd901ce4204129842b0846426480c9095212607ac23b92c8a3ff42048ff80eb085642528ffd1ff21321c644148739009203b40408787013a0a0416e82df072a188c0f084b7212947fe0308253256a40628e4c2ad23fe3c1c19381f300fa01848e4871d10321c9c13682831f1a094c7d051ff83e601f403082ad067609c43938725103220ac38e873b23fe03ac95681f300c20ab47b78f73084208d493ac5ad1ed547fe03082ad23924b4419391ff04a63c6c793839724e947fe07687870092020404e82811ee60d7c16f81e10c4612dc7b746fb9f261bec075842b20c91bee81e833b0df544d68088253209d1bee02480ed01020ab43c3809d226a0a04392882b0e760b7416f8395072e3f340f09069096e188c83242e185c21bec82c90a71f4e42246df8f6100c20aac03d81f301c606840ac81571ff23b9c07791fea4cb0d7c0ee5201a25644228ffd1e515820a0486e826d0e4a20ac372873b257a0b7486d8395175715dc0f0476980f647fa37dc2e10ed2411481e8d891f263ccc03e833b0346042437d817124022eaa902c6910aad480603e82ad01de44d49008ac120cd4806392882b0dca4b6a89ac07d010209c413781ed0502481480846fb867601f415686fa975705647e645438a8a150c932837c8df71bec400872904de05640ab82811f9a48b4765476985c2020403082b70ed20c9c7838f4b1a623cfc03d81a301c60cec0f982710e4e1c94395881910561f2c368871d0dca1cec3b186fd046a02dc2d384731756145489a8f7124023c6c1cb926906f20b7430d85f90d220a041418f751e4e185c02880bf013548060d180ef0366480492cc39503b948060d982b706f21a442b9855ca26b038c05b92bd09063dbc7b584191ece00ec0384bab80f605c408181071d06013c09b4769856e01843b48d4b1f323c1c03e81f302b247247c4871d02ae206474e8727245a0a041364769856e018403d927d010241e479f8d9902b2038c7ec80ef02ae3b44027809d15822eac3b481e10aee11a427a8140958306cc2b981de85c34b5c560851524024964822903d1b123e4c72282ad00fa0cec02e80e3034600d4142826f0e4a1cac41587cb0dca1cec3b186df016e4a3c04881871f9a4b6c83382e1072a4b8a170c2ad06f20b8434884a1226a419296dc0e300ba0ab496d5259864e4b747835201a5ae480496b8ac100f6068c92c9045207a36247998e45055a0cec142826f0e4a20ac3b1926d06fa05642a283951f9a4b8c8335259834601ec03082b724b2369c83c8f4b1ca60cec0f9810901b200d413887270e4a206441586b30e3a1b94009823b016e0ec420585a708e642ac20bc06b082d496615b806100f6496493ec33b03e649c6138872710321c748e45259856e068c03d85151e7e3664726815901c63f643b49259210200d484b92710d5219e419a527181c6068c15b81591fb2018403d92710aee425493e92bc8ed30adc0d1807b0a2a0e543b4909724b306cc2b992590ab11da615b8061034601ec2a2837b0ed21f2c37592db8a8602da938c54524e14b5e82c90a71f4e42246df8e5f00c20aac03d81f301c600d414292db04d92b069708ac124033e4c7ce8e211f32018415b8079050a4802560d2e125ae01ec0d192df034601ec15b8ac120f23d2c19d81f3021247fe0b88b7fa49209c2560c2b715820e545bf92d323fe05641d48fd8a5cf15cc972c1b30abd49660308473092e126c8f490930b62426a92bd1490abd2dfe0d1807b1b3234c419d926d021249640b84ac19756495c56092d323fe05649724ac19b3233dc19d828516fe0d745605257872e47fc084925725cb3f64971c57303c1495e15b8061034601ec19d9256a3ff0adc030807b1e7e382c19d91c9050a47fc13752e1a5c23e4c1938f06a5c301ec0d192dd25bf411481e8f331c8a0ab419d8109050a05c41379249a4921bea96ec07b00c20adc1938f4b1a623cfc70580e3067607cc01a827125b71c9c40c86d100e14b5e7d090b725a24b5c82752d98f961da2969c2b700c2068c93692d323914b5e15b8061034601ec8408f570676042492bd1c902e2495c38f52d5856e068c19d91c906fa4b4e38e88190ec94b46968904e975714c45d552d1864e3d5a3cac76b0f291bd641486f4a29f4724131914ea59f206441587170e3a1cec10f8235259b173c16f52cb805a1012964c5ad23954b1e0d7814ca58b06bc06a5223a44609c2893c085224d4b0e33891288a33146489452c1851203748e352bf80c208d295ec0eb08f202da374c6e9016d4aee07f848b01a94ae607f92b7891a035295ac1eb04654ace17580d4a563)) (q (ReplayFast.packedGroup 6 0xc76330831c8643198419044ef8cbe13ba276c65f09d913ae32f84ea84e301f4138443d80fe10f2344c65b0d1113a632f84e884df01f413745958cba16522cbc65d0b2d1ff641088108f6b20843da475390421d4a378c8210de11f7e41087de8e6320c4398470390621c0a359c8190d651fae40c87ea8e2f206438b47d7905249ca356c8290d591de641487fc8eef1de43bb47618ef21d823a6c7790e991cde3bc87368e171de438546f38ef21bca3eac7d70fa91f0e3eb87c28f6f1f5c3db47ad8fae1eb23ccc7d70f311c263eb87088fef202c3fb47e790161f9a3cbc80b0f2d1f8640587e08d7b20f435e47f1907a1fc23b5c76b10091fbe3b587ee8f9b1dac3e647a38ed61e8a3c0c76b0f011f2e3e588028fdb1f2c3f647c990021f22387c8010e1d1ac641586b08efb20ac3be471590561c52347c8390d1d205e41b868e902b20d4347464b902e192a409c8150c952036409864a8d7b203432540138d7a004a35bc6b700251ace35980128d631ac400946ad8d5a004a8aac33b03460acc1bb511b80c24a92889c19922a9442e33092328e6b06c4912472b810a45aa392c08522c91c8e04291668df701548ac4299810a0a62222c0870889028e04080a2813f020404f46eb80d2446a223c087088d112e043844a848301a4120427f810a09fa13bc08504ed09e6042827884fb021413e409d8102027204dc0810135028604080a0829f019c0a746e58106444a0bec08302f905ee041817a8303020c0c0440980d2442a170c0490f0d0546032847301aa0b3c835847b090a472205bc2e102a241648d28ff9016e36fc0ad810f1dcd08d6391826c816f429c8d28ff901ce3e9c0cc908903e601ec155806123e206f486e80b70dca20ac392826d0df642da05bc0b7257a120c86d842121ad054e33a912882a30b840a9823502a23e7482290791ca601ec0d182b7067607cc138872b0f961bf4204840b23dd054615691a502a23e4c7108f991f1201e414281f325b9054637581510e6a36620a8c2ad00ce07cc96b81508dd701ec156903d1b123f34722833b01c6061c01a82850dd549c668a818919ed47d60d791d980ce476211ac2e1046a3e74822907900f6068c19d82b703e609c439587cb0dfa05348f7cfe122aa043c76c515580f6041c0c2816a829b019c0d7814d00321e1a11ac15305c208d46cc91a50e6b3f640ad8ed1021f043c38ec06702a11c6614787490da3202c39a423582a60b8438c806723de08d46a58f8902b6455474e423580ce1b448aa82348da30ab403e81f3067609c439388190da201840838b7f030a3584071803700e108d6156807d03e60cec138872510561d8c39d86e50e4e206438e81a300c2019c68a8eb301c60e5c05b91f524d20de423985a70c3617dc3488ef90c2e02fc0678235029947be0338d891f9a056c7659155821e05423c3c0ef0102499404d4719a34a0b8211ac019067601f4156808104e21c94415809b0e764a9a0a9c2e1046a3e74822907900f6068c19d82b703e609c439587cb0dfa054c729840908163f8406d8187255a0a1c81082532141102e03392c6881301ec081810f02d6062476c4153a0f20adc03d81f3067609c4392882b0dca1c9c40c871d034610247f0806100ce47d485885ad2156108485680e9016e11e485781bd02a508d617082ad0e3245547cc81a3234a3f641cb8235210239347cc807b00c2019c3c3810f029a06f412990972032102c96047879c9a3b4401e8fd91f32061c073807b23de0a241299018846b3f641cb8f9903460ab48408fd901ce3e6403d806100ce094c80c909903d608d4087814d037a425c20591cb0b5a108c849440b88f2120c938423584a640640f5909901da3f640738f9900f63b440838043046a0a043c3423580c20b748e3873d10321acc38b871d0026087c11a840b0b26424c20e908ea4db018439392cf0e494556156807d03e6469493691551c423e2414292dd84da1c94415873b24f945560f982ad22aa39647f680dd050a061c95652db850a396296bc103021e2dfc964d2c9030e06146fb52c99c6a0624759515583e645541428283256b094c7205155855a01f419d82710e4a20ac39d927d1c6a0374956818922aa012c75952ad80fa0cec138872b0f961b7c5bf8005012149f6156927ca2ab38d40c491551d6549b69568fa103e601f415682531f1a0a0c936826ca55b07cc03e82ad067609c407681f30f0e0a04936527d81ce0e5c16e526d8e4a20ac39d872710321c7403082ad046a49b407580e72006401c21085ad200149b615682dd05be0e5c80392458b5a188c8008421200547fe136872510561cec92c82dca3db0a141418e40a34b019c0d7815296ff01f40d1833b16fe05aa38cc2ad207a3e4c19d87191f9a0e5c073833b055a413c03e8253202207b4141872304e11c7e8f687248e3301f403381af029a043c76584091c8a0374142803d03121bae922826e881303d489f835f0f0d0b86170840920b2429c84486eb1f4d1bee141825320551bae03d82ab216e094c375902b21be03ac14190db240610842d690d68dd707cc15582532056437c14192030b5a09b486b8725084220ac86d873b0c460b7a204c4091f3a411483c8f4b00f6068c19d8109056e07cc19382710ed21c94395882b0f961d8c37e926d06fa05ac1ca81c90a8a3f8485780f50d73) (q (ReplayFast.packedGroup 6 0x2dfc931826d0502027c234841d2069135e8628477084642f2151c23502a202dc26b82a3017e02f407680f31baa039c0cc81f300c20aa403e9275246e498c13682810506458c6ba527588f211ec6eb8ddb24671a8c2fbc39306b60e42151c0b702a208d426b92a7009e039c0cc81f300c20aa403e923324ea37542fb82a31ae917de23981f30506200c90685a70c3617dc6ed82cf0c2e1a8c6eb848324f7107c6e55275809e02040f98061055201f4939d0fb246748dc931826d22270a0404d50fb88e611e423b847b1bae372c6ed8cd1837e01ac93d464b8506483226bc1f30552135c13682830c96334266cd0fb0711192e129864a89af135c668cd1502aa47cc69844d786c6094c26b864b9d8605548f98f2689af0aa4393921923ce07cc11986750e52478c38b80e70332018403e82830e7648340e49233020e0554889804302da0cf4936821f0d660cb466c857d09ae192a1dbc20106350b861df8416846b05440f9807d016e0d8c17080e3046a4b1c11a82e102a202dc1db80bf01fa038c0f982a919a239641428035244349cc1364cd1a44206c407182a90746496c92c86cd24d206c40f980611cd2382c0d08cd100fa09c48fe925508f24b8c735522183e60aa49468e59050a49d4910826ca51b06c415483a324b249d46fb815723e2382a93ac6cd01c649a601a8070a4b307cc91091ff84e2334619b83889983052411943b782a207cc17080b703620edc11a8cc11cb10ede07182a900fa0a148ff423585c2038c0a880b7076e49647599269017e02f4079900324b63c6c0d0823505020a0c8b18fba846b07cc03082a900fa09b411a920d23fa0e54310925519a20e42934c3b7016e054417092591d66013c07181f30552026c15182811f7609b401c928ea4b3055c8f98f1aa493169c20b52458d4615828f6c16b249209c2151c2a322c5398e801847b19a311e480486a320090ede17080e302a207cc03e80b7036203bc731925901c60d8c76e810719a20edc9469026a2b307fc11650fd80e2475c88d4e6381de33060d883a303b932ae90b80708b0b1af43a142e182a207cc03e80b706c60b842c28cc11c6a0a1406e92688b0b161407580dd19ee39a42138e631cb207cc154825323da390413680470e4e1c5c10f85931cd916160f9807d06c6161467b8cab2581161639a8585218a108496d90351005161696d81f3241a188c86442e182a20aa41708d610b0a02ac0759003084e10847fd900720020ecc2d6915923cd16167f681f304a63eec80382831006491490642e182a202dc17080eb0b0a37546da80ef03620e8c90750fb859e1a922c2c585016d40d686485ad2179161681a80ef03620194075808103e60aa4401826d0e4e48641198585084247c40a492751ee5161687d85ad0b56439c95d90fc85c302dc0d8815106c60b8465587871a2a041c1db928d1ae90ede0f98061055201f4141873b0086200c136926d0e4e1c5c90c86b3043e08741198585061219d41cd876f0fba203c1db8594a5bb07cc03e90c521923d5c0d08423217a16b423b8b7ea5ab16b4967c3b308214b1e6608e3525830a14934503383e647b490682a904da200c819905b1cda49b431180471cd2109c73152bd898618d295dc2cf255b126406a52a781da013c04e814107e610ac2345259a45a0a0492c8234a54b12e431a520d85524834136528fa4da401a946c05101de0a8c04d528b8d46157a943c6a3059e0e42942d1450b3149ee16780d4a06b0a049145033a06a188c2d69033084240b2919cef70c4616b477984211ddd09be8bb851a82a309bc7e680b702a236240ad8ecb24b60564799464b8d92192a8b1c04f028204dc04d80a3005603cc8b1822ca26b0cac8c3875082a309bc7e680e7055202dc0a88e45050a061c89a905b807e07b4665c091248609b20a8cfcd01ce06646658ecb02a2413a39dc07d050607b411a415181da0204154807d04a6496c80890691e660a0c0f6805f04da47f439d925505be054431181bf20ca419c210848320bd332e073904f0552094c8089069050607b4021826d0e4e47f438b873b043e0b7c2c98cca84df02dc919826f209d332e311905a84df0d8c7228ccb2022037414281b105520e8c1298d89006a077405f8389066e09bc939d28d00e1332e06e82850386332c03e81ed24d3462c11a43c58eee0e6a1e1c3c507861962933c1a50fad48ce1708d89016e06c491987871d9548ce0d8815723e23cca912c74f0e850b8605b81b105c1487610e92038e2e1c9a82dd05b084e41928f7c18922cd47a63ea8566a3971e6440b51c98466474c3698070a2d715cc2bb909708f242523c3c04f0f0d1d8e13891fd0ec5459e0838834a2cb08e48acd1f70821150e0d58542a29f01848a74235855208d25bfc0612395289603091e8907b036c512483980fe4a2a41bc2ab25091abe03186ae906b0acc5bf483180c24b52135c07d04d520ae23c926690530ab4934482180fe49ea40cc0632439204603592ba901711dc943480580f24a3a401c2b1240501c602e80708b3319742cc416b80f605aa119c0610465025603c809484db01f4136416d80f605b20b8c07b02e110460318410812301e4048443b80fe10ea0b7c07b02dd08de03082368477018411d423980c208e221cc07f0871024e03c8092812f01e404b48018946116218fc661063d) (ReplayFast.packedGroup 6 0x10747d74f33816e0a8c3c3c25504a203ec9368f330f0e4162799c2b103e60cec7998271072a1c9c89f9219202141661588e5f2056437c01f82870c96200c2c985ad21aa107486b4f33a2764b449694e45816e0a8c7228db5016e0a8c7228fa1016e0a8c72280fb1e661e1c8894f3385623f8489f92dc9c8b3914765c2551a9539161d683cb01f607cc030825503ba33460cb81b1036636fc9468dd68797375412a90c485470a8c6c48cd11f9a056c0ac8ecb021e3cca1e4c3cb07921962668c2a31b1202dc66880e501b241947229059251e3b2a82cc0fb02ae413c79983ad035e483a668d04f016e33448328f93875a2eaa668c2a31b1202dc7c9805d075a03ec39a83ad01f6416466881a303da488c23c81dd0366419a947c2a124594a3623c9222a3bb01f415991dca44701f4159833b24454a2e8eb92bea5074b4485b52758b26192a936c2a1245149a606d8e58a4b33fb407490c4a22742dc0f99112a2cf36fc8b38d14a44334540c28d60a407181c35251ffa3ae08ca8f6c255210145ae23c87d6a2c7019c0dd80d4a227444c72c5151835e4a5a89dc1f31cb247d4889d1ef1db943ee6988db524b642cc68a8337020e47b2863c1871996093c6ba50bb8542026a859c1bb05820e841c450b18332068478d50a1856207cc03e8061246e498c8ff509b834a431a84cd05b1a95423e1d68fa0a0b709547d05011a5a2446a7f0c2f124513e7603392c49f33068c0cc8ff89e4f15d40f14e53872a0eb48aa91f525a1371e0df838899a3093c8084787874a1cd60d881dc85470a8c82746df858206fc95c4151837e0542325c1ed04da480c10f42a384aa02de15180b72141135e2418b7e816f0a8c05b90808943125c20b4235855616ac30f85fe82a30b3c89d40b785463e840a881f3055602dc142826d24c61b7c06e807d00c20a8c11a8199030e423c91b8787012e01046da90bb084e4314250920c816f0a8c7d082a31cb208d415180b709ae36d40ad81590c963b7226bc2a301da135a325d25b1ead0a8e05b82a30c96411483c87351fc2371c6688da69b8f394c82282b11f3a3f840c380db1996094c8104ccb850e416a39ad0791ca60e8c39a8da701b200d40d882b103ba02fc663d2591e4d1e1e01a80d91995192e15180b702a20aac3258cc71f3238840f987871d3a496c7838dc702b2352a6e3c0e71f3207cc1558e21050a09b41298f8d007e49b47da478781ce062c01e8786998f331c6e3815b02b23b4492d8f3ea12f0c2c19f4dc7855607cc6e38035211d371e0ad8df724b605647054cc781ce331c7268d99030e094c6e3803f203142569189191067d40ce22b80929b8f0aac1299099203207ac14480910db61b7c38b92190e7e087c96692be998f066403d80e7055601840f990971b8e331c84a4dc7a12e00cc0f9819900f6039c0e182ab00c205548198cf71a2a0a14020826d1b8e47f427a9255027a0094212810121f63752819c1f3033201ec07382ab00c2331e8198285030e010413691fd24aa039c14281f3055609b493186df012e416c90684a108b21e5c40a8253198d425e0f982ab211e33dc15581f3211e40ce95a80e7041a1cec0e49032a12b33dc698803d24b63452847c0e7030e1e1e1428cca8c97054415582a3016e192c7cc8e211f1207cc14280dd04da1c9c90b873524d2352a325c1510556018415180b7046a39347ec80dd03621cd46cc864b074606c403d81a12422393401a90950f0e49fa793c6cd00e11e1e0d8847322d611ec23c909b2516425a325d1f11e7d05467c9815120790a8e05b864b0546369c3c38cd11fc13b6618d87450ede0e62668c15b02b23b6492d8f4a8f0f10643c38f4b02ae3b62151c64b016e0a8c6cc8cd11da2496c79f878702b23f623c3c1b10f0d3346668815b1fb1334620c81571e7d10660d891f08547192c05b90b122a2334485880e7211e02dc15190b324b605647b9925b009e03cc88981f3055209b440187270b5a485c7b58071083200ec7b34cd199a203bc32580b724423c9c8a850bda42620b2793ccd101de488484780b70546035c0f9927524b605647b790bd1e4e4a0c1409162a50707cc90686231ee549d605e815b02b247c47415221846a3e22668c64b016e42c466891519a96056c74e925b02b23c1a668d0b1211e02dc1518cd10032013c913815b02b23a0a85ec2a9050600e49104cd1a166496c66881591ee5334692d819901ce07cc03082a900fa02040ac8f6f0c464834140809f089e424c239847708f611e47b58f7519a23dc2859c15b02b247cc74150b18c9602dc11a8d4b1f1206c43c38e9d23e2055c783464b8856192a856c2ab0b56187c8a892bea15716b4401508f82a23e4a325c0b70c964114856808100ca03b48558f9d00f641e415881f300c2012485887351fc2066407490b30502027c2278b7f0fae423c3cd81bf094e159485750ab88f242ac0df90aea1670ac40f9806104da200c8fe908f24aa06fc23c90aea15711cc23d80d5059e42ca847c5ab0b5a42cc95d90aa8c97192c81e909501d601240768253213240643119113211d424e3eb9282a11f07ac15582df0e7a1c5c90c92bf0b5a424c20e908f008e164c10f464ba17a3e4c7d881f301d6094c7da8f8d0c46192a85ec06d054540d6015822c89af10ac024823501ce06640a881f300c20aa403e84d7246e)))) (q (q (ReplayFast.packedGroup 6 0x1e1e1508fec8833431406f8e58871f1e1c6da42a184aa35820e0c0d7252d04361508419021a3e240ad8e9d02b2043c783410d88320a8415180b7100604340e0838f24b60ac40f9807d216232dc0ac8f711ee639147738b7e996f0ac40f9807d083e394a1c7d261037e0b04858838f02b23d5c1d090a119961a8c7ba84851cc50e3e0df8cb70ae212340df855f0d464024242841f2001070605b82a3054210640868803071e331c08781c0998f47647cc81f300c2331c9118e0b02b23dc4722c4831cc5382e19d82b103e6018403e8f1b1c8a40121c7c4191f3202dc15182a1021a200c70581bd198e0e3c0ac81bd03e60ac419d82710e4e48647b991e71dcf16b4731c41f1ed5382e8ec848d1f320ac40f98cc7067609c439491e30ece0e3c2b88ccb0d220de40e4816f19a314542ac4ccb8ae22eae246855e871f07cc158833b04e21ca43b38f1b02120c9c3b4837d0a2a15c4902410d856207cc030807d021a0b041c780bd032e06ec0df8bab02b23dbc7ab8ccb1ee20e8491b87d724c61e6c1368281060a186c4154bab80fa3b9c7f686e7242e093c7dd87b9807201c21c7c10d10060e3c8ec82c121622eac0ac8f5719961ee25d5c2c11dce2eaa1c7c80324c2043416082b103e642c41c78cb702b21ee47ab4cb785822eae7f687b9874242821c7c2c1071e05647ab8eef07421a8c1c8438f88e642c41608f1b1cc604247f683a1071e158419b8cd0821b200c087810c8a87150c23c848321cd150e87c847721d10436401810d01a23e6415881f300c20b4466381c10676488c29b82710e4e485c90c854302b23dbc23b8f6b23ce01c42d3803b082e0efc7b345bd8b6e16f432c454383e60ac419d82710e521d9c8018f1b08ee0424193876922aa0df433784d10a060e7c3bb87b8821b47647cc82b103e6018403e8cc70676488c0868ccb0212056419387690a864012086c1f30562331c19d82710e52478c7cc8061244614dc5d58e0b02b2072465b883502de04348964e0b83e60ac419d82710e521d9c2398f1b02120c9c3b4837d0a2a1a442b04cc79ff205647b04bab856207cc030833b244609c4239872923c61d9c8aa8379064e1a4478d85610a2a05c40b785330206061c26c8139009e382a401c763175647cc3b182b103e60184401833b04e21c9c90b8ef5037a331c01b8070998f07cc0308cc69deb3e64401922308e60cec07f876300ce3be40ad91ef1c6a3bd4040900501aa121c16190089df33e64401922308e60cec3b18ef5198f107c6634ef58ae249742ac810319a314543b44bab80c207cc158876323e61d8c7cc8803244633440de8bab02b63b9e801847920093346239876300ce33440ad91ef200638d423d808101e2402416180d499a311cc3b180671de62eac23d8ef924ba0b0c012929d25ad2eae7d58ef290073b9c0ad8ff88ec71d8c78d815b1d051d8e0ab81591d65106615180b70832200c7d8908f1f6a06c40d781b31f4e3c1c7d987630906107c7d74803a11e200c7d381b11f69200e8478fb503663ecc23c8763035e3c1a3b1c2b100c201f40d383272435106605b82a3054210643b18bab10051d8e15881f3074a1d8a401c0b705460a8420c8cd11005397e2c7865899a306c41d28fb4900703ec6688e5f03ba065c0d781b3100642da72fc2b103e6018403e8fb5032e06bc0d9880321b6437423c923724c609b4140922d1cbe093c143902a90070ac40f980610676488c13887272432200c6654eef9ede11ec7ba4cd1856207cc3b1c3ad0ec642da20cc4191bb606bc80844199f261062663cee71dea3bbc0d184832445106607d82b10832334416083a5036207941c890271cb200d466350279bb60b04040916308e6153c84d82c12141376e6ed8f5699a3106485b80fb07563342808c3ab1f6b03ec0ee4ddb82ae3b7220cc0fb075a376c0d881e505820ac420c8fb51d0600dc6634fb5836206840ab8ef30ae642847d5c4791de9376e1d680fb19a23b9c0ab91511ec1334615881f300c20cec0d1922304e21c9c90c880303ba06bc0d98ccb9ede11e47b84803864e446a150c2a3056207cc05b880319a2352c6b08f8d1b6a352c66582b103323eac6df90270742376415881f300fa3ed45bf85ab0542376a7dac2a11bb6121493d42a1858203fc31582a106093eae7d5810f1a61332e6da8dd51f6a36fc1588ccb01e2409a665c2b1199606648089027a18e33da808c2b103e6018403e808124e5332e027805519ee332c6ba4fb5833207cc030922308f2375c7d592611a613eae0f982b1067609c4394876702120c9c41a81c922a93e366b081991a2a48840aa90fb22cd3cce71a8fbb200e400414390aa9ca7401c80090050b5a135e0d284d699a302dc12a8fa1016e0a8c12a825119a2388693680b699a30ac472c8fed204e332e0c38cca90070a8c15881f3016e03ec4018cd11c42352c72981dd056207cc030807d032e06c40d781b31b7e34c46eb833b1c8b042419385430ed1388615180b7084e0944158926d0f0e38847c68fab1f6a00fc143927499a333447c98db499a3416c07d825519a207740f081b12226012425b809c99a30e947f09112900702dc07d82a3056207cc0308e451006352c6ea8cd103ba394e1d28dbf0ec70cec3b18e5290070a8c15880b704a23ccc7c68fb524da388401f82870c96200c2c985ad1f56) (ReplayFast.packedGroup 6 0xcc607e80ef1bf10ca619486430661439e2f080b6a1bf145c21c50db850a436a396c76b0e59437602a813ca1b70244921924ca1ab478c36e8092a18f0684084816aa18b49dc25450bba4a2024285bc085058e0352082c1050212378a859c6b10d9d34e669c85e11a6142c614282dea1570164018471f83da0a1c92642dd85520b7438f924ca14312142d48410a13718841715099836a423e08b814ea11306dc1aa82c7071142061aa8722a0cf1f0c42287c10fee17cc2f2863f0d294196078809ea0b745bc3b8505984c617cc845503da22e1a52500c57d0b2d27e62be91d493a714f44d0c6990ad221fe3ea8844828304440bd413b8282006409d47f98be61a5a17dc87f05f61fe243fc9f905f71c2403c887f00f606440c982fb0396274a17dc87f05f62804286812d134140ae1fa859c93f3205c03f807d0c7227e2813c6530b3940463858192a013197c803c6c309d540163ef87f4a007198440a4ffb81e6027a7fcc64d0b3d3f861848fd98e9a0c6a503d1cb08b90bee17d8a070d8220744dd4fbb8c8a13a27dac4cd0f4e13a27d9c4d909ed3ec61b483429f5f20b43f885e89f1b0bfc3174f7386120db41964f71902a1fdc2f54f1b844600c2397c7f10e5d3c263ad916f221538d62f985e89c4b162c0184e0b899e27f63df917f09d527e62f589f893771994343496987ea11c249fc81f09d6190434348e383a615ba454c58b0b1200c2427c49d0add14ae26c852c8a47193c29642fb85f627f429187c50ec21f04368807b00f201f429588a9051a0b5c78d89688a5701ec03e835d1e110bee29582fa85d30ba494d42fb9376148c17d86791402196c89542fb8d4e0d8c47189d30a9e154429187c10f8a1d84368884f00ee01ec03c807d068624fc1c28e3501aa18c417d82d1051a22a24ddc52b0a461efc40f8f8d0d4914ae29187c10fee382a291c07b00fe3dc426585230a4226ea291cf7311c6274c2918f710c9e1a9430386090d52213c03b807b00fe01e403e84df09c2105c2958531088e12f42bc81b1196e389470f8501029e3802295c4e10c9e1a9430386090d5214ac0db80d502f6131c1aa8579196e39327b8cf7110fd3eae26385789ee33dcc47189d309863dc27c9c60901a93dc647189d30a4601ec03c8579038606447b88f930e093dc61b188e313a6148c7b889bb0a5e01ec03c807d03220d2c380893f24260d0a7d4d23f07353e9e0e185789eeb0b5c146452380f601fc29b854b137613442914f7391c6274c03f807d1ee226ec2a58f730a5a193c35285ef13f217a43fa881f0a2244545004f739ee6268447189d30a963dd27d0c13503253e6639b828e9eeb01fc03e89f91eea17bc24a85e90c261fd41678f93903e1aa47c6c6630cf21a1c5004f758cbe1a9433186791cd228027b9c8e30a16274a7b8c07b00fe3d5e26885209da30d8c1cd4e59a4261c02471ce590cc2238a72cc9f91da201fc03e868f105a1c2c3b087f10bd217bc3538f571cb225a27b7c70b0d1d3d86330882d0616484c1a24f5780f601f41b1834306fe24fa799d18508b53c6e1ad8f09927e238c783c30b06893be632e882c9deb0b24779c1fd04f13bbe03f807d1c413b9e40f87f49da319e45008ecb8cb63a763318e69905e1a1a731c07b00f2394a72cc07b00f221fc729c1cd032139163df881f0d0d38d624684c701a9382e03f807d0bde382a710c57f0bd5382e2f489f89bb7133c2904ccb80c21e248fc91d30dce002c95f4cc780fe12043eb4cb7810203bc06a480380a602723c3c449089a0f0423847678f0e06843b347878f0e3c0c0d48fa88f0f069c0d181ab1e111da607e8f268ecf06940d18f628ec70eec393c411255601c2151c1ad05451b960d980fd256d192e01d842181c601c220cc2ad072e48dc96c837687970f2c6b080d91c690f2e07080db19ed0e3e161862b091e184a1bec1b5022e05ea151c5270dc90a8606080bf0c2909c630e85a90bfd087632c81ff0062162411641c1822205360d6817a821b05ec0bf811f0a5902de14181ed241901be05b806f207a47b46cc810d1fb2056c0ac8ed1021e3cfa086d08123da3664086814d01b24a3c726414d821a05348fa8f3e829b47b46cc810d0382393401a83ad01f608740a687352111053615b814c843b07ac127901883830eb407d922d0e6a0a7c8a8908920323cfc15b81eb0072053619391c8821b47b46cc8ed102ae3cfc07d915080df02dc151810d01ae070407080e500de03640a690031c6a3fb415881f3043a013c158824f200e3eec04d809d0502119c32585931ff508767c487631d6608747fc9227216600641ae809a843b041c19d883504e204ac39392410e2e3eec10e82810136006438e414d829a3e4c150928f1cb10a867c98ddb035e0eac907414d9cd205347b78157251e3bca0e0c0b72132070408682a3016e0a841be838f1b6a043415180b704a2108471092691e650e3e06b82551ac2036c67b804f21750df615881f308563e32150c1c1021a02dc92c82a104aa03a46ea41c183823e840e0837d085636d21bec10d0382106405b81c11b6a0df47f0913e838302dc76580b7021a0e3c0d781c0871f0df47c980b686fb043405b837d01d20f2a1bec0b70f0e043415180b7071e029c06b8255075a34c4084873515820ac40f98dbf1bae0cec19382710ed21ca43b3854506f9)) (q (ReplayFast.packedGroup 6 0x59c04180811c32023c0128017010a143409c929d0aee269c4c5826302923c024d3c087010211b24ccce01251a26cc4cc8263010e020c4df92d30a6214cc7ca89a693670dd42868f41010e020c95a85310a6626cc7cac53709964b827a0c3631e824aac33c8f950ae61aa24ccc311018a030c042833f0eb645fc83e8393256a14344cc8e47825a46aa65cc9c9121a485470080c7018a030c04288b7111a32e497a8a131c8e271495a8393142e185482c8a0e9c8f22dc446831102ce4bdc5074cb9932a023c96b8081010a391a4e4c90d062248544e49073141e22dc13192d3138a32e40b3888ca0e748544e488b7121a0c444d6865f20e64b1c40a87f7141e098c841926d142e0d8c9848a030cfa1a9c2f785e70af615fc81589f4a61319d42c191288eab19f43aa530786c61a9a963c0870106132c26785331389420e32f831106ea49b2839d215139222dc84180c7017213245078995135a41cc13192c7051e023c4465073a42a283c90a88b71c02098c7c68081010a18ac83982891c8d41ce0429072a107380490a89c9116e278c841930314254b1e32f911ea107265404284a3141e098c84152218afa197489449c99c02272429b90b91f4626da85cc087010614c24e4ce01121a27247d1c6790d192726700928d018e031406183930abe27227a0c0c5004e09044f4c67b0d19272604280831f4642e419d81491e8126de4f489b70a7a27224f4c5390a8a27a27cac025002e04dc9634e2b8776476a65dc1491eb5246625191b89227031c06180870106193c33c855f0a6924367008087010638ac48c8cbb12264b4c4868f950a6e14c27cac65f102e1eb42668e91038613ac091885f030a4a7265dccbb10bd3a468d485688d871b0c8d54cbb82ce246428a80c70186020c2ac924f0a721f0c65d88169c57226c7008e2b10be059c748889a9c57217c06380c3010e009400b808312264b4c95a8531244204e47154e91810a020c7488f94a0b30dd482c530590261eb4274530385fe18d2968c167249d485632d9187103a445274ac68724e62072749ceab1d2a061c6f74e01a51a0ccc9688e01242a0d7c44d8897062219ac74988a102664bfa749d2d31146225c04188551d2604ac0b381491cdd4c0632d8e68a5ff0c7497ec74d104e1a1a963ce171c5e0cec96352fb8b2e49de3f08748a42b38041af889ca07308a41524f7f861204ac18e4f7d86120c72749c025002e04da700c33325a24a3470088ff0cd6021c0128017010a2314184813710c604ac18e87430e961ec43d691ab126e4b4c49c814909a2141473b8e830a2e3a4a79fcf37064e40e2787c4810c021f2c91b4cc7998e4852700c3a91c013a4613189229c2345bc9184e01804a005c09b928d1c02217c7088e9104c6221a748c025002e04dc0428e91029239da748c0c70186021c04292eb25a621cc74881491e1d3a460aa8f3f0a2e3d0428585589c230214041888704c63c0474881551ef938060128017026e4a3404080831c2e49dc7498f7f1c0205547085277804a005c09b8e1704c649dc04380830a6614c496984cb0a6e269c9708922a4ef009400b81371c2e098c93b52f99d46061c6f34f7f850a0a1c0c58f7f049e3de2749c0810106378c14282871d26093c7465011a0221a3a963c08101064b1c7174e51850e0a0c728501f840248c271ece3d050a407a97bc26319714bd60438081097a11b2979c57f0b2d38ae70b82631c554ad604380830a9614c2715c0c50186021c04189bf0a62152c1c992b51c5d385e0428e171c56061c0c48ea69c57385c04080851bd606147155277a4ee221a49fc65b102e20cc3d6893ea5e310d42f252ef886a146a976c4cf09d54b4e043808325a54bae975812d0256234a975c85b026621ba974ce6f1bc2061c73851838cee460a968c94b25a222340b389c51256021c04185310a6614dc26584d9135a4b8633b8149025a14148b984eaa5bf009400b8138a5bb0c7496dc74d0f5d4b46968888ca5af098c50752d389b214ca968d2d125a602040128017010a020c09b88f30256378c74682871d214b4e0408025002e0214041824f026e23cc0958de31d260a1474852d186be22da963d2c7064e39bc77f818b1c014b3615288b6a58f02040418f7b1d1e062c70a50bd902a1b143124cb9810a020c1a28cb921794b163fb875c9013202440a52c1902a1f842ca4e17810202140418e171efa062c74852b98fee179a95ac92306ea2842955c9c906ea244a953c0350ec711f43b1529b8d96179a93bc167137d38be04080831c3738bc70d51758cd64a6a717d2771d5a06247174841a2ea210270dce1b1f054a86895851ca53b02040418f811c32062c74a529b865a1a1c3648826a52f0c2c8c7528f86ca462a946c0250186053a711c18b030a388a93dc6c309d13a5e32d86849c373a5c0c58e1aa4ef06140c38df0a4eb014c04f52738cc2461a8dfc5fb237d49b6131882d24260cfa934c2090416196292cd1090a721ef43e88568a48701f41549236a47f157c05e84c8887b4a8421e52218ae6157a90dc0ff0991481615b81ab0dcd47d606e80e719cd47be0788297013d47b63368696a3ab03ec8e4c1b101a9459e07d9163836603528a8c2bd052607f413b513f8afe166289dc45308a237ca889c65b21f720bc88850f985ae44ca874c6270d8a208a7d4cfa92221) (q (ReplayFast.packedGroup 6 0x23bc10b89f09d9b2074651c7450635267e4868d0519c2061c681490d921a339c0c48d3a921b062c0c28ce48fa705542b447b7819202ec0f28f348d5f1d1c88543238a1e1abc0a4832302ae05643e9849d00d6019421683d3122a2424266919b09d91abe19180c91d9a02ec0f287d3093a01ac032899f0d5e056c287842d26660f4c33b84cd121a13b2357c0e5019a0324035806900ce3c7c7908f191e1a157c23b85ad0d5e1c9c3db92be8e4f00440038726933f1f4c19180e501923b3405d81e5019a01ac0348067268a3c7c7908f191e1a157c23b85ad0d5e08e43dbc2b9056e3c8c3518f148647032476680bb03ca1f4c24e806b00ce01948778d351a3e4184287842d26660f4c266934500ce019469b806b1a5e01a469185ad0192033469a855f194619dc4cf85050b9617343db857b0d46204c1918d2aa1df05240648ecd01760794066806b00d2019400f801521de35946b38d551abe41842af85ad1176247c28785cd121204f4099933aa1df3b349a2506d86124c2279ac06700ca3cd2766c7d3093a01ac032850f085a0f4c199868d0cc619ec83093471d9a41b44cfc91f133e13340a491729db30c2476c5071a4d60b7a830c0cd01924182837c6150b9941b62d690cea0c319e42af4f359d0e3cd4686806700ca40f60aa8d289e6b019c74380651ab53a1e743815902b639ea743ceab02ae3c4a65dcd3302aa345a3e9c7d3019a032405d850f0abe32ec743903d06660792743c0c9019a157c00f8015027a019c0328e871a6a055468c4e8780ce3cd40ad8e86a07b019c0328d651e6a3c7a65dd03d0a1e03243e980cd0abe3b34035806900ca27a465d906d21de18ac12e4f5b9b723d6c0ab8ee099770324066855f00ce32ea81ec0c90fa603342af806720c240f44f48cbb9976247a81ec7d3019203342af850f00ca02ec033801f002a40f469a833303ca3c7c0ad813d1d0d40f634587d3019203342af9061029240f279ac0c90176007c00a815702b20ccc0f2813d1d6d3b36034806700ca007c00a8d8d1e6a055c09e8ecca0c30334065806b00d2169c30b90ef20de41842d49070a1df43bc87985ab21e943be2d685b1220941b60358069220643bc2d6906ca07b01ac0348915125a247c33785cd0ace17bc3e7d03d0f9d4d1e03590bea67b47a44225337873239fe3bb88468fa74cf473f8679236a01ac0348065003e00549a2933703a623649a4850f027a4ccc9a5934702661f4c68c86a30b994d26034806700ca052469153378cf246d499e8e7f00d2019400f8015118e4d244b3850f027a4ccc99b934b80d6019400f8015027a4ccc0998d130b5a346a9a4c679236a231c99e93451cfe01ac0348065003e00542e6850f027a4ccc0998d191a0e1a8c9a3c06700ca007c00a813d266604cc68083271a1d4d1648a934383a6240299ec679236a143c99e53418292347a73fc679236a143c73f933da67a01a403288cf133624244aa856d06121f443ec87450eee0c6c1cf933f841a0b4412c533d803e005409e80c9017607940358069267a04cc7588eb91d4a16b43e9933b0b994cf646c88bb099a15b4995d32b22d14cee32f806900ce3adc7388ea50d463ab41938e91122939fe00f80150a1e04f406480bb0cf246d40f280cd00d6019c070933b0fa64ce40ac815b1d0a3a0474384250992156473f844f00761d8c0388e830d9e14a423186d91bc24ba4049533b80d601a4033815902b639d474085ad1d113a160ac815b1d091f4e4e8896711c2247c4cf81d3061204cc2b6831d22de1f4a99cc06b00d2180c2e653378266341a99ad2db22154cce4cd81d312a945ce282917309d14cc6035806700ca3d546d981591fd54cbe0358069265b161c2e5532b8f621f3a994c12b25d14c9e266932522e645a2992c13323554c8e1558b7ea6431abc95f47a98f520e6a98fc2b9257d4c76253931b99561e7a3c7c47508a210e41f0877f0f1d1bf606880c103c9111606080bf0d4618620b5c3c10889001619d82850dfa05ac002800f21b51bf637e91e324c61b74135800701214c6628b8170a1b70aa486d5317879e196211dc2b104754c5608d814ea627100c02a85a2a623076c25f8578a61f12541e78446a61b1fdc2f247c18fee1f02985c78708d94bde3f88742a5af10bc2f252cba59604ac0998a80a59728ec0968b44a58f4b1c42b813310d54b1e096812b119d4aae40e87dd0b294a7628e87bb8f760642945c603239719f435251418cce1a0a889c57f0b29420e0d890b6a0e714ec83986450c8217948e68694a0e714ec8338f3889cf19142738598a0b3161c2ce4fd98f321f8a7cac08f1e8320543cb845e9e7314ec28d4f018afe1f6c3f885e49003472c4004cb98be227262c185e4937f0fac1fd8030936f006496549b386da0e6a4d3c05301452666330901e93170d7c09c49458afe165c49ccfd90fc9244e8b7831a910f4a2c0384139910e04e44a5911311fd04e64438e0102721a3406380c50cf619e448991411282253c4db89450c3217ec868490d8f4a1ec4282413991fe4a340438025002e020c431850d126e04e4266812d02924b847378e830a6e145c2988938910f4a3448689c91972221c42a8087004a005c041850d02722284266812d02924b847378e830a6e145c29888a2910f3804946898b110e098c04281491e71262e700928d1332) (ReplayFast.packedGroup 6 0x3f867f0868ea8f70b44a3254378c9e14ba9dbd3b704f14e6624494369677023c9cc4abd8cbe2af45b38b3b07b2281e0478a06a7172af459d808f271551ae184946aa8f317bca3bc2d10c5d1f961b6918a8fc71f8c3f2874d0f5a51dc18f4b11961e2c448a0c5d1228145368a6809c8e8f0db43a354778c9213b2877d0ef16ed1a262f791848c83197c3478817230e39a43a687ad103a19043328689221e13a42c98aa8a8eb2cdc59c94738bf64742a38c44728df1224a36c4950c5951ae106831aa5534aa43fd4ebba816111a750cea11d76061c6ff546989c205e429754678912111aa32c49d0c69468e29e91a28d871984361546387b2456aa30c53d1d21517e1e38491088d51765b593a316e9211e24a8618878b0f14423520996822c9c5848b43169a2d3c29d836d2411303e8848c0ea8b717bc8e854598afe481a766c3091d99515e03d8079202139667d08e59272551566658410a8a720743de9108a8a30734a06544f8cde1514905544d889a1224238544b839646a2a24c1cb1d2150b6043942d0061511e0e58a68a88b03441c85443a4b231caa20c17d01a21132a1fc01d285b0f04a16543d8cca3a52a1dc4f72873044409b543783ba15e2a1ac65b0cba2daaa19c3f32862044427b4fa986da3ea2a18c3f3285950be38184f702464eeaa16c13709ed4d5e9ab839ea857048c18e542986120c7aa13c4bb01a9507e011941ea84b198490054238ce20db434b5421805a007409e541f819a1132a0ec3cf0899506e25e862ca833464484b52978cc24a5aa05c3cf28154ede15e93b6a7b7082c9ed54178ba64502a0ac3090b0a3df2a09c3f520b150461e9859c8b4708342d153a18e8a1e9c9d0540fa5b613aa8bcd10922f246aaa06c5391d211d1e3a38f7ca8170f042ce53ff899e4ffaa04c61d2351501e8888a2ca80b15f49b1540387ea4efaa00c58727f14ffe416917727fb151428d52c19ede065279cc57d0b9e4b02705ce0b1e7144ae8958f38a7f719b42fa869482a7133c2be830902a5317629c932698ab315462e53f98cf6171262ac5f518a94fde8b7832098af17cc2fd8c569e73133c79c53f5826a4fc29f9c67924054fc60e693ef9efa416c1cf53ed81d6424a9f5c4bd0f0d4fa6330906ca7cf3c1c8c8923098b717c462d45ed8b0617ec2f649a18a7a0da40e689a0a7cb197c40b93e38f5a4c929f0c49d0c614d7609a81cd26ba46aa9efc65f0d8524fe09a893ea7bb12f431a53db83fa167a9ecc4b708e14f5e3308135200d4f5625c83f508594f4e323831ca7a32acc09a8c62a79f1ff43fa53cd8cb6197c5a651ed8bea47b29e5c1ad01a94f262f7862ea78f15ec7b853c59ede4eea9e1c65f2783080419053bf845216929dec6cb19714eee0e6818ea77313349b153b7859218ba9dac203058a09fa9d9c6790d514ec6088813ea75f073461253ad8cbe0f4c266927a9ff33fe435453ab8396063a9d4c1ad03c54e9e17a8634a74b492c34b53a38cba4e7a9d0c4eb0c920c729cfc57f1ee1404632f813520214e760e6938aa63b07348d452ab81ca4c72002c2ad000947760d191dca447068c91150db8ba24aaa3c7c3b50f1d394606e90da9c7b394471e509b81d6426a902c061240948fe246923e84e31214138537b8caa4dea9bbc0fb26ed4d2601f9348a69f01849a750738be641ca98cc1a5263140ce06f9032a3ab0b048ea52e1899a4b82135c2b304d520ae074882a9053039c414482188fa208240cc2b510314da623a93688abb06e42ae534d807a4d328f0c1bb23c147d607191f49403173c50051a186da4682943c1bf250d4e6e079809c8ed306cc3b4480581b2201214cc2c705314e6688f828ea72f09e416482bd0c654e562d88726a7234e44051539380f601f47835391803a013c7d9844aa71f45c418e538d8946159a9c5cf6f03214e260178240a70f085c14753858cd23a5a9c1c12306414e0688f828c9f333bbc10b8f990ff54dfe33786949c8b3914884537d8cf646d29bdc35906ba1caa9bcc0ef01354dde1d681e2a6eb19542e5537381e6028293ec28324f94c8624a82c90c251c9e3939320847707cc11d537187b244fa9b7ca1d14460f6450f536d89b214ba9b5c1b902814da61da845108711c961018724a6cf06bc07781dc9daf011c2c983e28abb124c294855c822f045c913461183f60902307c60f01a61842760ced71a1a09447605137855a03ac311913680a7014c04d536580f604240d091daa557199c2be92aaa6c70c2489452aba5561a0a98fc5b1263d1c5e36d8717043d4d8626784e8a6bf14bc226535d8f4e1f442b751198d2a4464343535b8e364afa8d4d1a90add33462b88cd0a6b314a40be429986920a626d6c0e71b59490e926926324854d5e3ea8774a6ab0b5c1cf5353849e167a9a8c0cb01920d2c1c4534d83164d329a7c07d03e61ac29a6c0db0125409e1fe902709ed4d2e15582b11b214d261448094a68f05647b4534584c6443299dc1591d614ce600f8015026d4cce0f98b7ea5fb0ac438f51e78562479a935c2892389466e1c48dbca20b4bf488541f78c860c720fac1f703ea1af284fc5870b3d20f603d883ca0ff1e3438d45cd84023df22e4c5cd0c9a17227c3d07f050a427a70fce1f1f0e06247194e1f8316061470f510383d64c8a87ac67d267143be3328e689e3f0eec21c49f19166))))) (q (q (q (ReplayFast.packedGroup 6 0x19061fa84b908e21674914865527aa01ac1fa84710b3a1694329864d00a20872273ca77045e0d743208a7309ce4dbca3d8a1b042e4f841ad8a6ca7c312f4217930d8afe4c32273c42f27c2139c2888aae89cf12f42bc857f09cd49ee32f927aa7c314445534a7394ee08bc1ae93e126de29cc8c2936e94370d6c50d547b86b628c29f0ca77045e0d749f08aa514e7197c51f8a27042e29cc34783d30e6e51de25c92a508e20b440448290a7c329dc117918527c151d632f868f0e9a04cc19054078cbe30aa9f1c1d3073d4f8632f8a97155220b488b8a5306da1a629cfc2ff25493b367669110a61b4c34397536f86b629a2320d36f14ee19029b8c39f05a218d29b7ca770cbe20cc40f940689cf070c31686350bde0b44273472f8afe44fc1e984710c5a18d404485ef05a217943978290a61b1f6c3f88c2f0bc94b0e9f1874a94ef08bca478a76a56312f42bc52a98cbe1a3c385883322de04d4190831d0c8e3dc4130828705063e848998b3982c20d8c1ac4a778cbe29dc5bb9187107e2c4c1ad8b2f1672508a53bca77230b197c2178c2ba3a22ce62f78a1c94ef10bc53b835b165529de53b8b38985305243d786f302b929de32f91d10bde506c53b4bf78cae0d6253bc65f0d1e1ddc2f7862f05a20e7c89981cd14ed2ce61ca865f16da2c3c1b69187107e508c2f7941b29012c3618092b094ef2c341b68b62943b12e43164689a30a46a2117c35d085e08bc9459471143a1a2450f8a85150629345408a35042e160ca4987490fc21fdc2cb85e50ba217bc5448a758cf21a92344c35d045e51c450e842f14ea1a245738c2b1742313c10b808f29261d24368879718511a261ad842f14ee2ffc56a8bf71712085c04783090d121d2418d4a778cc210bc53b8f3316711a262bf87970fee1a2422d4f338cc2474441985ef22de1a9433c8ba5292a2ba259cd28b085e31347998c5094ef19849458a7723a217bc3558363166f51dc8994a77989a2e7433a930094eb08bca388a1d251610bc5a48b45168e2c2432e868516722d32342c6750cba17443424a1d86ba08bc9458a752552287453b8a271556295455283d9042e15f418489390b312876217928b25864a2c986948d0afe28745258a79042e0c2433c8b3706354c3632f8aa31e662a9a961d2c30cbe20cca46916f29322872961caa314a619d474a52a98cbe10bc5198a3f290628ea53ac22f06ba523c53a4fd988ba3f642cc521da61a1d22344c6890bc930be2f7862c966f30bc3a44abd9efa2b2253ac42f157a4a2c19b842f14ea197c9458b37291a3eee5b28b6b1e67160c40a8679185f1fdc35285ef0bc92cde59e8b37167319e4a2d86a494eb197c8c3881d14ea48748888b0e94eb2ce48a08b3689cf4aa42f2422f89ce29d45458a350cc22a14a2f842f102a1fdca428a83045e2a04a05844709121254a48422f885e2a1433088150fee5214541868f0d92517c8e885ef0b9208bc7c68a63185e293253ad47106ba139c53a8ae71856023c5a4842f189e085c330868f102e1cdc3cc8c29852251ec22d4a75a8e2139c1ae8a74957701440514a75885e517c53a8f330cc22aec1ad8661085e20543fb94851f76461c41f88170f321a3c39b92c3042e47442f78c29011e116c9f082909853517c614948b18594b0ea2f8c51189a2ffca378447079e4fe49b78b9c9f77517c2178ae315d22b948e8867b0bde18b4a4485c49e672ae459a8b45011e19748e888170bde1e647994a758cb629d4a1e8aba985f0c248ae4abb902e1e643478737185e2bac629808f042e474422d829114f717bc9f04a758cb62ae459a8b4f168a023c8e888170bde17ec3cc8b4708ba116c1e9849d0c661724125842c89cf0d7455d939f09ce29dc5138a7528e22a9253ac21707b229ce32f881710661eb43ef8fbb0b31139ea3884e69447199c73444e786ba2aec9cf8641273e197c2178a23102a1fdc53a84e726e22aa4553948526fa2a8a273c65f10661f7c5398a7b0d86292c2bf821709ce0c249614a758cbe20543fb9187107e517c2178a7526e22aa45348aa7290a51bc55184470cf60f3c2e28a5326df17bca114a75902a1fdca2f842f14f229cc53d946f23a2521422385ef14ea0f3c9fc4a238cbe10bc50e8a2326de51d2a4cca731496525610b949386120c6a9cfc65f28be10bc5228a19147e4e7ca05844709121254a48949314794e7e2178a3f146628ec9b8c3d90cbe205c419939f0f321f7c22e828726e12aee1ae8abb291e525298bc3cd262d525e10b93c0a92b10bca388abca92720543fb9484a923427c2e482430c652aee55d948f826a1b0aa46c65f2905522e9fc862d29130f3ca335487842e0c8255dcabb28e3502ca3854858b0617ec2f2548387b251d640b91d10f3217bca3a5481965646345ae547f811e1172a3ad18508b1487632f921d273d2aee1ae835b15753ebe261862c9f4f17bc7c64abb885e3ebc19b8abb1f4e48761ec865f102e20cc8e887990fbe0ad422e9371011e02340f6921d0e3d3e9e55d842f28be197c0438b3f28ea47442f7862d0b9218bc24480ff088e4a541e681770a5d2aee32f842f16562cdc55d808f0d1e205c385879908b612747d381610a5e0f34a3684469f4f394c0c88fa716b951f60b08e529f5f197c9cf8faf0d1e205c59b8abb0bde1cdc3cc808f051a116c9f0c2d127c1) (ReplayFast.packedGroup 6 0x8bc53d468993464a2c2178a850cf21a942f78b9f0cbe474432f8689026a20b434787f10e9a17947be8583177d2e7e33c86a50bde1a04945865f085e30ba542ca85045e268c5758b9f2516197c2178c1b0bde47443448135127e389260dc44d0782507c04386ab070a0e1c06a84c1252218c2542c22f1346306c32f842f18e6516c11789a315d64a2ca0f8087085e1aac1c2838701aa13045424c73973e2baa60dd28b085e2d745b58b5316ca199c7224a918cbe461a547d1452225268e1178c03045e2a3c4d1842f1562197c54d912b1521300e1ae8ae4978304cc2754a8f934608bc1ae8a7b15ca2a3a5cfc4b328d92a3e2178aab280e197c54b8aa922562a3a55ec48915792b8e2268ae30f0d2d562fd866d0d292bfe267927a95f319a474a4aef8c860c6a4d1c22f14f60d6c4d14ae5a8de2d5455ec4bd0891268e4d1822f06ba2b9409a8af928de112425c8135085e2d5457f8abd026a2bbc8bc8af295ff2bfc60e4b55a8de306c2244aff98fa2f040e6874695f3197c648949715fd2b9632f842f16aa4ffc5bb49a3845e29ec57c8aeb06ba268c1178b9f15ca300a60dc57928de113457193ea980704d432f842f1856197c8ab842f180651bc22683cf106620b48b787f1290a306c2f78c6fa7a6179260dd3f918de382c63d4c038cbe31fc8958c70973f2bac1ae89a3026a08bc8c28b9f15cb51bc5724b9f885e31cc8bc8c8095f324fc4d14aeb845e2aaa572c4bd089a4fac5718578908f494c4234ae3803a4de24d1c65f045e10bc4d18c2b15552b1632886550b892aaea3784489347197c117842f105a45dc4d18a7ba81651bc22649a396a62db426793fc90473ccc62847e78da21e5c3fb829108b629ec2f247e38a0237ea397c3090c8319841db44efa5ba13ba2e6c7ed0f1116d609a87e3227d139e29e8694845f021c1ae822f28d2190411784e71596208c1ad85b511ce18242f7844106ba021c21785cd17fe300c56a89551555173611784e71596208c2da88e70c1211041ae80870b9a268c3f345cd9596198447386090bde4a2ca348441085e17349d9834b0a5e053c2658ac506122b8c25c92a50a221cbc7d18a8118864ddc09d92cb039a05247384ae395c62b942bf867515f12b16043842f158a2e744848aaba5021cba2e6c42f155612e42e64acb82ee0e1c2978ac98c9e1aa22e6c6610e5e1734626472f8afe085c2f290050e5d2aae5718ae915ca15fc8a08ee70bc9286e5d28ac5173a2e7c2e8857f042e199c89148238b6a139c11788e70c1217bc94594690882110c043842f119e2d245a385830bca1fd440f8823168a286c5754823a5162d1c4679141169a208c9d945b5845e51a41ae80870c8216d24f6c24f0c6919ae3358e948b6b08bc273928b06ba16d44f68a3f144e2a945558a55042e15f4a4987490fc21b442cc83d328ed27b647385ef085e197c94591d10d13197c55185cd8b06473a2dac4e7045e0d742da842f06b61a24220808713da04d42e68abd842e4f0a2e6c1350cbe173456549ed826a239c304893f183a27b45e08c8f1efa4ecc3a28363070e1dbc06a839b0982070c0e6857918f91a2632f88e70bde4a2c34493b3068e0d2c29784cb157a2b2257cd3cf0bc92b268e88c1b20da2e3a55ed28b026a197c8e892a9157a2be456487430b06444618486750d7938966468bc30b0648747be46898cbe474434448e78d561a94327834b0a5d1a2609a865f127e17345e145b5a5161104043868916ce239c5898b6f0b6a4ecc1c28823870e1f9e06a84c11c4916d62be867516ea436c2e883d30d06208c25c87e708e248a4316842d0bde101c2da46898cbe4a2c21786890d0219e43528fbb8bde30ba712c3010c6930be8e88fba8d130d6c945842f0d1212f4945842f150b197c8c3881d150a2dac588cc2f23a12a168888b108d13197c3448b3116562cb48c3881d22811a2632f91870ede12e4952862d05a217bc1cf91d1039a2d72273c22f28d20d742738689261a2a2c5428a351c4a4dc45444e2590d61104221808715d63894575862d0c6a494c920861908e2161c33d8401006207ec20d85caa6e310bc3328687103a1d143f994851506427c106949314994c3634484e7045e0d742178a35143e2a14540821709724c32344c689010e0d74a07822e9c4b11842ce86530caa1934115821c95d716942cf84011c491a26273822f06ba10bc34484bd0af20d6c575948326e25224a4d8c0295d7070ca468aeb29225264a4d923b0e8e2e82a4dc217261952660958747173952460e1812b0e8e2b12575cc6115d6314c10b812b29021cbaa46cb49169e2d142bf862d161217bc2f291cd284552261ad8bfea6e30d6c56a468989ce08bc1ae842f06b61a245938c0317fe2b545fe8661042e1a3c40a91d10e6e1d343f085ef0e5e18bc24e82d1052246a40c583208d135234330868915ce313c10b868f0e9a5222344c6610d121a3c40a874d0fc24dc410b94930e5e127498e8b9aa6e31a3c3bb8c43039a46a424e93708d132b8c3448ae0a91b2d245a28b430cba1a260e691d10bde1a22a45c49d23515226a498ba0a9070d6c5935481a4ee0c82a3dc7eb0dcd139e1ae822f09ce021ca07d4690c81494e9298634a4bf18b492f8634a7c3074c8d4536f8ce20db429e920a9e374d4c3464a7781f618d2539c4cd281e3df250dc22b1e35)) (q (ReplayFast.packedGroup 6 0x171e32985c6957b128c9ae4ab1839a2b9c0ca4a2b85ae28aa552c4a3011e116a542c5870b41295629e93fa945707343308a27a3120e7a50dc53d2365239e144832091071d143d9466b905a19b42fa911709cd190e3da87be87ff448c40e864719450876321893882a7054c10e8abc869b07342b4421d86b6054c10e84d90a5e05dca348a2b150908761ad815306ba136410e852f02c207dc2179471069a2cbc51f8b5f16ce073432e938a869b198426c852f02c2286c57d8aa5144e085c3978a54843b239c0a984d90a5e07dc1ad866b06964ecc10e8b2f147e2d7c5b38b77039a1974a30421d91ce054c26c852f06964ecc1a681f706b60d743359469010e2bcc4418a9b15622a945138a6d042e2c440f081230a7a074c27b8fbf1fe20ffc345821c962329b454d81e10a7a074c75b8fbf068e04da579c35b09b214bc1a593b306ba05845798afb8cc2205c57bc70902564eaa579cc15190e31f45798217176e0db4a498ed90e860b4488b93c92845239e1ad88e702a61364297816103ee2bdc5ba8b2f147e2d7ca388b6715f64a2c5b7914121b620741e9942e95f7196c8774af786ba054c0fb84d90a5e05844738661085e286c90a8c37155e308c53b8afc95cf19847b74a1b98622a6c50d8af295c7122475d4abda83e51bc226802f005a00741e6942c9557023c5724aa982562a3a551c307151f19848c741f782a6143c0fb4a7b8cba2a3a3a3c12b0d7f07243a3466b89b20ff42d28347287507de3358c030cd62aac0fb86bf16c219ac5ac842f14f650d49004a23842e1cba35fc15303ee19ac5118661085e47442f78aa309b61afc2264aa3885e19848e885ef105a45dc419916f154611843164aa3885e13dc0918aa322123df45dd4aa39efa2eba540c04f01e2026a511c66103ee19ac2178a7b18e2480463f41f78cd607dc55549a38b16167235fc4b30c5907de1ad81f70cd6268c32d842f14f630ac32d882d22ee2d4c8848b5c83ef0d6c51181f706ba196c419881f22de164435f4a238cd607dc32d8a81251629ec5118aa2950319ac0fb8a7b287a2aa226ec745270507de33584dd08960f041e681f702a5137633584dd13470d7454044dd82a62af433584dd0cb610bc8e885ef134513761ae943d0cb6205c3e1842f15c6303c217865b23a217bc34787770afe3dc413081cd232e0e7c1b182d109ba07dc230863089bb195c26d84dd28820d620fbc65b106645bc27b812303ee3a52571c65b1066207c8b78ae6957b19ac1ae842f15c62af2575c471245210b2571c65b102a1fdc57185ef0bca18fc9804ae38cb63a743524abd950210bc53d943d18422bac6404a81957a15e457180d115012bae0e694428cd70d6c335493fa2de1f7c18f893f0b312b96184812b271e064a4e4c08f1ca51f9e2c582230b3d19ae0a987e70cd5239e0a987e789b22b94297466ba8e219aa112c58b044a167a335c15309b214bc57288e70afe054c1ae84d928d214bc0bb921515d619842178a850cd629e454f8a6f1452085c41988150fbe1f9c89f845727c119ae0a984d928d214bc0bb8a8511ce15fc1ae921515d610bc3358bf9182e2b5c04782171fb20f4c9c884f703c204dc0e589c88cd7054c26c94690a5e05dc54288e70afe0d7490a8aeb085e19ac57a8c33042e023c7ec83d3272213dc0f08137039227261a38e268cd7136429781610cd5239e0a9835d09b251a42978177242a2bac3308161085e2a9c57d8af711ce12f42bc81c303ba04ac07d818f0c621c1438385ef22de1fdc63748e7983e2a9c3308c7f105a07343f88e910a7a325494588e7191a17bc4e44af7983e2a9c0b08a85186a29dc63f4aeb82c210bca1a8abf15d62bdc515c4bd145615e257bca4316d62cc4a1a8b611066205ca2e81cd0fbe1c240c7819102460a1c27b83d3227d2bae5218b3102c22a1459e8b6114ef023c9ce4a2b94ee077235fd141287a443c10b86bf251628aa50dc817011e1c243cc8a1a95cf50f4887821715ed2b961f99433097213dc0278470950b2a04a1f8446950303049cc4a1b88ba064c49fc3d3024613da335c661102e1c2409593ba868f1364117c05900aa13da0a9c22f14f6054c1a38b49189e0d7457382170e5e2e821e7c36d22650d1e1178a7b06b624fc330835d15d619ac0a9822f22ae10bca37844d079e2b941a3928b27f217bc8e88c5317fe310c54081cd29310d1ea37844d079a0f3c330842f143a17bc50d8679068e4eca50dd1d118a62ffc6268b9d06da46fa49fc1530cd608bc5a2865d22ae10bca37844d079e24fca2d93f8927f054c3358aeb045e51bc5a2865d0d0210bc5a3893f1f76306a49fc65d085e51cc5a74823a2de524a344c6510b9519ae1ad822f14f61a2449f815306ba10bc411928b0cd6286a4d1d46f183524fe1178a7b134608bc55e8689127e19842178b109347054c344822f0cc210bc4d18c3f240231224d1c9a3085e5094a1e8c4a934750f4620493f82a61a24629943d18a11a261178c0302a62d341178b41085e2d0c344928b168e24fc53d8b44927f514c8a0468982a608bc9044685a90a47345aa4153845e29ec4d1822f02a619e49d993f3089a0f341e78347868e19620a9c22f13464a2c34486850cbe24fc5428c97179a054c63b4a858cd2197c734493f991e24fc552468596ce2dd45b7868516251a261178c030d12) (q (ReplayFast.packedGroup 6 0x54444813703be072c0958e7093af01a403282ff04b927461fc859c9397032400f835b02f5266e29e892c92bf04d454749158a02414a46cc15702aa359a43ac30b0d79073e48a81cf13be19a4343881d0e8a23647bf8874909b42cc03841cf80d2019c00f8015039e2134287899b11b204f40998e74909b052448a41cf922a052428788d9003e00544cd813d02661984191884d019202ec035806900ce01947448d011d0216b424189d10cf650ac2e594c126fa272c2bd85ef12be07944eb8e7109f2067c0e789150dc61ff415887f515e5530e7da881ca857161c03580692855530603580690b9152fe1e9849d085951de1fc9058a1370abc84d54358a6e51da9a4c0dd2691505e3309434a6c719849b14f0f80fe3c3a20cc19d0831453e133914e91cf461c419876f22de239c1cf4b139626505a8dfd325061646faa5ec4cd200f197c0969006a97719e435282cf276552e6114909e962714345d093e5162552de2ce87e7137d52d62a88578a96703f491554b183b652a2a0bd21517990e7616b839c905f196c4179416a95f04ac97f4f938c0e3e4aa56c4410a5952ae1619166a9530e0c1c080d4a94f152c2bc54a5819e034430a54a38102021c23754a18106021c299549f8c9e194409044018802382aa4ec0ed013d0fc62c483f10b394a9e06c92a6a937056c0aa8d268807100c70554998186157aa36c5bf0cb1015e02b813ca5ef51b4613428b84c60a2a842d0291cba0a1c842503d9d0e356c81e8d0ca0434bdc2f3501987fa11c2720ce4120420a1480c5497a87a18caa48ce3d20ea39241449014a907021ca41548d8abe14c2a44c263067d521602c859ca06701048195483878200c2a3bc47f0a855106a208abea8e7151429e8c6ca3db02f48f653cd8cc24f32a38c2cf0c3150fea1f8b02a8df19c47b9546d97ea0d945e9545d86d20e6aa2dc327106151667dd8532a7b713442668c3ea44b524c9128f72a497492c9ed54538a7a2faaa26c30b24d9510e08d8658a8832c8c1318b74a87f327c1318bf4a87b02fc0608618a877123431951198cca4462a19c2cd04814f6e5ed8375172527969ed827e938f279429c89c697ab2f541ba8b88a4970db41b48b868d370da419f924b0d3550be08981150cb150b609991a2a85719ec2e5542786160c245c25193a3261a523c3c4df088d10fe2368787087e450a5b8c5d10baa2dc2a12c0bf017a0e42792c57f0bc935be6b78f2502b23ee2a0fc2c10721436e1e990daa81f2c0410b8b7896cf19c41b68b66a80f19bc91a869496cf17cc16b8b66a7ff39fc34b53fd8a8a1476268851ca3db03042b0511d86da20ec8f646279076508a2c2c65d0b090e161c286090d4d12fe2e785f10c4d12c625f84b101a91f063e0911c876f19741db451f8bca1f0428f53f98c4647129fbc6770a721344407938a843b08742cb53eb87da13da91ad2350a0924e649c913ea7c3197410b937f10654f4e29b8e90a6ff1f7c8b783210636048c323937f09ed161610b83090b094f3e0e993c982923c4a773c7bf22fe3b9a9ddc4b908e11cc6398876ea7731cbc5d25247a48e129a9d5c603251618bc36f862c8c4f19748c3882d28b2201c3f8862705062bca921c2a924854e760758621055e47129ccc301098a18ca28ec6770a39443e88787428a3b052428e48138cee0c2440947dba44a0c72321c4d10a3b190c28e426f84de1f6a441c31d110614129c8c4351621161633b858529254c069d993010ab14e3e184813306394e2e3d991689047085c41147fd861219dc3fe5383894646a29bfc3d30b311f3e33785f30f9e15a21e2c3c50d314dde8d0919329254dc632e9186a6bb19749e04af38afe179a489c21715e60a3a324c81710661f0c28e86491225251610b8944a503461c748876f25014cde164917ca57320542bf92b8a0b7467c82d831ca61b1d143775301a2fa126c9d946438c861412257c4af284d4b763e085e4a55b01ac95652a9805e138a1dbc217076d4a468c3876f03a63a44940c5371da24eca90ed0051715486e1ec8c8ca41314e42b452018c6a094421651e98792105a8e7c2c904f147364f6868ca37f04cc96e518f826613ba4f6c59d0b3e10944f64c7398e614ca8c4d21b01fe034c18251858bde14dc53a51798ede4f8a8afc11b0e39450633e86a6a257190c884438d885e0e32889c4930891202616b8808a21f45dc28e50ff83a63a4287dc1d328c143be268853922d131068028c40a0e7160c33a93b8a0cf0fec2d05005861204cc5474fd98182157a7dfd40b1f77124c2234f718a6e159a799d0fb16253b9e09992ec9d2b181c25a862c984707f46114e458a6e1aa235bd1e30d6d38968af86869c1708ac2d24ca3a0da3212648c44108d13236266927a990f14f49934c818926125453a4c7b8b0617c42f34c738926157a637c53d0a722d6a5aac43516a914ee29d85fb086a43fa626c309151d310e1898315006130d67a58327208930c61b186a8985f51342374c2b86c6460a611c2bd04f130860698558983f0dfc3544c1b905a45dc88e4c0f8782111a601c43520e52efe122868c973f205c29e91e896ef14f43378b6f90761a52597c4cb0c922cba342c4350d092d9e99b869696bf15149bf4b5589a21514833851a965f50ac27b4b1189a24ff257dc3fd20b12bce9fb873295cf17cc2f2863f0d2d) (ReplayFast.packedGroup 6 0x23d2528d42f026d2886084816c84ef49a413b49df8a2e36e24ebcdcf0a2e372a4ddce891df6140477849af82b23a22496c19d1e05243e2d6872691f70eec23e841091eb1224607434186220d02475c1bd23e104c6098949b1a15238673781591a050b760f6828305b92376158863e8e7737b46f3873b1bd52306017802d062e0f0a45dc2a905c5224e3c086e090af2a640e98a6a9093012c09e481f81ea07923eec491078e105a3edcccb082200340088b7e8ee31dc460c81cb14e11dc60e981c915411d961e08fba8c7f4d3c9ad44d389a61aca1ffc54b0a5d08761ff863f04390ffe1ff86828de3038c83880708d3b2adc34e8af915b91ade23a84a88d3b1a7455b86b715b21334561813302920c2433b86f1063a2b7c3a185058cf21d3c3d8832d03a2141235bc6b70a1a2b6a378c30906662b4c0a487db1ee51ade561869d0d162adc33083090cee05241998ad303a61adc56f86f106c64f4c35446f1861246748cf46b786da210234ecab71f462b7c56183090d3a2b642868adb029221041ba836d159e0d6c569469d8d3a144456d469d956e2b0c7d18c8715bd19165338645103a1f743a286f126fa2a643b28a970d3a1dc454e8a0106be1ada3b8c2ff0ee218d234ec645103a1d143b28a9726fa2a643ee820d14021a7454e476586661a34528864d0b3e51ac51c46f194ce2a7c898864586be28843b28645153a207c54f92390de2175454c909f152d207e9be83330d1a2a64326859f14722a5c10b85cf20511ade51082171471191634887650eda2a5c17f835f0c6a19143b88a9f0ba21adc54c4771866610ac12f4645944248e454f83330c8a097c91490848edb0bfc84f86350c5e16942478619059a109c12c469d85fe2a6410683330d1a18d43178a510c9a17bc34e8a97084a167234ec66d0cba15f41ad8a5f14720c2c1ba92310e86445c3a786bd0d3a13ec1964765841a28e43308fe114a11bc62e992388d6f4df488a8a9e8c8b4df4199840904ad142610a923089ff0164a4144f984c20a1c72044d58cba4ae21dcd4c313750c662d885ab218108de1dd847d00c601fc0d086ed24aa1e548fe86d9087249340b3809683f303ac95741f580ba49fa0e3c0f900ca06fc95b413182b6056473c41279fc63f7c2808f10814b08347f0405b89464662010c0a50cee23d449681cf0196032402d8021064614dc29f85390d520d8c0a481c71092143c467865f099a07d41c488c106320c443a8880f0eb21e9c8d5915b026204b409383b906820cfc0b681f90d6d07d649681cf183e231c0e9881f10ad071e0a4892d064614dc35483630cee0c2419687510e8a143c9638f7c8043144c052867711ea1a44496814903ea071c4779115103a206c3ee874f0f620c6429b91690c8a00841e983f911ba08dc2ca402191de052488a881b0f62008218cc6a9183e0d8c4608311065907461b18e44804323bc272892d00d601a40338065002a00840e88f5d1a6e3db47b483b306320d7c1d38379845a096218ccf69007616442d283e5049e1e047a786d50841074606580bb00d2019c00a8021046e237499785a511c208a413c85d3112623ac17f89d7273e074404f8e051e5a0a1479542378baa174447588e10c063e320e8c8490cee01ac033806500b64cbc2d288e1049e16b411885071a5e3d947a484d509a600ec071884c838f02940a489df014a0c2447a8513029219dc49681cf222a45d440e881b104a0d8c3a2874f0f621f54354832f0a6e0adc8b4850909a62cbc212856900ce01940e381d125fe056c6998d3708ee16b4a2a41f58292073c06480bb00d2019c03281e5066a3cd47658f131a523cbc09184f50612074c0e381d11ea625dc01d9175220a0adc1bc8cab0ec9049690a8976814b029429b8e74814b23d449681cf003e008473a8539014a1a9460f88bb121e0c5c47d81250a1e46fc48441258a2624a426c8669216614b432c83f3261d02960e79343120239d405d80c903ca01ac03280a50a02357c99881571d6226bc19a40a59cea02ec06481e500d6019c78c84f909fe019468f8f13039e22ec7e5866100b630c48cf87710eda1bc40fa815d025e049405280710d9a477c1198237015a103442640a58cc2019c0fa80651a3e01ac78c805b0152029407182331e221c6c12786b11e160ef418c86bc986323d44968c309f9701ac03480671e1a14047e5481f80d601943b787710eea1e9c40f87d5222a23bc28788cf22b652fc2b751058cd24412859c681220a144c830c1231f6539d61919215125123d690a88f4940b1dfc1f149c7841a096a4d7c01f002a143c09e48f5839e26bc47788f50a7a0c8a4d7d339125a073c035806900ce19844e386770612052483083230a7a143c4d784cd02664c947408e750f4a1af42bd85af0b962812830d0b3138f24a40e7899b0645210633788410d3124b64e3921520c224b41918929039e032405d8067232d24b64e3921520c2073c06480bb00ce24b4494919783ca0cd49e7492d938e485483081cf0a7a19e449680c90176019c0f281d302921a2c7895061839e25dc19186790a7a25f242bd19710ad3b2e03388c7279e22ea4e3cecb138d272e1858340938f073c4e388ef064619e429e88f4938f50ac28983230cf241844e3864f139614ba4e3c1cf0a7a271aa15c50f125242ce0a489df839e032405d8067003e)))) (q (q (ReplayFast.packedGroup 6 0x4f49758d011a0634146708d0f0342061c00243cb80c6021c03b8085010635046cc8d951b2211f41dd81a3055a47ea1bcc8f31f460ccc06180b9004a232c28881e511b6053c45f81d3268107160e28fa3141e021c0428d931b6a0de42f08dba86f307140438db5010635147d186a32172277c4e241c5923a13e40e2837f1c0107161e586910b4e018c06180b9004a021404189d7038a0de41228249029e33e435181dd1a4235046c88d9f1cea0abc67f4d2183da34f46bd8d6d1cea0ad467fc61f1e1d33e667c81ed1af214046904cf9810a34942808d9c93af0de41248927818602044938cef23ea03ac9088cf8924f037406f80db1b5248446ac44d7818602e4040808519da037c06d8d9b241e355a0e2c3cb077611f403180c3010200940428083038a350467684d70d4617246cf82451ad6092401f814f1b223494157936489af02140e280c3004a36740a785011a4907161e5847d038a0de62e48603018a030c05c8017004e0e241ae830506f1071603180c5018602040128085048a0e24124814f054a07146778d6d1a4e0a1c49341c581020714142828319d107160618025029e0cdc05c889f1136490c0e2814503ba347a1e5c0c5018602e40438081010a33dc6cc83cb09ae09146ba937d049200fc0f6828707120a946d38337113e39440e481dd1ac1135e04280871b32020c6a585a700ee36242e482b103e61a8c26b8dd68797021c0408cf70186037c1e58dd50746484227cc5a7123a021c0408077010a020c4fa8a0f0afe275c2f786a30c06284c67f8d4b19ee36642f28dd70fe60694241880709f2362415881f316fe037406f862889f3021c0408085048a092427c92cc99ff283c4eb86a3217227142d3808108fa0eec20887850f121b648e98cff23ce10d46de851719f6363412282491af24d246d54dbd8102020c69f8ce5048a092469e93491a8533fe0438085010635046ce85172335275e04080850b92091412482a5116e275c67f85e11b5f33b46b582891b2133fe67f8daf051235ea4ebc0870102021467b84f91b31247648e8dc5010635240428d97018a02e44eb91751ba61a8c3018dbd14260cec4a5835b06ba25ec18288b705ae36928bac9d722ea52848e0c0c7018615828cec33b1b7945d606280c30cae374c91980831a9202146cb8dbd06b245d24ebc0831a92021c4eb519b8a6227128bac33b1295374e0428d97010e372c6e985e1141d39fe0438081256a271421a8995096e11b26e2c67b0d1a4df46e285a7010635240428d97018a030c00b80271b0e07cc8f3871b23fa39fc6b9822d05020d74135919a9cff02146cb81f3010635240408cf5018a030c14392fd04d60cdc8cd4dc5818600940a78d2f010a365c0408249048a36941528d730506249e0a4889a923b030c05c802522ea47dc8ce8dc5123a0ccc0a78d2f124e357c73f81e4924f009400b81552382344a48ec0c3004a247406180250b9e053c91c89269b8b020467a80871b96371422a846f24fd24760a79239123949fe0618025029e241c91cc1491a5d47de0408cf5010e372c4fa85cf1426283c8fb8dc5085a115425c8994a3ef021c04091f7246b12e423651f78052005c4ca8405086a4b4c4e24e7f8052005c26192f51cfe10b24ebc53113ae27128cecfa3018e031401386190482465e6e985ab1b0d45d60618025029e34bc0a48920a2d302146cb80871b96374c2f08a0f280227ea8b2c4b907ea11c42d2924125494586017802d062d451633084d1086a1ff43fa85e487db0fb4221846ea2630da49ff945c82530c3c094831ca20b0a5c9144f538be63d4a880d14514012dc68808b4c96d30dfc4c54b6596e22d942e98b68a2030f6459e50ed8a5244e2323c64706352a8617a92a48c8b191455050eb8f061dea859c7dd08d1200e23c92aa88cf119c401509583fa13fa842c029082d41ae22992aaa0d304d454f5029951204cc5214c5998a2318c2e78c58a03b18243174ffb9d1e18b27f1c4c50c69181630294b29f9718143174f85a942156228fc4350a3d3dce1858f5d84c60d127a9c67106ea46f2785cc811d753c0e2bf93629df70d948994ef185ae4072765c30b21290f361e6852508993abe299936b0a593a6e2f79306843b085c10e4e998452167a747c49b29553a2619a82569cff142c2024e7980ba017c0318d2e9ceb06840cc8d1e9177038c31188ba83af15940eb4e6f94ea1b7c8be4e458cd214e48b04e41899a19bc34c853d24690126024949c8b2b01447fd426f899e15fc1ec8595086a09ba70cc37506220cfa54ec4d125dd29c670c8a711539045608881150a5d38c625e84689c3b021416494b29c33062c54e4e158316061470a4db9a16a16b48244d0b856e08e21e8c44307a1332e1558c878b5a1f6a618c5ad056e4592597d1f723cd2be6242939495cf0a1c22a869c908703640384697859209fa31bc6370fee17945738639107518de42188150c6e1a5a3abd10d06ca1d5a56fd4a90d5126ce73f89b295b72b6483490eb0b62440256ccad920be16a48354ad98b5a16ac8764ad395a606240c28e3095a738740c58f8495872b0c6fa4ab7956e37a2567ce99030e3aba561ceb1030e3a6a55bce8f030e3a9254ece2d030a3862538c1891f01299e4fa88b7042e23ca453c87d114e0a1c70b4717807e0a2438b934894bf00ac09b48f588c2) (ReplayFast.packedGroup 6 0x3e8c34689810cf60dd4358896a8c4f03140138627048218fe123909e8c4f003c45b84f912f6283c49580850c4e280c2c386890b92172c946894b0bde19f4188836504c6285c8438f3b0a021a6a313c97b010a020c313890706ca252c1ac86550b3d189e106872f11e5003e0408085207100160628017004e0014007892b0c4e280c120863f103e13e44bd890706ca26e44a54907810202146dc8253120d207e06280c3103e26161c4835f1239207e00b8027103e0d74116481f86b63a2231fc00f13ea189c50185cf14260314013824104a20bd412a8a67204a16b48064627818600940a7800f1256021c04080850106169c4c2862705a209441258255103e4a0c27c835912f6252c1b28757216a3d4472a904920460eec0a1863e8c4f003c4fa89850c4e284c32e8081010a26241ae82a51296083480f88f2931324ac0408085116e26244a5813912f60d9416b9075213a094c71e4989916e005c013835b066a08b44c44985818a030c2fb80c3017203144c2898d137a0e241ae8304937b0dfc1788138931b2614509898d16d203140618017004e0e244dcc35d045a3a224c6c081010a093412382a5116e24741bf898994ce3bc44bd491d818a030c48e49858cfa031c061928b0c0617142e48653049618cc2618f84923b04e41c44627810a24ac04084f90eaa25ec50b836d0c4e092c1238907854a524445b46278cba17242f78626903f19449ba46898b920214041835926f61a22007c00f018e031440f8fa30d1a19ec21586190c59207e04282550102094c1528333049a003c05c861b0186077440f887d8a1e4baa40fc017004a04dc061814f103e217c43e885b10aa085c424c1491ce5207e04080831c2e2adc56185ad23ce176c3f787208d7f005c01281370186053c0408083120e21a446681492651003e061808701020094042800f0cf23e8c8da825504a61444287842b08520a9440f884908d64bac45386bf0f2626344a98985120e21a4466862327e1229e04080871d863ba42c988a71bed1e4e040913b0d7d1e4604080851bd6379c1418dec8ecf226c451889711423174452471f9bce164c6f946bf810e020423580850ecd14ee04380830c9e14ca007c0870106003c327853b0a66470229dc00f010e193c04185350cf6144438f860f0a75003e34691b5018e03140408025010a0954129824d054a003c30a850f085610a442492eb0f222484504896b11ca1afc4404791810e0204235808515b61e4489d87679d8a3b4c6fc8ae71dd514ee3b3853b0f23261c2e7898c8a77021c3c88a1513b6282c29d89c08f23173c4fb89cf13de300c4dc476793fe27544fd8a09137a300c4c4471f810e0204215846c8d6318642fd908a86f302140418d7d067634fa002c005123a0de41c785ad13d624844fd86b111ca0d7451188aa8d630314061839304d5135e1ba920a871f03140638619018a009c12080871b12021426b4379818a009c1208087010a0de41c78d8909af135c6c785a913f50e3e06180250b5a24840a78087010a27ec0a48d391a490de61bc85ad1242030c0438025010a053c0a48d251a6211f41dd8b2f08210de601280c3018a009c1208379029e348a1bcc0c5004e09040438d8908fa020467580831a7e02146be8063018e030c03b8109034214046c686a31b060acc19d83790ab214540b891e30dd2037406f8d7f071e362a1bcc5710ae6362c6aa80df030e4772135d28d018a009c12080c7010a1864135837909ae16b44908a0906ea250226bcd7d0bc2363a1bccd950bc2370a135c0c5004e09040438dbf1a62362456c83271241003e06380c520dd0016002800f02df031406185f68117143c202400f800a169c48e8063010e020403b808501060de494686b109ae1d9c38f8d1d19c6349469a8d310a2e0acc24183bb13ae34cc007843908aa1094696400f8566145c19d87930f221e5493191e30dda4c640b7808b001e09aa4ebc06301be47ea38fd28d0d62169c0408025010a020c2808cfb1a9e367419d82b313ae1e148fe86f70e3e431c6bc818924de34624ebc08711f6375a358c4d71a5614046e044d78a220f2e063949886f30de40028a1712560f2c4bd836d12564a340a48d2a86f3001450b892b038a13e44bd41c586da36c2002c5a7123a07143aa8379000a283c26b84f986be0d6c09c44d793ea25ec26b835d1296018c043808100ee0214041892b06124a341b28cf31b7e351c6958d9508fa0eec084826908221e143588041007e24e226bc97b1426031405c8017004e0c1445b822d14ce0b5c6b640059f4600141e5c35b1c0100169d98fa30eaa169c06280c3017202040128017004e053c26b835d03ba04dc182822d124e0f2c0028e3d1c5e2152002c9270796021c04182b3000a352c68e81a709f1001649383cb0566021c04081a309f233dc6d39271000913e6493806300ee11f41dd91fa89af030c012814f0a6e169c0438077010a020c27c8249049e275c4ef8d411b32365426b8d7d1ad6068c23e81eb056e2dfa4efc0870102020c4ef8cf31b7e351c6958d831ae20eec084863f856207cc01f863e93bf021c041833b1a7e352c68e847d07760c9c61849d791fe143c993893689f3030c012814f0b4e020c49383cb09f2368c6a18d270676052447f44f98b4e249c1e580c3004a053c05c8081002e020c288850f03ca)) (q (ReplayFast.packedGroup 6 0x5c012813710b614ec433837910c6030c01280850106053c42f838f06120c743a1874b0e9e1eb4194836306da0d644488657276652840b2887325da21ba194c0870656175c070815906523a0c74082b108fa1c9a2ebc08701023ac46f292a71d650cae33a832b065a16b499d453b81860094199814f1d0d0de619b80c5018600940a78389071e0cec1bc438f810a3a9c0ac8e7686f33ab40ac8e7c84d74be474642379c4e3de40c48ea2838b07240958ea282cb031c06192d30a1a15620b1c47d1c5502960e68a26811b058c0b291da80ef06247144005800a01dc04680a504a2427a052c5871d3207141ad80a5213e090c1bc41c58b0e071474c8138838b161c06280c307123a64052c0c501720c1484f8755049e1ac4495897b038a285a046c077000a03140408085004e0904046823709f2029448e826b0a76093c1c788510bae17dc143889b113a189c44f45f79ae616b46b445d79b2e16b46be438f923a02144a0892112d627ec455826306ca3652135c237014a24740028077011a031c0628619071e09ac8b440a5800a01dc27c808d010a020c2eb80a506b2194432a8f1a8baf001405c80c5046e01dc27c808d004e09040618081004a005c04183910a76093c09b81dd0bae25ac440890d039234122ebc081010a020c42885f70b5a365c6b985d71a2517de0408085010635f46b48d070baf0a1c48688548a77001403b808d018a009c1208fa3140636042d68db2846f001403b808d018e0314061835f1d320bd4326861306ba0e24353838f11ae25aa046c25104aa0b4427c859f0caa1934046868d018a030c1c48027048224ac4bd894b14060d946dc408d818a030c042808306b20d8c1c88fa312f623cc330913280ef001406280c3011a08dc31f80770a760dfc2fb453b8c7e0d741b180c501860e4434d80c5004e09040408085125623cc45b8a030cea0c24744820d04a6524c3a1874f065616b47c38e5682df387c5614077800a003c04682370c7e05bc1bf853b066e031401382410186021c03b8025010a020c0a789270e5222ac40f85d71b4a369c6c88d431afe349c23e82b103e606845bf45d79cf200142c8808700ee021404182d3050a0b5c3448d411b3234942eb81a108fa51ea40fc087010201dc042808319da33dc67a8ce519de33ac67181f308fa068499147298102207c394885199ea16b4675481f9b4a16b46bf47299cf2031c062808700ee021404186890b5216b46be8d891a7e348c6c78285055211f40d086130c364712344ce79010e02140418dcb1b2e35246c38d2f056207cc14281a1021222b492692430e5210dc8f181708c7f031406189848a7703140138237048202341b18005010202140b7837f120a232c4b583090cea003c12c889f041a0c6c3a1874f065616b46cb8cf5050a36920b7c16f011908de0468005018a030c11b8379001e18fc2fb891d06fe25ec44f8fa3048a099a1bcc0c501864cb433e85f6846f00142c3808d06c603140618395072219f42e285cb0c06003c11b824d1f4623cc5098269916e198487c4237800a023406280c3072a0e442c3867d0b8a180c00783630d6208da133c081010a36bc1338ce9050633ba133c285050e35b211bc081010a24ac4798a13116e0b5c6c88cef050e3b62046c005010e020403b8085010613e429d837910a224ac507897b014a1a24946894b103e0d946a38d9519e636fc6d18d2b04ce098c13480dd08fa0eec0d08109046e1ba48ed843523c602340b64689810202141ae8689116e427c1228d9319e20a146d040a5800a25ec49580c5010a009c0418a03048223fc313894b06b223cc32a80a50b3d189e40f83650b5a360a1bcc0050a7613e406380c5004e189c358824112d60e3c9d9917d0c2618d443c8935103e16b41bc8d8290f315c406380c3010a020c1ac86571f09189e002853b0c4e23a435893b30a6e45f427c80c7018a009c12086130c6a12742b888e511f221e48dc88ff995216b465348f98ae212743b480810106243447c931d039a329247cc085010624ec1ac8aa311b523964ea88e51102198498e48e9800a14ec06380c50d6218641c7862f11ad0e3e06280c70c32009c120838f232d235e06280c70c3227fc504892113f617cc1b68dc28c4f001429d83370c4e207c358826b84d60e3c4fd481f810a020c6cb919d1a910e3e2d6838e8d63161c33d85cb177e427a313d17d27663e8c33c84f9018e031406180b9010e020401280170c4e091499686130c6a3c9c4f6859b2946143c09e92eb0d7e345467084551a21189e062802704b2427c120453b8c4e14ec34dc6b11f4514ee34d881f251a021c042808311f20da447f8907062219c44988253048e248c346928311d219ec29d826311ae23947cb8ccd0b061462498c081010a5242491c67106d208341299377244a140485a49078102021449182631c9241d4144901504a641f247fc69b103e23fc007889a91ff23e41b4928d001e225c47f92d327ca228247fd1c1114605242a28f6291f324c447c800f117123e61b28a1101020214131910d1c9241d43ad828922de524c47c481f8d36207c47f80c5004e1ac47d1868d129e19ec1b682411b72250234dc81f09f21a6c49a481f810a020c1ac86510caa1a34129859e8d3713e4482800f12e2227c131869b0d63094c21485a48d3725c406380c5010a) (q (ReplayFast.packedGroup 6 0x91c6fe472d84fe0d7413c45d985060b7a2e6c5a90e3e42842e685d884db0ad4136872d0bfd0f3624983cc913702a4254488780fa4cca2fecdeb2112378a11ac0eb05722be20e3c0051bf9045e05385ab23ce1c843b581c70bc237dc08b9156838f0d8c30f85ab000a0aac11a85fd08f6121c3488df91bf606fc443800703e637ac16381c719c201c4369873f243e0e42443c61f0b560aac65692bf0e421fbc8d885da85330a646f547938b561f2c3c94117832e045c24e889b066237940cc819f110d226e248806b0b5642dc6f581f323ce42b48ef82830d9a379ca2f84611be6192c670825384a637ba08bcdf9048e37d48ab889b022e37c244dc1ab0346221e6fd85291bc5045e0cb81171bc606848f88de0822f14a46fd81a9022e378229fcdf90b4e0aac3e586e308ee11ec23c8df51bfe37ec2ba8de502b237840de853e8f97000c00588868aeb06cc24b806b1bfa00142ba87cb01a91ffe03f84750dc51f2e07a8ce10b8237a42d381b30f9637c429f8de108360c9c6f98d0b23ae192a3e5c4970e831a8c97345759bfa17046f482ab0b4e0b243068deb00fa07cc8f38b7f0e421e8c0d984970abe158c2ba8df90c4611d42568df7089e517a29fc14f262a04642de43b1829e3782138c6910abd091e1d8909b0b520abc31080eb08ee018c656824708221e248fc87ed0f961e7c2ec85db04e218042559371105a20fc3f88eef0dce0dc42a091ae848f003431082af01d616a423b8063195a091c3cf87ff0dce12ac300853f0cde0dc490542478022002431082af01d60ec416f82810b52485c90c8071257e33846f482471bce0a0c3928dea876316a4157862101d611dc39e87390e8247e43bc87a3214218040fc84ab07620eec29e844f1bee3eec6fd48919bda0abc0758af91bd2224444bc2451bdd22466f68dfd0b5218840758de7007201c436987ed110348542ed487d88ee12146fc8dff02a21a8c98784c1054121e684c8de290e703547c9943b240521be5388e9290d3184412f4867a4964bda431cb8d06ea2f6242fc85f143e04cc50c485f825604b455c485b8b8212641669389082d2156072931b0d6d214601782070b3e101241dc3b32141207e2a792028d6f114435b479385721b8a3c8ca83026628f23b3c133025a29123abc4cf13fa146a394d3710fa11b061b4836d17091a762b880fd075206cc0f2469b823a05ea344cba717ca0d94603463fa3260c82313c1d326ae15a22fbc12b27dd178e2c192f08baf0c441b2926c8b6f128c2b74519810e021404183590cae14ca19ec2d70ead099e267812d09d5071600b802703890016133881d222a0012133c6c10009003e4d991a0800b003c0028267067a27121c7d2d325bd0cf6969851284cf00144468005001e278c0e580c30172077c1338025002e020c479813702563a2a133c9e30396030c05c81df04ce14540638025002e145c47981370256156475b4267810e0204012801701063e2409b92c8838b0bd4116413f886a4b7428d40c5818e030c04380832919001600280c70052105c9be850f018a003c0e280c30172079400b8025027a020c975813f04ce0c2c46d885b039a385c19e8e8a84cf23149f28936838b232c4ac91bf126904fe9758a8f27be234a062c0050cf6003c0148025027e14540e280c50b6e143c2718659060e099c9758a8e84cf236c42d88d3117e14e497041c5827e1454007850f06ba1d9a09fc00f038a099c1ae80c30172021c0408025002e020c44b88a3113e229445692d303c604fc42a88a1039a04d470b8eb30bc23a82133c1c5000a003c0438081083e143c20d846b04ce0d7444b889f114a228434e8855157a22ba133c50f25d6180c9d388b9113e229445081d323450716002800f018602e40438081004a005c0138281018a16dc20f850f0836079409e846b25d6167411688a70f26261c4a98869119a085c0e240c58502003c00280c5018602e40f18519060a0a040618025002e009c2878423083604fc0a792eb20b208b41338791071e14ee14382851d7d146620f862c801f14440078faf001e175c30185ef25ea26545078a17018e030c043866f0a3227142b0843509a2151466b912e8a33021c04192d30a6226b429b865f16dd0de617a862e864b180c7d742698cba4742007c5d7000a030c012814f09f2283c50980c7018a003c50b86150be614ea007c97b125619dc50980c50172021c33e92b5138a134400786a70b8209a41b2894b06ba22dc18282d71cfe30d2134ca1312f6031405c8087010a020c13488b7060a0b5c7a290751f36429c8218ccf064a178c28c426986ba252c1bc88f2801f25ec495836311e6198413491331e060b4400789f484d309a447945d7800a031c842453b942e24ac06280c312f60e441b6942319a620ea22fc0350bba210c3f786d486f3198404080852266407c168820d05490ca6047845e800b0014194806d09f2005c01281370186053c05c833503ba40f2195cfe702b23d42194c4f90652030c012814f0172005c041813703ba01b4195815702b63bfa195c8e11d150ca627c80c30172077443e8017004a04dc043808101060ca40b792c90186020401280830656053c9748149117d0cae29d80c301020094041832b0a1e053c4ac92e90a024c9c482432b818a020401381c91bca036401a87630b4e16b41208ea48653) (ReplayFast.packedGroup 6 0x37d424a8df70776126c6fd80ad016a040c0168019003e00942d384110f0a1bdc17b833718864c6408d811f1bc50bde058860b054e00ac030827f1bd60acc1c98df0816302b4153801f004a00ac03080d5016209fc6f582a91bda0bdc23088f885ef0c0430940b1804a0a9c00f80ad005a00640158c43016209e6120811b8b7251b2058c02d004a007c00c8c43015a0a9c01580610236138408f8de1048217046fa80af0a0249146fd40af86ba1c941ac40ad9bd20adc1588df11bd60d246f482ab1bda018401282a7015a0adc6f8801f01aa0ac46f5802b0e460bdc1c440ad9bd20adc6f882a700c202b41c982b91bfe12546fb84991bea0eec24d8dfb056237ac15b8df1016a040c19b83551bc64c6437c91f9117d02b615c8dff092a37dc24c8df50776126c6fd801f101637e41588deb055637b415b8df1016a02c405780ad054e040c015869104f209fc149833706aa379c6f181eb0a2e4c6437c86ff0d661f3401c854719c215943e4480b857237fc030848f11ad1f6e0cf88fe8a8316ac15c92bf0e421e8c3b585408f27239406a8ce10dd303ec4a946e38b4e17044058df48bff0b0c91542b59bd601f414191c480c31f6c6fc82b508f237ec03085ff19c10ad615a8ce100c3018445142b590f2379415a807b1bc606d449042b58fb637e449b86e9056a37a40cb87930dc521e63ed8df9126e1ba415a8de9032e21e40d681b119c2378c6f8807b056e1b8a49bc0e501d226323e4c8d31bc91ba60308df50dd2108c67046e98dd20ad46f48793856e24dc6f846e98b4e01846fa8197083637cc01d81f500fe1e4a030c2b51bd2253c6f081bb1be20adc3ed8df9035e3794074896b19c211dc39385b11bfe1f6c6fc894f1bc206bc6f280e908ee06d46f1807b032e0ad46f48061037637c415b87d70f3606f46fd856512d63384253844f11fe186c37487c901a2033c2d386170d22151c28a85171bee07d40b5803b1be525ae3ed8df908ee253c6f081b51bc601ec0cb82b51bd201840d78de501d206ec6f882b70dce47e44b5494f8fb637e423b82b51bd201840cb894f1bca03a42808dfb037e06e46f88de3056e01ec37391f902b233844b5c4291bfa4b546f9494f83661f8a3edc7db085633823edcdfd0fb603846f281af1bc206cc4a78dfa8fb725ac15a8de9032e107c6fa85ad0fb60adc4c48df0937349a413f496b8bfe37ec241893a8bff06f40d985fe8f271f746fb42b5832e0ad46f288d3035a06cc0d88ce11bc637ec6f8807b1bde09241228ded1bce038c15680390f2626e215ac2b512d526e66fc841f1bea120c0fa42b582b237846f782451bce00e40da8de300f609246f681bb1be20ab40de8dfb056a37fc0708197137249f46f584090dd6169c6fa84830d6926e6655873c9367039c071898d9bca234c6704989837606fc3f18de0930f106c6fa498581ca1e4e23c81f4856b26046fe8197056a37a415c85ab0f2637840ac8de5035a06cc0d88de31bf637c403d8327144a03946fc894f8a0224ee20f8df48f270ae40cb81af1bca03843c942b580ba01b40cb894f056a24dc6f08df1036a06bc6f18de500f603843eb8def0e7224ea4c0c48508f637d44b8c41f1bf1253e4a781b11bca05644b5c8a719c1253e4538ce1129e01ec6f181ad12a705646f2494f99c237c415d819702b237bc6f28249048a06cc6f68de71bf6038c01c848703e9252e6f68941849237ba49dc2491bda0e5c30f82e2926f06c449b42b581a202f40648ce1056a0aec6f58df1210624de0dd85ff9242379208bc06b000a035485b82cb058237ac6f48ded00fa07cc2ff80e3022e4c8a2a0c2b908e6125c24584910c0237ec6fc8df701ca1ffc2a084aa926b03940fa49318932105a493c0fb1f3917366f983b30b99248e125889d1bd9234e43c88a7849a37ba43cc8791147108c6fa487991a637ec2148df310f237a46fe800501ea01942d683b3090610443c491f923a61e7c8f38deb0592229c6f081af1f3a52cc24a8df91bee228c6f688c581d6188c35b48a791a61f8a43ccdfd0856108c6fc88a71be917fe00285ad0b5637d495d8dfe820b0b146f5807d057e37b41668dff00be0a9c06980cf01d611ec31086ed24aa1dac37b85ff0c02178434886931bee37ec2b085150a52378c082833b02e11c7e31093ec88c301f42e08df500c637f406b80c1017a02fc05c846119c203e407a88e51bf237946f684770c460aa414188c5238911860f6820d0b8237d46fe85a701ae030401c80710ec61b3436786d31bee21e438a873f1bda0aa4141821f05be1c7c31183c11bf21184223487981fe37e443c847708f637d42e08dfe90f303ec6f280d7017a01f443c82b51bfe16e42df890d124305646f0490d829e0464a21487980ba05643eb8de1033221e21d0c3a1250d241e0ac83b0920b14041d848ff88f249e247ccdef048a379a474c2531bcd239603280f701a923860ce82ad0fad15d603e82b30dcd02ae05580b308ee11d423c847b1bea37dc6fd8dff010e1f7474785751bd9236e8eb823891af0aac1588ded254637aa1e1c3c32155234e07a8ac0918b065c0cd81991bc2423c6f148bf882222e62d68dfc915f06a40d288791bc122b601c88ab81ca01c2453c4291be60ecc6ff82470c3a37b412885cc914b37b4451c2551bdd228607586230955227e2d692be913b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126c2228dfa840737b431189b3093212446ff8df7048207ec1018de721ce37aa13cc05d00fe0abc239871f03ea44ec01983bf228d093620d8df30fba00ec6fb8dfd128237b431188548477477c3c1931f0022428211ac49d136614fa0b8cce1023f03846f289b31bda24dc6fc80611bde046e1d69210815b03fc2ff40a7805a029c6fa81711bc602b4239848308fa0afc6fd40ad823637a43918dfb014e37d403080ad126e26cc1bb8df91bda034c2b8876b05860af42ac8dff1bd616c411d907f04f102b60538df50b76378408d8de90e4637ec0b88de3003e0094056819b034e37946f888d30ae617146708dff023e1b946fc82351bda459c1d286fc823f15cc05f80d325ce0e049d440ad86f6046c6f4811f1be2029c6fa88b9023637a40b88de30b76378402f80ad0056221c5bf8deb03d60d5484090891bce45441408395238e37b208fc0a71bea16ec6f0811b1bd20c9c08f83931bfe093445c80ad023628946f44393823637a40538df5015a16c4512837b8e4637ec0b88de3005a01fc6fb8239892608e208fc7231bf605c46f1802d01a6047c03f82bf9bee08e6294844c823f046c6f485bb1bc2017c05686e72432047c6ff82c9223637aa08fc0a71bea02b42d8823882371c8c6fd811b058a37ac1668dff00fa02b415f8ded136616ec6f0805f059637c40d386ed0f2a09e491b92d901a6018408f8de5072e069c2b0869102920dea13cc1711bc6029c6fa85150a5220846fb411f82360b146f5807d015a0afc6f689b30b76378402f82cb1be2069c3768795059a37fc06987231bf605c46f180a71bea15cc1c991391bee1454410411b82e2378c08f811d005609e408d871b19c2029c6fa8941112109e613c8dfe8e37029c4918df48b8b126c3a04393892643b208dc7231bf616ec6f0801f004a01846fc848d02350dde00f802500c2035c49b80d5091a37e2126c1711bc600b4015807d00fe37ac1268df685ef14046fa424d892a09fc0bc844c82e3029c6fa85bb1bc21f8c17b8df1004a1e4c00f8377049a16ec0b0949f014e37d40b8847d1bee21f42e541718b8a37fc17b8df10d4600943c98ded0e36007c03089b30f9203542dd8de1034201ec02f80ad0206495437b8393066e05c428a91ec85ef1e4c6f6824d1bd216ec6f0832705ed1e4e2e28dff0b76378400f802500c20b0c3c987c98b8a37fc2dd8de1014e1f246fa43778b8a37fc2dd8de1014e37d41bb87c989361f8a391c0a71bea11162dd85011bc10dde0538df50b76378403085c51bfe37b438d8377049a37a41938df10fc6009400f844501a90dde6f682f71be217146ff85bb1bc2029c6fa801f004a14046fd844502a10bde38d89b300561c8c45f837705ee37aa391c0a71bea16ec6f0801f004a0184453471b936617146ff824d1bd216ec6f081a1014e37d40568103005a034c16782c91be237ac193833b0f9222fc0b8847d0a2a11346fb45c5849a37a42dd8de10342029c6fa80ad0b6212142e2871b1bda26cc3918327101637c238dc5c501a6029c6fa824d1bd216ec6f081a10206018415e82c11bd637c419d83270a0220643918dfb0e3624dc37b8df919a205c22e2c5c50b7637840a48723814e37d424285bb1bc20684056807b049a37a42d88a248b8b029c6fa85bb1bc2007c012806101ae24dc06a8df9091a1f8a126c02b0b8a09344d98ded0d6b0afc120424d8b8a1c8c2dd8de1034201ec0538df5015a235c6ff8def049a37f467085a90d69235e2e2802b28651c8e0538df500561214a198dfe88331a8c8f64377814e37d42dd8de100f6068405685011bf6017c91b92d908321c8c1bb48bf814e37d42dd8de100f6068405685011bf6017c91b92d90676455420c8723872a4b8c6f245c582c2029c6fa85bb1bc2007c01280610b8a0b3439188a788e611dc08dc11b01a91c8e2dd80a702c2171416687230b4e16ec6f081a100f6029c6fa80ad1bde093435a8ce08b8b527c56285c50ca60482405c2c1058e37b46f589b3110d1f364538de88ed716ec6f0801f004a018436f80ff1be24a541938de8814f16ec6f081490b76378402f80ad014e11cc24b8491091612646fd8df71bf237fc0d4807f126e1bb43d1841b1be637f430e86b684e310840038232814f16ec6f0802d00c2235c6f888bf014e02cc0d4819b034237ec6f28de311a6047408f8ce1101637a420b82710b7a0cc408bc1171bfd09c63e68ded015a00b403084170b4e16f411c8dff0e4218843d1876b095618042b18270917f235c6f885bb1bc202b4016801f004a108c20b8ce10b4e056420d841f1bca37cc6fc8dfd23aa00ec49b80ab117d235e2dd8de1015a00b400f81a7082e169c2118ce102b2106c20f8de51be637e46fe80ab007624dc3e688bf914637b46f486230b8207d4319892491471f2c51247cd8b76378402f80ad005a228c15f82c1057a37a46f88deb034e01f43e686e7126e25c2451c5bb1bc2007c01280610f25202e2dd8de1005a06a40cd81a11bf637946f182a3023a202a43cc9411bd1202e23084168f9b4864924823a8f931be490c81f30f0b0c9c1194117822e37f2391c01f004a018406b893701aa123c6fc45c38b5637f22ddc06123e111862dd85c30cb10bde19b827e823737e419880f9016337940ac8ce0815b02b40588dff055e252a058c0ad054e00ac12080b10932) (ReplayFast.packedGroup 6 0x2e1298ce10b7637846f78023017e01840ac8de507460e2407d8331034206a46f18dfb06a64a1c00581051bfd002e01183310b7637840d48dfb0342378c1298ce1049a0a8c23040078b7637840038de703d6003436691df046637bc001802301ae094c670805d02b205146f287d70746002a006c0071bce094c67080390159001e2dd8de1004602ec1298ce1014e05646f28331001a1b341018df3000e4864059807d00fe37ac84a8df68167094c670802301ae01740a386e6800f008c2dd8de104a633840ac8de5066200343668cc104a6338400388aa801b000c1298ce10b7637846f781591bca0e8c01180d700ba477c00587d7028a446c14c400b80fa01ec2fe40038b763784011825319c2000c3748dec8007008c06b825319c201742dd8de11be2069c00186e724321f5c366800b1bd20c9c138400b8b7637846f881a704a6338402e802301ae000c3eb86cd001a37cc00580330072379c0fd8023017e02ec05c825319c2029c12085a70062520c1df8df7107237d2005c5bb1bc237c40d3825319c2017401180d700061f5c36680b2800737c42dd8de1004602ec053807d00fe002c6f58df70006379c0fe84ff1be6003436691df0f0a225c6f4400d8046094c67080a700c2080c198811a80070b44129820d04b2008c05b8de5066203f41298ce100fa37ac006800305a2035c20485a71bfa188c03886cd0da61e0c3bc873f0fda1b8c17185db1bfe18cc3008fa9124902de1298ce10b762482059c25319c202b601180d700e1008e0118df5015a02cc24b88af1bf502ce0118df504a6338405685bb1bc2069c6f880b300c206846f1808300d606a46fd8151022d02b611a8deb010a02cc0118df500d602b405b8de90556094c67089b300ba01840e386e700fe37dc24880d5059237fc12385a70f95091e05b8de90b860bea11ac0b3015a02dc6f482ab04a633844d9805d00fa1b9c0e3c25319c2071c6fc9217040637cc0118986840700ec45541c7804624ea059c0231bea25c41298ce10166008c6fa80ad016e37a423a8df7046a1f72011c0a700c2071c059814f004505160538061028a0ec20e3c25319c202b44d980b71bd20aac0e34147814e01840a383b0804702b405b8de90556094c67089b31bc237bc01185a70e4e120c6fd80b104061a746fc40239bc202b405b8de9055626cc0118dff0b62121417d81491449008e6f082031bf202b405b8de90556094c67082d100c237f42d682fb107220dc6fb8dfb0162008c6f591e723be1b3432584251be5008e70e932100464a947dd4203815a02dc6f482ab04a633844d98477038f22e4393417180ba1b9c0fa9219000e3302082c8911be902de0b882cd1bfe02b405b8df9059637c41298ce1014e018444e8df5049a169c0a78de1034e041205bc171058a37ac1668dff015a26cc1298ce11bfa187c44b8de7016e09b42f0873d1bee485c47a864b1be505c6034806102e237e48f58df7038e080c6fa41c782e237e403480610916071a101c1711bf201a403082031bf612340e3c1c701a9080e0b88df900d237f4056825319c2018400280d5091e37fc2d482af115e20e20b8c069015a0b440308dfd000a03540b882031bea091c15e417184a633846fe80ad1366029c03082b91bea170424b84911bfe37ec6fb823d029e05c413c42b98b4e11cc1298ce1015a188c4d98061048e37fc24d84951bf637dc944878923f21cfc3cf88a11056158c6f281e5072a22ec1728deb05021c92136c2a90bb108ee2f0826c82e306a46f0411f80762152056cded015a37f208dc9071bc902b643c80ad000a01842d585ad1bfe37d416192ac815b094c67080ad00ce01a40358de1023e37a46fa811b123e0c9c6f88def049e379c01c80710d9a08ec0b88dfe823737bc056811b00d601a42e48df500ce37840b8c3a10fc5046e1298ce100d237a40358df5023e029c0308df1056e1c9c23b89071bde37e408d8de4815b02b46ff800504a6338403082e11bd20ae416e80d502e20b046f885bb1bc2069c193898111450b86170800504a633840309295082a37d41218de7023e0dda170c2e110f10dde1298ce10072029c03087631bee124c4828dfa85c302b46ff825319c2018415c82dd253e37ac0b891e723be1b341708df5090a1c9a170c25319c201c401d82e11be50b7615c800504a6338403080d308e60b743938df51022125c2488df91bf637dc30e87ff0a8206940d581f31bc637c46f5835522a207ac6f342dd84a605c2056c00504a6338403080ad058637e406a893708e6126424a849b1bea37dc6fd928900fe1e248fc91d30ec600e46f382431bd248148f382991be1094e45282531bfa0b746ff800500ca0ddc6fc80f900c20dec24580d51bce1f346fe861f054e26cc4698de50b5607ac95f90ad24320a0c39e8deb10520b1c6f842dd9bfa001403283771bf203e4030837b091603544d982d111a6379405382cd05920b3c6f48deb1be20e5c1298de70e760b748a7832707610dee1bb8df901f237f400288d31bca01940308df506f60e046ff848f01aa0b3416482cf1bd237ac6f891e724321cf493e88e8870337d41bb8df91bfa187c12984270b990dee07c8dfd000a019403085ad0b5237a46ff82cd24550dde3e680a700c20ec415589b31bfa234c6f2819b084637d423b8c86857f11dc96742bd9bfe)) (q (ReplayFast.packedGroup 6 0x8344ad853704b24db431593510d55199688a881d0f4e1d142ea89710b4a083448388c68bab00840668973016225f487a896700d601942618511085a25dc2e8896327aa27b4316897112a2194c2bd930f0bde1eac4b687f70bca10d44ad854b0a59033606685d392ee04962888020819b20bc4b380b112fa19f4066806b00d201942e4932d0b9617bc4b1857b0cd2448c99f86fe819b01ac03485d5265a258a058c125016214444bb86650d0e206c88b8695016214444bb85d312ce02c430d8691019a032c30a94c08ba7186c34880cd0196019c2d385f50ba6185c4c085011eed260603590f692e30f4c1fc915b12a91a569fd86950bde53044b3496b898601ac032850b12aa13344638133085a0f4c27640b192e6049428884c300d601944bb850b085a02c44aa4125839e14f4191812492a7197479c42778cb20d5c13b480f858e203a4a7c8eb23e64eca135c453100908de11b826a9297252c0c481871d69252e00181851c6d250604193ca846f08dc0c581851c25237663788dd16a124ee1318b3a87c7115c02083b3057e43ac1f146378be618da49bc9371e220374701493781ce036c703492d89a22fea491c6591243138426f8030923f2f3c612836517e5188623d862109550e9607d83a50609241e5778e96920b131c31841a789ea04ea0d0c9050342066c0d38f82920b24140cc81a31e2924164968efe91ff01c40da8037000523e624a844691d301ec9334353836e0d4c34d48e58556038c8a986f08c97038c838864a91bb15145b148d782a614aa469c19f03523c8245fc217133114ee29d80028dbb1a9c74786a88d9b1b7436648bb81c2036471948b9897a22be31a846d01e22292453c65d0d1d2296236805308d115c60b3857091470c2c910489d913a2a249f28a42913f030406881dc913b142c52186610d1e22741af8a6f06ba1ddc1cd8a6106ca296244ec35f107720ec5374897841a2662449d2db25d9210e6268b868e2704cc42146bba30e07463e8876f03a607448cf42258d5a1c4c10f41d183a215a2079c22905ea169431782250c6a03cc35d489183620e02443c36923151d9e3b38a8b02562d3a43ec167221e442a43ccb05148e04d45c048698442089c0184855825604b458e4843a66a4bb2420d029025a04ac5a6483b83a62a7a1a0c365068120e675c88d91e4120de15b82b320751dae3b58c1503922a6a410cc89275e2aca18ed427063920660c2945c863f4b6c18f481186d2272a407c6510cae26e2405c119244d140e26885450a051ffea398c788ddb03f437644e78cde139a0fcc47b03f11f2e3e5875488cf11f478f400b81fe002a0dac0351085060e0da818281e703cc23347fd8cbe4c123f1c47b27391f3633087fc8f9743d49d547c98aaa2b2a3e0c86904b9196e32d866116b11e5602a91a68f270aac44f479181ba49aa3c2c4b70ef30fd4234476b8396074c53646e98dd228fc28794bd16911c9629e87248ec714e496887bd0fa246ca181c3031fc5135e29e84d68e4f052439347418aa6480a122c67b213e0914996473f82c214ca39dc1b324ad1c9e1ba831110811c960e6800e8e47074c2b4471f8622460a38dc16725411bfe87486828ddb123c00646eb8cba09c2374cb750cb63cca371c0f1087d026604c843e8b8b19748c545978b2e49dc2e246dd8dba32642fd8c9c8dbb17cc2fa8c968d9b326c65085f1193d0cae1958db08523023c88f82908d770a941ae86968d3b130c28946019ff618d22ffc0fb03c917f68b083c88bb3052419745cd8396052416e45c586160c7a2e1d481140117067e28f2f02b236022ddc2cb048116c60f988dc8ae310d43e085e48a8304ac626453f8622203a27fc4770951121602083e11126024a23fc661102a1a3c3f0874d0c8e165a15ec06305791186351849b28e11116095813314c51056129858f22da006c09b43bf8cfa153c30586a487730fd42d2418182f606040dc852c87631e44096812b168d0e8607780a0872719f4354438199b21aa21bdcfb71c520a1c7e04377856e24d219fc47f21bd058e03f8162866302e406181e285f3098c63d42f78bce4b1419f417d822205f2170c111035a05f216ec12b02ba4c347be42c5a8e6322a15ec83b090a1aea15cc04101b6061c86a816c856b0bb480e42a3a96e1f9c45489bf1c150a6617c863484f3161c83342718392462a129c02d003a04da126c12d026628e2123c247025a04cc5204247950e04ac5a54235846629f40958b40846704b40998a36838f2c0457a84a315b90546043849322c5051e559812b16f105167ac8edf02ae36da08dc53d18d1045e65792c0820b0ac444340b7861252ba059c2631c3102c61e983b8815b109427b40ab837e157a053c46f00c303cc04d402388f206ac3eb400d859e4722004c47901be114c28b816d0dfe478c3ca86dd08720024049400b858618ac182400781d245aa001c5bb1bc2094c67089530006008c07d8ded055a37c41578dff0b7637840038df50a0217146fd400780060aa46f582af1bfe0aac3758de88007008c05d8003000e02ac19840078b76378412980b0800716ec6f0800d1bf60bdc0068003000e37a400580230b7637841298ce102b2379407d8ded1bde0e8ca1282451bce0cc406b805d066a29d46fe86eb0c460ad2006c0030b7637841298ce102b237946f783a325c5) (q (ReplayFast.packedGroup 6 0x236469b4ab7926a07d406c8e5a95472a8c2d585ad21852a8e82685a920ad2a6e05f80cf03bd0a4e1498c22952f3c049794037806e00d40014a718a02430a536d1f311d61aa2534cc8b03962ad2264c149177502dea5280b681fb03f42644a678586184a4fed0c320ae16b4869498790e618d240cc4bd013215e2408c02d02f5168e408881922150f562bd85a2859b0b34353416d87aa05b2496c4d113bd239e266892c918f152c8e546e38dc61a1a43ad14302a51c7638e903c90a3098c2fd8af281434dcc050480f930e0724a238c108f23198443a437f86fe231a04cc54b0131188607586208a0719bc28141fb83f621420ebc0e903ad136e3288790804306dc01043a585820e921f7c58907dd0d461a8880e89a7136c9f5408d80f60232085c10b09a50dde33088e6807300e41bb484d80ba21320b1c06302c5238607388e0800f067c003485180362142004c1a50011277e330911083af067c0eb498794d2074c54b489192ee111c0688141130d1e4632b89fd07fd185603c87908b1b152ca5388910d51104e4ef861487a3163420983e909be0f42528c3111eb90a7e14f906484f308ac13c43e580261e041f2456f839615ba523c3f9277d18562478614947f0fe42d24a2785561bc2512c3f308e108ee240823a943f194c32a864d024228660de81bb0d51285e0bb853285d3001417487b70c5d285619a87c0896b12d430386328a6b15542954173862a0e1c0b9835882eb13842aa81750a69284e0b785ad00ef2adc70a80771ef5046e2a2811a9423133c9774a0b85fe184612f825d0c220b3431745c98a9a21ca2e3c5c928be14b432785c6941301540184a03803a026a500c13509dd27fe15a824093fb152c1a986a893e300144f849fb886a098c0478e4c93ef04ec00149f193e20352498c93109421a921f7c3ef0b3927d61808fe293e321cc4f7c4c70c6927ae11582230061277e05f80d30991276e6038b3313af46fc5ee43ab875615e24eac54d0af1273e424859c938324c431649bf8392215a4decfbb02a50f0e0028849078616724d9c4c1096603524d4d16d285d2646a0d8991117102864d380490142028c2169399003a24c24cdc7dd15d526462f792d6931b12343164989842e3ee24c3d36d092625da4c0c41514a125f600d802b026e02b24bbc4d91d5d25ce05e8fd892e3136432c496d82ce306a4b5c4b5098a03524b3cfb5107d1a5634a862c92c7157c0dc853292b73eac06a46e38dc64f724aac2f5257924a626c892892a306fc06a494189a2151438d4929868e4562491c53d223218747124023855a008a490c36305ed0c7e2668135063d135e33884d685bb072416e49098ab20e0239fc57f0eb61d743ef86d10fee16649c384550bd5153e217873e8133153c04c47bb8f761482483c26315e524061b1839291df098c71042f3837e30841c442e785ce0bcc06a48cf855240ea463c91d103922ce29c91988f5314e448c41458cee051238fc36503a61ea438f482f85fa20ba454c0f10141005600a8940911300544914883802a24823cac0150f291b7600a86dc90d3005443446ed802a1bb2300c0150c0121ce00a8b0c82a300540a8486b802a47aa1e1c0150785003600a800c909700544394849802a22a2417c0152565209e00a8ade904b00547374605802a181240ec0152951206e00a94b08f6f00547c94787802a3a3a151c015054512c600a84b0895f00542574745802a310a37fc01522cd1b9600a90b68dbf00548ea42e9802a0ba2363c015196d1abe00a86e48d2b005436f42ef802a0bba343c0152279035600a80d480630054018468383920e7a332c1c926a917562a583ff0f0e14c22e9d1912929148e2918068894b072409586ae88ff0b5c0524391821a14c21b5c0150cfa0efc56f4099802a4bd425e855105d218c404c8f928647133c099831f863e2f02163c27f0d2e0b1c35342f1842e11fa0e7c365231905fe21a83d9099e4d843d587a50fee45dc79291850a35049601592a88177439487185171f5902de24d855e80d70c5409b40698a961a92033c6c70add00861aa817e803f03fc94a4015824a02dc00a801f026e02ec010806b05e2026c03388b3111223bc0958003011e264403483b9125227c44244069804201ac12783ab1e6901961d983e0804302dc494806500d2096410688ef004226a409992c3285102de0108669039e233c48480b710d5073e33480210d0e20743d392c7235505b625291da828b05241848882825f042428a816c819b1984419406b824a0cd403540cb8be21ba2058c57d26c501ae065806b00ce019400f80150162139409e903d0f6e15cc90a88ef0266032673d8edb0a023b82058c0b1019201ac034806700ca007c00a80cd0042233c09e884b207a070c9088145222a207441387450eee0e6c4848f7d02920dac0978f551a523cbc23b8376819b032c4d480218a160082065c0b10196032405d806900ce01947d183910a22073c191899b03ca074c2e0832b064e3c4a058c9010ba602c4034806504b6083476688c6816302c44be80cd12e643d44b385d50ce619940e7851112ee1a0c40e87a712d51996058897d019a25cc87a89670ba601ac032866512c615f434a90db08591a563328963019a25cc88a88250faa20743d386690baa02c44be806900ca127425c895128c6448c4aa8e450ace) (ReplayFast.packedGroup 6 0x3444828905308f2035c06080bf017234847e280f5124e3604820803500e21b543d188a191424152694cd81006a3444828847920d5348603c8d1120a2414c23c8d21000e017403a8d809a43344482880d71a3b1e6c25384571a3934567648d15209d347620d904a9a373e4484c8f2e9a2b061c7c8811126b1344e77a903a9a2303e407f825c9a1717040ad92611d91340ea178794999b33342e04d01a69a3b2267fcfc51b0233f62e08cfb82b633368ec8ec8997719e453a8dc70d4d32d61458e110e65079667b81e497bb21cc5ee4bd58b062f52554c30b15512f262ae868e8f9b13443e64b7382563dfc0e58cba955b2dcc3308aad179220cc8b78f7e816719c40594a71a1a229c47af4cada42a210256dc6750cda2f4a533ca59026a2e9252fc53d267a139a4a8c48d12a1280e32986550241015e27a80569157197466647218bf62dda38accad16d514ee0a48cb5250112665a68b711919092629d8ada843f006c52f40a9849222ac7e7824f1f7a07ac03880a92016087c95f87210fde220210fc5a7242a126412488ab1f9e093c7de81eb00e2035c80581b51c6e106c7fe85930bba1fa438a821f0502280c17f8a669407106c03683051406270267cc61d095132f628a8556994f43242298e5c982727442894883a832442a423c30906da416a2fbc1d32859172609993a103a10bde1ba82f68b8f098c810910a8b4707242fb40b381660dd49d2455d8eee1d343b085a289c3502c2258ae30c6a502c2e48c1309c2157444188470486111c24a85c6908f304c57188470c59220e571859f261e18b2270c8830b3e502c0438fbf09c1220ea0586531f7614ba270c52f09c227aa3a2c74506b1172657180870c6a18b49298495261e16742cf816b00b217242948ca70af117262e4852f0446220a071c48301c52aae5ef8b8714c22b445558b229827502c2238fbb092a1aaa4dfd45f0b3a1624a33842c8dcf018c03f847d0dcd215e42b89bf0396304a0ddc67911d606ec9d949c1938210b2658c1fd04591f4e94b8b86874332f41d08cb08c4b14f426684e7280e20fc42287a70faa1f4c8d545e5842e2c5a1c6c625071a17922c6c4b70b192b4e33093c0837706ec56940e381c60aac487404981d647148498281089e01220ffc12503fd33de0d881b327650f261e4893099e715cc0a6852e904b18ac4124cf1817e02f41c4930099df0b048be4ced9d6a358c0ab8f1c99d3013c0534ce58b5a4a9a670c02b003208b266cc2470ece17d41d84cd38cc251325dfcbbf14e9252e4a58f8b1296388c74f4a5590d20a9243fca1b10fe29524cdd4131335334691488a91576097a4cdc4b70f0a0fd44cd4aff8b064a6a267c4cf15fe46e489683d30719333e29e856710fe4fea666c65f0cc22d12660c4bd261532ee8b88194996f2abc09a8c5e8a77000c29d82891d9d134e12984d2995f2bd40e58a28990f1cec6434cad96f2173c5b945978afa165a4b3c96709cd32ae26686730ff92b1626c8ac493f319744fc405580aa08b2654c0cf01a21862653c0fb0029324692881b48aa713642a94b8d82a22e322a9c5532959182e2a9860b239512be06a84af1921329681a813689db0f64276421d964e087456a4c9b96661f2c59644f98afa24b217ec08f086a39b2175c2fd05d613e406a49238cde248a4adc08312b5326633094148217017c08547db81d21f6a4dfc395137d1cfe10b873e992f130c2bc42b983320ae2643c1ad26d920464089466990750dc3524c75886a1ba209fc58309a204fa2dac3d90b6931ce8b0931698df03cc1b04c69899a1e42632c4d91f6607045624c6185fe4af262dcfb318af094c4484c5583720352621cc2d011e2ba261ac5bd085930c62578470985f04948dd488990922222611c0270052163a610c0d1088d306e0ff8e5e9833098c60ad26d1d364a6a14fc051053d304693482c6980713342688a7c97db2ba4a5e8a288ae3160c2b847698cee19cc5e446018ed218025f2c61f05152f764d9863497b346047234bd58be24a6a5dfd4bb0c252ef632e928495872b0c61c4b8d892a1a92179ca7505e645f25c0d2c91f112dfe5748c2d011e2a22569c8eb07012b3e5698acf00052dd67428cba859b09042dd82cc96c7000c67381571c050d961b28ad0969349745a4427ba24e09ec3534b5183621aa25a4d2270d512b9e188922088d306e4354413182623aa46ac81571e210186617804f00c2026c23480c128392b6e29d8ebc90c7021c05c84b911490f160e983c48d832b9c36088628b8b074c2e2483b95b620ea482d43d12092cbe25c8a24801f14f40074b1d90e618ca033c1d300cd2c360479380960b0b9c12c48d9864e2b3241cc83911b2346a2d8c5ad0b612be692093dc814f029c23447c181f21f02577d0b9110614ba575c0d328891ffe3ff8c5718a92b9e5f68c1906ca2ef2182c2c306091ffe6328c5b18c1046e08d87fe8d131a245ea836906da2e0235ac25f0d6a096a56fc14914b12b6e0e581c9182d0cae90a886706552b6632e92069597033c05e8304858b48541624ac598e614ba561c3d918c50fa61f484af0859046e08d853918e91ffe08d8c82858b0b1429c87fe8877154c296406f887601ba55ecd1b1bba33f46a8899f1bb200260838008935f01dc1938e1a907320e40ad89ae95733ffc9a38dc888931124889920291b3)))) (q (q (ReplayFast.packedGroup 6 0x360408788eb08464134031842b20a211dc07490550852412c7c88ec9020e06140cc90530aca060c721802323e64122011c07b226e477482091052075008636a81b4800f01b40e1815b1d92043c2e04001817a01ac0008e4301da33fa000c12f20a601ac7e28d1120a2159423c80d700f20084253879d0f361e8436c870f0046075c0498001007e00d4003900d1b02094482082d3012d008e01e8ec900d63f1401180bd030e040201ecd1120a204bc829806b1f8a159423c80d7007a062c0c1904b00e2491c04940718046344482880c1089e114c0b5904e80d701ac76480f51b0201c40ab81191e5d01ae011812f20a60b847c881a500e202f405f80c10d8e390c03c80f51b0200d407d90411a224144097905308f22adc15682a920920d4481d4023825e01c432b85150a5e02f40118e4301da03bc67f402380e2008c08e80bd02f60d5c81d807d06a6412441b812f20a606ac0488d8101ea3f140c5806b1d9102466889051025e414c23c80351269008e6889051025e414c03880d702fa390c03c80f71f8a03d407d8d812082017401a811302323cbc13b8a211f22052c0f380912092008c36b4277999a1be20f3c35300e1046608c840a822704bc82981a508c903de0be8e431a224144097905308f201c406b856501ee41244058f2f0306044c825418388ae491c81940f7825e414c6889051038601c405e818303ae0e5c82080f70b8204640a74183825e414c0cf8d1120a2159423c870d0e22079c3d1854710561a44349861b0542415a0becd1120a204bc829847900e2035c07680f101de36048208fc500ba05f44059049072e0ab40eb870d11d234720bec0ef01da1702097c18302fa3f1403880bd01da390c097818703163e44764869b00d7012c035412f84ee412c688905101da390c22b80f7208201c40be8fc5055e40cc36b86e10dea1e8c0fc905706aa202c1a984191e5e04bc7c8435581ee4104038817d1f8a195432880bd20920ebc1cb890d1e5e0524524433f8846413213bc27708523602157c19d033641244058f2e84ef01b40c1cd2b02fb01c432a8651018202f407a8d8102fa412c4868f2f02ae4b9c2b98ec909ea3e8c289417d817a02fc06086c71c8603d46c080b90dfe410403886550ca2243479781571d9205f414486fb201905f6688905108ae060a0a5c0710caa194432b80bf05020a1413b903a822701c408980f502963f12089c0711b02055c089414b82aa044e764811300ad00860108d1120a2113c1aa410182fa3e42038c0211a22414406b8071209a018c23b814b1c86040407b80f520823f14157904b08ae01041e0904920aa188c27f879f0f3a47e43c686d9057e0cfc551851508310f0607a8fc501ee410403c8d1120a2035c156819d078e424a157c4290203052c7218d1120a201c482684770042030405f80b91b0204047e286ff20820abc22780210296390c688905106ab114c82784570eca412a080c1c302010cfe06b80bd269a024c2338d148297008407680ef02033f146858d8080e304040388e428203030401090550836412c688905101ae115c080904101f603dc7e28d81067e0d5482b814b0fba47a4827869f0d6e186c2ad435588f633e20a5d04b1a22414422b80890042035c05e85bd079a413c2358475094e158c4b9914b1f46145429392151f224c545cb82b902963cba19fcfc50f3a1b6420e8d008203008420d904b1a22414422b80890182415416886230846360408082af0ae644e408f847b209e415c3ee85250b790abe688905101ae41540da8623218900860108d1120a2414c2b28fc501ea03ec12e418399222012010d053004241340388e4303063f1407a82af1a52413a157c0f51b0200d4688905108f24aac68890510182113c22b8c0f2095060e03c80631a2241440c187db0c42360407b83c72081060e1578d1120a211e43108d8101ee410415682a9209240ec493879d0f1a1b641e0904f0776114c19f84390a023e4428a8f2f06aa060a1e0cd1120a2035c05f83c1269240340fe8ef30d2e0a041aa88a1012d0f06227845720960f0447c462180da070c05e8cfc855f415c157904101f63f1407b8d81017a140467d8f2e855f01e40318d1120a211e406b82af0c421e6c3eb88e908cb06a468d43c78c464152038c0f101da0972010cd1120a2414c23c80710042413c1e38a091c8603b40788d8120820abc49390570f3e23e490b84651a4128268298d1120a211e450486e10f46249c82080fb01ee34ae7e28d2d1b01282682980710042413c1e380b91a56360407b80f520823f1415782a920ae40ec47c844f22ae4d249a6900d1d9204540fe8a089a57344482884791a56410407d8fc51a5b10740ad8ec89a57249c3cf8ccda42e06d2450c1871f21107603680bd08390086688905108f202f4450879f0f3a485c3c686d90042410407880fb01ee390c7e28453269a333220ed1d90b8100866889051055a0aa4824903b1a56390c010904b036a10746c04021a6d2145428b80211f2134ae07680ef1b023f140ad85c124b63b22690c20320952286688905101ae129c2298e4301e2228482040719a224144829847900e2390c07680f101de41044508d8100ba3444828847901ae1e6c47485c11a3b42647c849279a22228482840719a224144829847901ae01e40388f2f00be06a43eb8d1c80e3) (ReplayFast.packedGroup 6 0x427c236849324bd052e08992b1097a4bd457c846d087e124c4ea805127ba0a741778360822715dc31a811304560a4c07982ff029603ec316925306c2227c00a800d26f61d141f5859c829715dc31a857302264bd485c824f000a021c0408083219e432c8648fa5194e145c4c1413fa42a001445b888d141e265417e89c48227427c08985770ae618d41d580fb113e077467b925e8233427c2f787b725ea48545568a0f132a04fc4e24113822604641d683348233427c2cf85a50b1610a435a411382260ea42d28635084e097a089c62f13de427c08981dd0aa206c47fc4113920a32a40ee40a980063b8c7608edd19ca3b6a02cc0d1017a033c0d9801526bd01460a58113079a02a41ae916500e208e42208151023245640288059277505460fe93b682270d74089414f989a2f0a0a5c35d02a6044e25c88ae81530d74054859f0b4a100432986550c9a162c9db94a1111205e4a34853306b2110447a81bf130d0316159904281530d7405480c5056a1f24457886313650316054835d022622e406292a506020bb445289b3096605dc0a580ab0a61052e0bb8bf7142d04be0789496823b17945e1411982a6021c3288359037e1a84439811d08c218c425e8baa8153044c0a9852906b6110c2208087085e0d7408c87cb0c0204740df83590e8a4a941fb854d097218b40198307037a169c238922915023ecc216885b04b617bc90a861b1072176c3f786d5025e1dac91e80a91a0904be455812f105a09a4547911716ba139c5b6412f84d24b2a08ecbdd10e63f2a08cc1530882021c08c84b924bd04662aa82b517b9044e1ae8113276e09d41058209010a054c1e681190aaa26cc316869f0cb104661ae811302a60f3429b93b70056006c2208261097218b492f85ef24d24854331867b286222ac40a8b6f0fee327c5798c94822748d41ae834f0692044c04d88a5003612f425991cf0a66193c29886a70e5a033c2af411381e2130431a410f984e322c0e68ab4820314f43e740f78cbe198458440ef908227da076c12d02562c2206bc0db01ba3f9204bc04f287102562c3859d08360912049c6530b3613da038c02f003a08b2036cb650e2901ae0388bfd00da024c5fe835b17c231145cd806b18960dd45a183090cc249b2035c09317fa46dc035409380d6024c6238b430122312c5cd836d0ce219841e794792379024e16b8b430cc2461c3b7839f039229fa048cfa306662ff4038cb431736052416e8a7e80db0d7c570406ba42a3122003d09911d6001a02fc54b00d20b3c354405d84c60c4417b404d8cce2b6a024c001063227f2023c8671fcd00fe06181b9140600c201ec82911c21ce2011c9630aad001e8af852e8003008c82880071f8a00042bb81df158206bc8298f2f083e140482640238002001c7e2803d0046077201ec03d209a001c01f8fc48047011c01180071f8a00040ec80491b02013491693791d9200640ab814f1e5d013600080071f8a011c0ec9264809349949144047807a41340038fc50002077c01fc1af1e5e06cc48a403d8846008c0038fc5007a3b24916803f06be4d9a01fc023000e3f1401e8ec9245a0a046c0841b209600ec072805d00023cbc560905320aa11e40d49265035a06c47c8904900f600fc82082ad27f100fe14b8837130900f60038fc51b02055c8d28f2e8047008c825803d1e5e10a46c08157034e3b2201ec007234a3f12011ce4308ae01041e9849d004600f4023803f010e413c23583b507c213940128017119a04f40998ec8807f0b446c0805d08ae010406f80071f8a332401f820325561b3c36a92170ac61b643d1880509520a0430d9299074a065c8248575138e4482023c0231b02390c010c781004100f60118d812082390c66684570db61e7c402934903f20a04142900d1a26415a011ce4308ae010401180170032013480690550b2600f482093490e2e1b6c0088a04807b0cfc0038fc5080e0f8c551878720a614042058f2e8047001c82a80231c860944806803d1f2201b422b8cc9008e1dfc76b83b3067d011e36d90330312461c377815e807f11ec23c90570f0e414a01ed055000a001c7e28001035a00f4239847b05ce21cc417830520ad00f60038fc5035a41542c984570082037c01e81830ac64a6201ec0071f8a06b400081df0ac6142c25393b10f3e3b243bf812d07cd008e82a8e43093a001c7e280012082095c31180231f2206b40ef850b276218d41238ec88047188c22b80df000e3f140008023118a12b4254904f0ac611e48298a9b02a1008e22b804101be1e7c3ce877f0db240cc04a818905020a14764903b027632c4272859107cd001e0038d8100463cbc0aa8ec9084610a4025842b209a412c82883b308ee03a482a94391f22042401f8e43030e115c0c19033007a0ae402385650dc21d5c82087a3118900fe0118f2f02aa3b240038d81009610a4825842b20a2108c82683b328723e44084807b08ee066c02f803f008e0124914404780463cbc0aa8ec9000e36040258429209610ac8288423209a0ecca1c8f91021201ec82a805f1992094480680471dae1dec3c186ad057e07bc0f8867309fa44a201fd0550002113c04f8281009209448f7803f201a40ec1ec83db03da0892024d0552082095c31180490536233a01fc25123de403481d80470b2607b41f2403d88ae1212011d099000e)) (q (ReplayFast.packedGroup 6 0xa5e0958aa68527485462c42898aa22d44a5a4279858633ba13bccf72421095e33c8908849300ec51340df8492039406f8ce68493358c06c8e36848b19743478bbd0e9a191a07ed215159902de29e82451232072c3488563016e0914227861b247e128c39d8cc2816f091422784a314be17e42fa85630cde14f405b861b19b6072c662856b01fa1f4424584890f7a335466b92d1077610f447d40b78c361a442f98b6f049248fc05b8cdc8493337c2098cda848b095c122824904ee313c26693d70dd109de29e866f0be622ac5b74249848a092429e866f0a1e323c2f9941716dd095e9b88256848b09dc13c887f0512091427342898c361a44a09850f0be61ffc32f84d7178d09e613b9413049221fc556418593960614885427784ee09d413c82450d3109e62878375172909de1248c370203072c08042759522095e3e88a1a8493248c9c24245908a1f5450d4243a42a22da11cc66126dd0896640844684170144269902707fa062c0309313014d08262f8930912a609a485e84cd09a21e3a068d187107e1dbc419875306da0f3c1cd82db01a1080e93981d083f3224c7be418b831626f20eec49302a5076e3348768838348545bc416d893e05b20a6d4a3186104de01483e881f70a2455840f58cbe4a02068c30928464684397915d090e067c88140c98a1e01aa060c0c1147252f403540c1a42a143c5b04045842e15fc185826324624f9c49c87490e86011436887f724264e1c14585e70bd6425c06e818908aa0aec24081a30f1501a65908b8500d20256802806a80d348542878bea8093509c8c7401f8cf60254346400d8a960344006867d0726007c024936c803f485400f806906ba003433e80d10b19007e0608069089e007c288800d118e18342a583bf256a158c06487c901aa12c4a5386c701ea21047708d0d1dbe00dc40140c981a20d82060c51101a20cd2034c54b001a0e4c1df867d01a21754024c1b700d1007e2a58115001a231c02b804909b604dc09d804b09b2007c61a40498a9614ac09d401f801a231c306854b07264ad41ff81b709620322006d2b50a960034a5380fb003e012433c93b32976053431584c7109606dc060414d8a96012400694a701f62efa034c34b0701017e566836515ad0126068805f001a529c19a842b000e40f200fc00d294e03ec06892b50a9629d403486ab0c9e14b41ff87dd036e0cd4024801f05961f0443540fb8a961224247852280bf0034a5384b7001a529c07d8069091e017c2ea40fba94e152c327852d0193094ca33405f801a152c354805f00d206dc4ad86128183152c95885d4801b0034285813a802b036485d88fe801b14440688015242a152c556800d0362032403480c10c9e14b40a987dd07120b2c19a83190001032600681b101a2005495a8607059e1edc36f80f514290306068854b00d2193c29683ff0fba426419a8a70801b00542a586a90d56003432786070a5a0ffc0a9814d005a4f742234015802a152c354864f07fe426429687dd2766034419a850b195a032200ac0fb0a96070405f80c101ea2efc00a41c1836203440ee40fb81a203ec39a800d81f6152c35486ab0c9e0b0c2968495001904362228a30802b034450a400da56a152c00a800d15920ffa068d2b50a960d6c1af80d1021a076440d81db072203549d986a90d560b0c164864f07fe07040a6802b003200b404d844703f2142c4b4822d195a092490a8bec83f315dc086c0d106be152c1ad94a703f2320c355838306fe4c4408641f9a94e03441ad854b03f202f4988810d0ba907e6a5380d10a960d6c95a88270c9e0ffc0fc80cf096e04320fcc54b01a24ad41b581f90406031c30942038a164ad4068835f06fe152c413864f07fe42640b0836b2766529c1ad9215098604ec420842b10722aac94b806c83f3152c958861281a705245c34035806a00ec73240d18a960d6c06880d3294e12241c840d38c16034406080d30a960d6c1c88495092232045c686ab0c9e33cc01583a30b76012602481f1a42a2ab20f3d403157d075e2f98a5e8197032c5bc41b58a1e06d428581d6836b143c28581f1036a079a0f8c50f0a1607c45b081cb148507c60f881cb0a1e461c3d990ef14b107c6287850b106645bc54f8f7f177507be6268bba83cf50345b041d798da2d6454a85cd175d06d6419916f230e1f440da8f7f24122eea0dad209153d06ce1bb8194835b2d6454a8f7f175d047608e8acc835744ac87741a982562a7a0d2d2730fa1066e2f78a5e8333198440b418b80a221d20bec4d90a5e3ecc1a39438822717cc374410d90220432063c0c702264af426194a702fa427c2c390590836062c32782430b95062e08980c709864af42bc854913aa528443941838b4a16742c489ea82fb031c08985790a92497a0abc879064104be71c8e330a02380a08cd4850b3d031e0638113192d031e08987e71f5e4af4630895509360b0c9db81190c32427c82c851104f2094412783eb018e030c0dc81bf037a1d141954119a57a0b447d782c3093627d4285812f222614dc19285510f6e27c42888017004a00a4040813d02321284121820d049e4bac0549054818f055c063856082af47b494986868297502c8a1412f822612f409794a7296a4ac497a86e2825f052c84f84bd02ae04bca018401013505ae5338b1682af052c08984bd2562) (q (ReplayFast.packedGroup 6 0x2ad2114c1cb197e3a420ebc4a303ad088e5428aac83b32f942e3404580f201120c9c7f71321063659e8a43011e2afa0becc57027504de111822904fa2aec091820d04a6112c90a8ad301af1ba459e8a4316b22c8c4fd8abe81932a6c35740bf86b60cd203fc2bb01ae38ea030c3fd0b4a16741f7817d00c101f69148551001a450c8ab801d013602fc09b407ba816062a03cd21500fa0324464807f00f21c148b78f7f120501e603e80c9119201e403f812b00f6064a03ec1d900fa225403e807f03b201ec03c81c902560634382916f1efe226203ec07d047a01fc0e4823f018223b416e870b0e121f643ba93e305a2213c31a423f80fe072411e807b00f204ac0c687050e1245bc3ba8f7f0642245c07d93e280fb01fc03c807d1eea1b443b98664847b08fc03f807b00f201f40e4812b047a244c0c6870522de3dfc49280c7123508fe03f8349047e1434468407f90ba216412f81d910a601e403e807f0e32524a03fc86d0cbe01fc03e820d042e21ec2cf93c71109097e287834883b301fc0ec830504be21c443b885922121f143b0939305f9097e18281d9019201e412f82fb136a2dcc48842fb81920c1403d807905f6258429c84d103964a7212fc07b00fe01e446a88c904be0302182c3490a1a01ec03f83050e0a1c048b791771eae076443888d5132e04d47be8910860b076403d807906320c1443888d51f42265a18cc0c900f601e443288c91f42255a182c07b00f20cfc42c831d10d90bee03d807f00f213440e487ba84bf073426887ba83b3097c0ec835d1185097e0ec80c904be0d74499425f860a0c641a4825f1cc6073438587090fb21dd41cd836305f50c6612f8319060a01ec03c834b0e961c241a1819286970d0c7be43198632097e0ec825f06ba253218cc00d122e0d2433c830503b203241ae89331cc61c0c0e8430583b20bf61ae886083b3076417e885883b3097c1a481d9060a0c6428689e68633003406083190687003409580c0860b076403d8079060a00340608e5900d50c1612f807b00f226c4182875f0e123e8447b430584be4e4c47b41d984be076403d807d1cc61c04909939306860d8c12f834911ee398c38587d905f74ecc17bc5370699076628a80c900f6076443288c927262bdc3af425f81920d74182825f128625bc1b484a50dd1097e1ae80c905f6097c03d807d11863ec4464425f85f60d7403f807d2726097c9d1893c84bf0d7412f82fb2726251c0648933060a031c17b806885f70d7412f8305069201fc03e875d0ebe1fdc3848eef0bda0bec1a7834b003e24f21a7c0c9119223b416e88df018e03021a5c349019201ec03c8fa1069625944ce8e630a1a27321a5c07b00fa427c10693e6860b01ec03f807d10c222141a8875d0fee3bbc2f6887b05f6427c10693e710b1097e1ae807f00fa0d2c12f8885060a0d4212fc07b00fe01f412f8e630e0e1c043fb92131c6a3ec44a1425f819201fc499896f0c6e0dd412f434b86ba0d2c1a74351819201ec03e88611f6221921a5c07f00fa38d43fd876100f60d447d8834b10c10d460648933272623221a5c07f00fa38d43fd87610e1601ec03c8fb1118607241a5434f81920d741a4807b00f201f4442894312de27647d8875f0e121ba47d0850d13490d2e095818c85ef01fc03e8e630e0e1c2c3fb82f686930d2433088f086933dbc0648979111601ec03c833f83920642195c133108d0c96099806a85ef17ac31c868e84bf240c1b488fc847b01e403e8f750e624d52064c0c9047a143403d807904be23444368ae51215097e11f8859047e4c943d7874d271e217211fcbd900f601e40968192847b222c11e89ab28ae23c211ec88b06be22d4506823f13e601ec03f807900fa0d6c47889491ee61d7436887970fee08f414783d50bd508fe506823f11e201e403e8f988193097c06482f7064a072c44543258192097c17b89c300fe496217bc2f7064a01fc28781ab12150c9618e807f035622f218ec07f00f63b9c6ed43199e124e4a17bc8d512221734438425f819227844da84d100f601fc29080c10f8a1d849c9806904be245c33c8c1f0a6e147212fc9e7122e01ec9fe40c984be0bdc1ad80c8860b4b1471a40c980f601e418280c100d221dc9c9875f0e123e84064430580f20c1443088c316e623f2182c079060a01ec03e8f6100f601e442c88bd245e072c3af870903210c1647b888f16e624ba17bc2f711150bf603d807d1ec10bde478807b00f219841af88b50d1e205c808870b0e6e1e644d58193047a418212fc07b00f246dc478835b12924e4c3ae875f0da21e5c384888b1f42064c4d581231f6608f411fc35f116908f61e9807f00f201f49c389f328fe0ff44c941d992ba25fc0068960835f0d6c17f863508560bdc1af82fd05fe097c12e823d047e262c3e58f8d0c6a16fc2dc8305075e181435781d90a2606bc0ec8c87182601541628f5a860b4784376903d04a604ec2798d0285fb27a417bca0b05fe0bbe215863485c31984a2542dd9cc6216216dc31d018107be0f780c085a729e45fc81cd186500264378eab1fde3fc47168f8100123fb2167cb7519d90b2619a81e11fe60b0e90a883a808f0e2c02342bf8cc22a3c8c39179284d0aee0708dac855f1a8c50e42a1a42a2c0204ac5cd012903b60768a4d026628b214ec6df0db90a6e1af850b03c1) (ReplayFast.packedGroup 6 0x19342ce841b1b66430422f8e56823335240c38cf4813f43cc6e7845f1ccd002606d800905fe031c0f040098012024600f80db05da0c0417f87e701e6031c287916523e6027c3488fa30cf24fcc352824f26a609549db8f0b0bde16940b583d307f6074410581190702247413f82a3026e024450f936102461eac0fc87f70dd2326c2f18b2482330c0c00281a71071027e28780db05fe2baca0f80c3036e0a8c02480db049e1a3409d949e80931694212925e80131f9c06d82ed003e090418082ff05a203cc063861b27660024127935304aa16943298589276e0ee4287842507f6027c270862d24be451c29693b3195247c42f783d30af61a042c8811914064dec091811b11ba012415f839882370e8c34486c112ce189c4ed4119877216440b081112766101c34088390bba1fa43f586d90f3e046408d82cf0b5a20ac7e68d55025e0dec1354119a7661a041d181190006117c68c41198ece08d491e80ed06da147c10581331649002628780088153015c38e40098d1a19342ce80db0b3e094410681190fce0bb400f824106020bfc16880f3018e4594212809f09c204ec203903d2132000400480a910ae056c12985ad1579036e31a842b01b6107c31a40db81b618d49528425137d036e2878fe30c5e18d435887e70c220ccc1d282770b3a19543298e0b0b4a1a2c09d80db129e20e400283c30f6e09fc09040db8a1e1ac4308813b01e60e942d28635254a1654317833304ee05442478681018e164430d9471195218648f882a705c609340cd806b03a620e406d8b62849b1ac430883a50b4a18bc31a833304ee143c07992a50b2a123ca388ca923e21864153813b05c6031c0a8849d0bde1a042c8861b1072036c0018b63072e0932171c13b018e0ccc31a849d0d02164430d83a9026220e48fa85dd0fd61fbc39e86d505c623fc033824d1a1d0ea60cd806700d509de908827719510e96212863481b717743f5873d08be036c6ab8d5923ea42c206dc73d033a20a406d8da70dce36921d1ce611b82117c87043998a7a275c105439794be1dc21c9c67318d10e3e8df806a871720ec0234389847e06e434343798c5e1a9c34a86a486ab1574453419fa8464684243836d06121ddc3a686c907320e6ca49915d01ce067c1aa42c1866606ba105cb2704162e2210ec5110581066e1608955018e066c2888c0483372ffc0cd8c010ba208720cdc3790a2225643e5819b17fe427c1068389164d066e0cd8ad5164e085c1c4c44515a50de690a8c048337301c03593a706f212740cd43838cee0524282432386123df40a287430a6e1d3c61586a88583298c59380951711082e2228c4c83a3082c0e8806a8417082c0e880c084170ad433c837f1d760c2410589f503ca04dc0408005071e1afc97584ef1dee1154001420b8612082c10685a507a6463a105c3090d220c8c18241d183a6253c4fa81e50a7505ae03d80ff018e03dc0b580c125222c1a0b9cb91176e17245d0416ba7ca03dc0359291171101ee90a80ff155a01ec5d2816b27bd01ee03d8c8d07a61674326837f0b4a083407f93cd242a031c3f393b71fc203043748b3111e6060c266930906222c8c0b98a4310e6519498e407b81fe4f3490a80c700d603445a68ae918be30142cf83090b064c2440b86530c9a07449ed870917c601ec028853315122dfca3e417586fe03543db862f05821a9a0a5c1b906b104fe0608c8515ea32d4034404980d601240604137854605d406a40ff8416143c74a83f1088e04fc07f862f13a21cac7f1813713a2100c1818c6e81ff052c06383f106fe51dc1fc8a3f1262480431580ff0d4e1a940df82c112a24b4c2ac429f853e03c493a85a4827f0204969813e86ff181c4c69202860721240b987b6841704dc1058360829719344e8413787f204dc1ad8fb309b23abca059165112104de7c68607026e0c0c1bf413786ee1aa40a58137204e33a4237413786b616942ce850f026e024a1bbc64d0b390dd6183835881a308349dc8b4c80f301e4068403d80f200f20b6c07902d900e603c8038857b01e415e417180f205c2085c07902150dae03c884c83eb01e40fa436580f21f8a1aac07922050d4e03c9092802701e4009435180f249521a7c0790fad0d3603c86b2869701e48e240ab89361a8c0554349986e2b741318bde868703047658068867f085c97d949284ff06dc0dc93b2824b26e4092827e864331b40528c0c86334f9403540f58632024407a8c0c83a30c2c60c40f5818e31b45ac865b0b9206d461f4091818e143c0488b2901822d040e980f481231984063850f03a202449488bfa83a3031c142921d03a20bea18fcb59155a2a545f48c3f27b619cc09a87910f4a46aa18ec69d26050c6632686790b3e27445ac8a95175e083461f8309063d06b632d868f0e9a06b2182c2bb04670c1411992150cb62ebc0da9005187d0c1611982fda42a2d62119c50f0cf246d411988e716522fec5c58bc106124c9c3d285370e9e30ac9d942fba00a2ea2119c6790a2229b48da82fb16820304585814903a604ec0f082331ce10bee28882fb01da401416e42fba7be0b765cc809514f90aee5ad8bb1242a31e42878c40850b04cc9d0427d85021cac7eb90011fbe0a1498784631c65097e12f90a50c46433212fc61d0c3e428a129d0cf0b5a42fa11fc48d18a908f65598aaf0be6))))) (q (q (q (ReplayFast.packedGroup 6 0xaac46d8420807311dc01c41938b5a07c20b9cbf517e617cc5f8416b83d647fc3dc400f83a6003a0a1d1870d1e20fc0cf41378cba461c41f87510cda15f49b1946f09f6468203cc661223a01e2097c583072503d607a800d187a134490a8c51168a22ac5ce8309070620b207ac06b168a4854628807d236a080c10540d98dd2485407a8cb7155e3214097828503961bbc0ae815f26ba084c10d8bcd06122dcc0a18a0101b20f5c1b540f581ea01f48da412f81ea48548db8c5e81eb197410086e924761ba403e8f7d02e5032e075834a81631ec43a78309125a052419785af0a0d01f609780d1001a02c403e8679242a19f4556816b03724f6c90a9325237e1e944ef835b170d02c633c9215025e05ac33e8aad01a200345ac81b927b64f3433180b10d7a1e941338a42816319e490a807d162e0c441ad8b2280fb48540b580d1001a19e49ed867d155a4f34331807d0c3602c458b8b6b1662032c0368809157e0d740cd40b1a42a2ab40dc80b126c62f0a058d215155a06e405885cf001a48545898baf0be206a44a98ef926e22e5c1e987f1100e0e3203ec679242a19f4556816b0372034400693db025e198c07a819300fa0d7444e813519321f4a03ec0d101ea19e490a800d27b605ac33e812f032601f48028bc280fb19e433e80d1025e003490a93db02d603d40c98aad037201f4589858515f901f609780d1001a03d433c921527b605ac33e8aad0372064c0db807d07a604da03ec0d11c624f641b0807d03ed064e90a8aad03722c5c0e086e912aa290c1b0813707a638c4970853703ed04de27481930f5503d633c92150cfa2ab40b580d1001a04bc09b8b6b16b22dc40e086e9167a10d44aa8abf22b61eac3d2879728fe03d209bd2150cf205ac0978137037a324c5618c8c837b255406841378cf248540b5812f026e0474a3a41b799262f3c2c28b0082d7034406386790cfa2ab40b58c9d0b0619e406880c7038204bc33e8aad179e0c243269411195505ae33c81b702d606f40f380d10cf200349ed867d155a073c566835d14ce1f4a0e7c583279a198c184880d0fee32e42178784837b19e4a018afc82d7034433c812f02d62c4c374830912be2aba0b5c67901a200349ed867d155a4f34331800d02d606f45d781a9172d06f62c1936282d717c4006816b16b106de068800d0cf219f455680c7279a06dc5ac80cb0dd206f40b5c16b167906f6140899a836f034400686790cfa2ab49e6864d026e2c4c5d781a920562e5a0d4c5f102d71b2c2f14137a00a04be068800d0cf219f409780c7026e48545568c3f169a2e946318c5f0b0617c48a2899b1859004e3d18012826f04bc3268e98825f03440068679279a19f43319215155a4f6c5a68ba5280a3142068c0d10cf24f3474e40d18cf24f343268137035204bc068816b036e19e433e9073155906de8158c8e82d7034409781370cf219f45568663099a02c2068c0d10c3604dc0978309035219e433e8aad279a193462f902b18a20a4c880821b04110346097816b035204dc33c864d036e01ac63180d100a231445f181bd117e2ba20dec679279a0d7c44e81cf041506de09b9005025f04dc33c8ba50cf204ba0d4c1370cf206a45d28b970cf206dc5e1864d191a0f4c2d0820d28e906de33c867d155a16442be83d928c61eac3d287e1072616645c3835d023906a60d48679279a19f4556813700d6133465141a98cf204dc0d485cd151106a6802813682d705ac33c93db0c9a06a45d28bbb175e2e5c29c81b709d21e948bb8a11179906de1e983d90b3a2f0a0d4c6630cf219f4556813727b602c433c864d03523144068c0d10b3d06a634883050352317409b41a9826e05ac33c93db0cfa2ab4331864d00d630cc0d48583190906a618487fd07a60f642ce8c7e82d719e49ed81370cfa2ab49e681a9037206dc0b5806a836f19e433e8aad035206e49e681b7175e14e42678ba4837315f42c18c8e836f04dc33c93cd27b60c24331912883531934815416b9776204c3d6906909d504de33c867d155a2d340b581c103522dac09b8abf097e1ba209bc6790cfa2ab45b58b170cc60d7409b41a98cf22d34266864d282249ea0b5c679169a19340b58b6b275a16720b5c6790cfa198c5568b4d099a2c5c0b5819b95ce2c8a0b5c0c1279a290c24c939f00a22cc4a288b58826f2c8c18884cd244104bea478a58824330bc166411b8cae1a6c8b0945881f706a406040f5954e290c27c8a5881b7324c0e08bf3281e165a04fc1b50a2502465f782171645012620b842c807f1254639844c805b0fcc235401f81f62b4a004c0090a6e03cc34080c7003e00b47d191b701fe00fc0618555037205ac8b280f513da0a8c0e88a1f0416048c0fc875718ea2c9201fc0c701e600b407f91b70cf20dfc15a801f02d645944fa81d101aa082c80288ca805b0024063802d079625cc5d58686805b00240de81b901861f9c28782a3003200b409d803f293e4732004c0db05da0bfc3f380f30d02031c2c8861b003e09040049165053e046c2cf85a5083610a4212862d013e4c3ca1a8091009232a457586fd23e2048487890d91ba2418c46980392061024606d830105fe031c9d981e5012104862ee87eb0f3e04846af882b1b9904862ee87ef0daa117c45d87b91c7d046e06d80f322ca0a7c00486810b22186c12782510d1a) (ReplayFast.packedGroup 6 0x14b400f4097a6da007a03fc6e9157e0304591944114862cf40c681c1102a2cec2518f410fee08341e982f9044501d60e4812b036501ce301862e80db505c419406596d60a5c0a74059825a30a47234051a00a295a027c0d50dca4cda00cc01b003200740a183170097138c32c4047801a007a020c85514b604cc51740218a1e0082011c6770bb1008690a804728262ab40ed8021003e008c285804100962a7c5dd8f7f09a202c43a1404b808e008400f80230a16010429c804b085e1de424e81d90ace409c10684dd0fa1012e0d5925903962962023c0210a16505c04f40418182290c3b18b22806b030452192d1164500b690a809e8047142c90a802106b60cd441d81e1197e06d2010c02307e63ecc0108035043e19f490a83d12826142c00384d925a600b4018879500960d6c0208335107607849e48bc2808348541ad8335107607847f480471add00b60108023006a504c90a867d0a16001c1f98fb3022a0d6c29b833510760784789802d099208a44948a29154e26245214035a42a0084a0983f31f66048c4bb842f005a074494b8842805b4854285800707e63ecc1af83351076078478980650992025c9b6853704522b7a011c50b07e63ecc01184b9165e0144016803523860a640fc40238042504c1f98fb30a161364011804f12ee10bc90a80410cba01649f081d0809f0fcc7d980212826008c02783471949018641f87d109ce286c11e4059995e2bd4a308b02809f0fcc285802128260d6c90a8335058607840208fe91f72011e2c982c88083324c6478c7f154e040464a403582822b12016cc8718c9008e285835f242a0cd441d81e106ba011a010c0210cfe142c1f98fb325a6134c10f802d00464efc4d481ad10d20d7c19a86b48047008428583f30cfe3ecc10f802309b201044d48981082a01cc32c8317006a05dc02781df097610b2027c0210cfe13641f98fb30082105432c89a9043e0c5c01a8357130201cc494850b005a2cbc30781db0246001c0278aad0d9a04740de81491e46383c7948287195d013ea0b8e68806b008433f83f31f6601044d4821f09b2105432c83170a1600b49b6853309264b941ad92150069010601083f30a1619fc0168b2f1f66076c091800725a60ee480c8061041a06b40648bab0a6e485401a80cf06b627940e7402d9f66013c04b8981158a4efc8e1402187e600b49df80212452079a010c3f3005a4efc1dc822b014e10bc7d992d30306044408180610aaa06e4815864d1346164490a8aad0aa6142c00384d90a2a13942279019035a053425d80c91cf20a9c01a835b05d620741668c110d4e06840108059081e10340208ab900fe0f7c3be835080b301647b28e0905723c1202cc1590292046452c40418326103c02081591b0a34fc15c8cea808324dc6918e051e6201040fa402180423c8478681931e31008602c80d322f601b40c98ab9004238ea036c27d11b23fda02ccd671abe064c6aa40358a160cd402c402da42a142c26c83f300ea00b423783ed06be289419a803500b320ec032403580b24842016d21500ea2cbc55683f31f66048c08e802d189a01b2016d215155a01d459783f31f66048c08e8149000e139422780db085e00b4215841f1c1a3db47b48d37004300d4010411d823a2f3c5e185c3162d036e03a8b2f0a160fcc7d98123242a2ab406d835b0591036ea0b80db277a1ba46478afd042e170a03ac4d907e63ecc04b85330fba4db42aa81f70a164b4c2168075095e0ad490a809726da155429b804f282e154c969898123ca1a7c1af82e7066a0b2444e825f289232220fcd215066a0e2a0fbc4d907e63ecc23180970a65079e1f98fb3009e136496989cf0372044421684630a6507661f985a483a31ba45b594412745008e26c87dd0a56125c01141cf8c1e1b340de94410c7e50fa0decd9f1fb605647a141b987e6107c859406587e63fa4272844f144a38b4215841f0082356c7f58021804201920dbc57f22161d24368830b042e07644a241ad885628920a1c01b003a163a09bc661026d02de10b8244803f48540d68511016e007c00481b7028628dc0608b53039a197411982bb0fca2c2a0a1c233036e0aec0a18a8d0472293a0a1c2bb028606945d4414385761d1c0db4137826e050a0dbc1b7171629942a08b28803f06dc00f92151819007e00f921518d9007e32d9215152a06dc19081b917d22d641ae8af10256007a0dcc2fd112e485454a81b918e20d5418241b9952a0cdc05b909f155a268415d8c770b060c7c07980fe816f06e40de80b716ae2f9c0db8c0b152607343308887060902de18281b70372073c0de8bd7016e29920e7c1bd0372073c51b8b1f016e0c120e7c1b9037a073c52e871f149d073e1828661039a01e44438b82837b06e40608a8d0cc204ac10082da837306dc0dc81cf037a30240608c6b0b460b5c1ae8aec837b06e40e781bd036e150459481cd03a22a442878b4083a31dbc1cd836d0609073e0dc81b716162e2c5d48bad0cc211fc1ae8ac6837b06dc32d81b9242a2ebc6068c6d039a1f9418241b9949e28dc0db8a65152601e418241b7a42a06dc0d641a5834a286a0dbc50f0a2206dc16e83050d22155c11a813b072a0ccc0dc853d1dc106e634881b90c8906de18281b7146d06e613a82fa836f143c2888b4104ea03020d4d215123d067e90a8b708337)) (q (ReplayFast.packedGroup 6 0x1ec004850f11561d04012800d0146127441280c908564dcc262841f12d61edc8be8363103a0b2c08d8259041a01c46708c1b02f6132c03380ab263a01ca055c21d015601dc0b78b1b165a2cac5838311142616cc4fc40ab888a4f0a051c07b000e19e43a08986813301ec003802d009e0e4203dc007005a013c13f85550a61019e0398067043a28c48028a4880e703041c7806880bf46ec166404f8cf231cc112402d8046001c9528fa3074e0d82011caa105ea4e9c00386790856008c012802d054a09649cd801b059900b60038221044e00b413f855515dd00b6003867902fa00349d384c506be07942158a6d0e820ba441c4023800e19e43a093b504f60b1c0fe8023276615549d38085009e03e45824023800e19e413d8023052a4a92011c0070cf23044006827b058e09cc1af8cbb0156422426f82250a61001e080802503e2160c0168023047a09341a386750622001c03e93cd047201cc29b84cd0a7e4e2a003c023005a03fca0b824d047a0c4400680c100be0bfc01281f10b0602649cf93f70292007c003811d0142063462d81cb0852106c7068e051c0e338c74880e31c11008e016802301fa094c00685cd0451008e016807b01fe019410b80f100be00940f88945063624e43a487430da21fdc3a7939f01b2098c4778907270e11542d58023053501ee18e805f805a034c03d806501460c2c02f83b701f9017e06980a300f6505c032802d004a07c42c1800d0c36037402f8223045219d418580d726c626648c3868f1df64a3c118821b0ea21d840ea832d221a09b4085873c81bb0c2ca0b80650b06098c07782bf01ba01f460a40dd80ca160c081801f104603bc10b826306161ccc3ad87f5270e0a2c528948915e623bc06e816906e6331a081c2170616136449f875b0fea29442a788ee81df174c9a240a380f6505c01680a280f700b4012807a81a700b4012824d036603bc03d8064805b0034079941700ca0d7c01281f10b060bd4952862f0c6a131404c8e89041a17bc25a868f15b209a45de874d05d210bc06985350059034e069819e81e30c2c18481aa81df288c0d540d9820606aa06bc1b3061603f402f9134814708f4126814d0bae094204cc0d9004a0ad4120802f0056009c00d840901320bd48a68a5481330094204809900ca0ad412080d90036028c06b81fb01e201f48dd84cb0202076c07740f1868e067c0c68e4a81df03bc0dc81570366068410b85b481df009445181f081af036401282b50482006c0518409040e0404102802703e20264032857d282e076c0778971089246ec1bc801f01ae132c2f780f1061620343fb8af30bc60d22077c0ef06c103c60dc9145035503be3278025056a090417f897d0c690366550939f06c1026601287e713fd01ce35286a90bde2482012c073004a0262058c8ab01b21dac63e92811839009630180b10a1e00242d3861b010a005c0128081010e00140e2813d25d63b1c77b8efd1daa000c14381ed047502c6168875506c6026417e866116d244cc15d40998c061d5434a928a801b026425e92f5001a4f74a0d8607198203c43db82890a1601f204cc00d003e144407784d101320a6414b80c700ca04042bf858505350266006801f0a22026407780b109a214dc13580c7282e0d7438d81b88163144494581f1001a02640778297018e040400f9417053613448364099903202640d880b100fa1aa2077c00d003e144408084350a160c8403e80ef0d4a14dc28d87bf0fbe207c063806506a209bc979838d04710d462618551000a2c72077c511001a007c080850b086a0c8422780c700ca17bc3018f250fea45fc65684ed022a2554050835101dd0e3610b895504550e2e14b821705310e0e320818287030e1c068817483630bd431a92bd03620d7c8d6437b8b9a055a162c53711ae0b121b5d4b903e101fe90a807e80cb48540324035a42a00d21abd21514d105ce90a817280c348540304091a42a024209fd215027d03ee90a80fa81af485406b4349a42a0d220c6d21503190d5690a945285a7485416941efa42a07ba02fd21500bd06d690a81b481df4854077410fa42a043a1a8d21518850d1e90a9440865f48549e84321a42a4f6a18fd21510410c1690a889c828f48540a34303a42a1b320e3d215038d0bf690a88f285f7485449542f9a42a2232176d21511610bae90a85dc85cf48544ee42e3a42a278a16ed21513590afe90a8974857748544bd42b9a42a2f6a153d215182d0a8e90a8c24853f4854616429ba42a2e5a14cd21515b90a5e90a8b3c852748545fc4285a42a30e213ed215186509de90a898e84d7485453c4267a42a2a7a12fd2151565094e90a8a2884a34854598424da42a2c8a11ed215162d08e690a8b4c846b48545c94233a42a2e92115d21515d108a690a8af48447485456b421fa42a2c0a104d215191107e690a8bba83ef485461341e7a42a32820efd2151875076690a8bf483a3485464541cfa42a2f4a0ded21518cd06e690a8bde8367485456841ada42a2fca0d5d215170d068690a8be2830748545be4177a42a29ba0abd21514c1053e90a8ab4829b485455f411da42a290a08cd21514b1045690a8a88822748546314103a42a0c241db8064820348545e68aaf0a821ba206dd21516fa044c0e040d589b2007a069d4932462055a058c29b2561029e7d9801e813f) (q (ReplayFast.packedGroup 6 0x2b3c08f8b8080370ec44408eb8802f215c4078019046e005c5674019803e22ac60193090059005e2c98838802b00640038015272e00941bf86350036005c0148081010e004c611868d0cb20f242368255085a13c4202401b860221cc0058387029500660038015272e0d6c1c2800d01fe18d416883010022002c1c0838906b100563f380070c6a009c0068007004a0c0417f800b0792006400a824b04aa1a34000c2c30592078400081931fd50056015842d002a1ae419a80a88033006c003809b005e062c2364015805e006c045400b8d4a1aa41c387b6800f001c012800b070a0b341898015070e11a40574015804a0b34013896a8017001c012800d01a2193c15a897d0481001e1ae80150a1e04ec0038387002a4ecc2aa801f001618bc13f8679004a107c50c8cf7001217bc1ad800d0856065c06780c30972028412c820d1de601c405883590e8a0c1c0198019026220e4016899f00ee284c0cd402d9496294c0bf8a4c803322ac33c801918064c245358a99040628f200cce1b133e01dc0b789af056e4ba449b92cb076207d4509847d152d0056005842b06b60cd412e400b800e030c3158379070e1aac328842b017a033c11f835b06b23bcc12d88250669001e15a896b06ba10ac042835b000a02e40438025001a078c00382d1001600440098a7502ca4bac96f8eb91daa3bf477b85e10ed5004e00281f10202019412182fd05f6160c19f4011801a002407f82fd05c60aec17d82dd27ea0be2003c017004e0964106822d00120bf439782fa8007009400686910c36001c00486790006007c016804f19e2048400c82f30c12181c01f8257032e33dc13f8a19024a00441408013093a107c315842b0972109473c8259041a015c00a8537037e010c01d804b1afe361c6be8d8901ce0aa4033404b9cf24d2c0258d911b2e3664073806788fa0d2a025ce790096350c693945b1b45012e0f980e706960b7c906873d086e48646ec87931b9500ee070804b00ce01bc15881f300e6289c1a5920d007610dc0ac8f6680e703840ac8f4f1e923d2c23e890e80df01bc79f907480df289c472803b212216b4846404b8096019e033806f00e61bc401d81591e6101ce0ac8f2c80df0aa4062406782b23caa025c04b056e0ac4155907480970384025806720ee3cdc83c847d02e1019e513815900763cf2025c0e1223643f490c803b0e7a074c0ac82e51e8d010e348856d0fa21ef401b806f00860ac402580672329012e0378073064e012a039cf110c963c5a037cfc91f863f1c156864a80cf010c41882b100973fd43258fdc80873f4c1248fd4806f355468f8d571a76516c6ae4015802a00dc6b08d3b0a2e359201bc5391b9e36ac6c68dd71bbe039c23e8cca802b19e435483631cf20a04006861b002a010c070804b006e019c83d90a91e9a42bc7cf82b103e600ec084816280cf14e402bc0c100d21c4c035404b8096411c7c785172089012e070804b20ba40fc154864a8097120c29c834b05520d0a021c127006e3f447bd85171f9900de51388e5007616b405d40158502003409d809d006e05bc00a80730a72399a009d3a70023015c0038679004a0024001804f009609ec090800d005a33c430d82590376079413c8cbb0c0e00fc00582570046065c13f807b126227040218e79136e113c03380ab0192004c00880e91aaa07ac6a9401180220d4c254879d0f1a01bc1328d251aae05546844067801a001c0048003005a013c67880250cf2012c090825904f232ec005802300f624c44e08043136e0f4c0f281bb00cd01ee00386790bfa23042164043800e003401680030cf2013c01281210012012c12c82791976181c12b827f032e002c011803f19e207940dd827b0c3624c44e084e307a6010c32c8317003607a4202844f0026019e03d82cf089e001c0168679037639e40068003009e009409080090096096413c8cbb0c0e095c13f81970016008c01f8cf103ca09ec30d809908ee019c25483bd0f3e1e748fc878d0822160c0374099889e186c04c900f20be22b423a90c48133113c30d80a3016a11d404c902c81470d4c25482b10f3e405c90b88ac802739e40094043800e00b433c81bb004a24c473c804f001a000c09080090096096413c8cbb00162704303825704fe065c011803f19e2079413d861b0286163c20281e9089e028c009c0ab0192004c6af8d971b0e03a415883528027004c6ec8d991ac236242d680e90209004e1dd80d31aaa34fc6b48d0701d2041c02180130951034e06985ad1071034e47d878923f2474c3cf889b257d03266cd8d8b1baa353468b8d771bba37341dd8107008616c2055c0ab1baa11f46e640ab88ee11d46e540a38c3600340038009000600b40278cf1004a19e4025812104b209e465d800b004624c44e08143080a113c2bd83d3007e07940dd827b00f6019c05a82cf08ee11d4816905f01333dac2a1816b064e0abc86b407b81ca0b3a033c06700f612a43cf87eb10722ef4175407ba06e406c809902f0562243a033c7b90daa1e8c25482ce809707fc0388ce1062e163c0254057800e19e4346825505dd013e2878006805b46dc00340238cf2002401289a900ae50844e04003800e143c016804f00460024006817d00ce005c0148081000a04e419892eb080a3bdc35f800308aa3bb2033c099005a001c33c817d0046) (ReplayFast.packedGroup 6 0x25b4129403f809e011c080800704c6198480192731ec2334c34786d10fee1dbc1b1874d007e44942f48277052610dc1b38f7526aa142441e404f84a2001c19b8347029a0cf411e404986c600fa022c02f0202001c11480c103f2098c173827d066e099c04780fb05b6220c3a4874306c60dcc36887f7242600fc147828d1e0e17a410a820f05b210cc218808c807f17bc2f8809c801b03041738229008a06da003c08b01220034023835b000e03041148267000a0a9a003c08b01220034023805519a20d6c003868f0e9a205c3ea803f0146078404c804f0091028e048835b0145001e0458661000e0472051c00d008e022c000828505320a5c13e80b104d5015605f8090801b0154006811c80ab0154006808b01221984129826b033220543e187f70202198421a8a9d06b632e429b817703e2240487c4055801a000412f400d8146022c0558563000e205c3e180af00aa02a4111800d053102a640b879905ae02a414940558002010e1428055008502be05185630116001c3478777000202cc05784a3038e11fc14940af8116028c2b180070d1e1ddc05988170f8602bc4598187249d02ce00082a3063e0e7a057c0a30116001c01f80af053202c65158292815f205c3cc805508b5001e2b180010cc205340e08251031a004416b81cd000e0e82055c0a30156094406080250a164f32055c0a30116150407e80050469028e1ad8090809f072c0958c4d009e045a048c24d014603343da8069012243bc0d540a980aa2a92051c24d0a164f940d0409da28207c2048c1b9011606cc12686610002011c40a86c50fee03348b781ad00d2128c078831b041a0244080809d0143427c0f8409d8be231ec141862881170d74126866102ae1a3c3a6808b0499026e0b08537012d026600082c3028e16dc07d408b825609347be81aa803f008c7dd801e810f053c08c807902ed021614f813504d50206027811880f704440c08c21028101de9e6802480e73dc4133400d8a720032038c157026a0682008c011018101be21a834880cf198432440118022070202fc087004501761b680fc80b71f3414d405783ce128c0e84055886a0402017c35b005e144402a402f8a2200ba027c0fd011e0a6a024cf7d023100a62888029047a013c547835b01e100a602485110a6e015c08e86770292190c0b3802880af013c2688144809314441ad804f00a604041ad835f008e05340c1824d00263e9c063804900c9015602780528027004c0a6405381e22a3a027c50b0a2232b2025c66f0a8a2dbc2f98100809315fc02e823c80874424104403b902a00ec3cb8459071500fe01282508077197440a82450f2e0a5c0a68329023900e6078831a806f12745cf40358a8a14e40e84033852e0bc414c401381b6004a017c50b005b08e465693de8057035404f402986b60932012c11d039200a401281c0805300040c1802923160db411e402983920472012c027230e1dbc9aa814c802b047406081cd002a093401280290d1e1c2c7298089005607040608153291611b2015c0c1023a009c23f814c805304740608027029a29dc14b402582c20054126811d01820734013814d230e20543b786d10052025c11c8025003e132c32b8153201207040c4839d1eea0d8c130835880530474a2880c0802b047406081cd004e05348c3868f0ede1c2c00a945d0305005619b80c1039a000400a81c1052e0e7416b8b0d06762722013c35f004e04748c387d10182094417b8029004e20b48bb811d0056007c26580d5200e08e2015c35d0069009e005835d049a0474023835f02ce009a014c35d049a05841af802784a21a3c3b083410479007e297801e804b14c400f40238a66007a00ec179003d006e000876c803303d4629401787ba05b2006c1cd00b5002e1ae800d03820d7c1288183049a0da400585ef002e505c59b400b86be094400b80650016060a006c1830c36003200bc18301e6003606d835f04a2047433781c92262003200ac1c1049a040400a85ef0be2036c0f8867d0d4e08f41b183112912484c416941715f64f3200ac281068e040426a806500424f3457f941303e1004e0c18101049a02cc11e401189460a5a006c35d0499002e9b8883f284608f2003c001159604740c68251039a22a42ff91891c6d00160cc870900e9000e12981cd044500060018001000e4e9a000c025000e000433c800d01a203fc00994170c9e06d446b80050f921a7c58e400583ba10ea000c00d000e009400a865700be18d41ad800504aa1a342118000800b0034003837f0c6a0d6c0058301004a0014029809b003a0122005c33105390016003863506020b441ad8025002a195c02f831506260014346825b001640f450c81750022004a005c05501fe4372002c35b066a00340038017034e005418a8b490c6a093c32a935306b60c04316837f004a195c02f8307070a143c20d88ab000a1a8c00587b70712065c2aa801f261602c41678019180600b49848a8314d62a642e48a3c803301dc11b899f02de00e470d400b8186146498040058016001497589ba802f005418a8b49000e18d4127865526a60c041ad837f06264e5c012865700be0c1c1c2842d002e42140054017885a003431680250c361a8c28784170fba008c014846b0f6e0e242aa80b1002e10b43ee846b0d22037c01b88ff0da61fb400d80191296)))) (q (q (ReplayFast.packedGroup 6 0x14047803707a6142c347882d0e1645dc00a803d032a048c58880a6802b019432e800d0062001401b850b230e1f4441691170d1e1c2c3bb83d3011e010c0088451007a06440ca81a30246029c65e87c7054e0dbc1cf82d516be0af41788014807b003416140378062186c021806300ca1974022819d1f2a11dc074803d161a0acc2ba834f0fd61e6c01b8477110212ac2d48b76808b010c032808f00c61974006868f1f2a281c3bb870b08ee0eec0c881950346041c02282190422085c1a68047073e0942023c2ad01d61b9a022c65d102a1f847ca8b3b05222ef489f80eb0b02488a018c04300aa00440a7821f03be023c018800d03ee0d8c032865d000a142c0e8868f16761c2c1308e5302c20cec0ec83750705010e006801100ca1974002803903ee053c285918d03a100c6008821f0062019201cc039001a019432e8005105a445c02186990a160a9a021c0650cba0014021944f01aa4f8408e40438dd6019201cc00d00ca1974111827104a500c610b81828043088c02e821e80272aa40bb400d801a004602a8006801b00bc1ad801100160034095805280230d6c00880130cc200140108030806f29ec080401ba25e0402008c03700223e34002835b2606127457d80650bde006ca0b82010086085c01c40438306297c060403786b6040401b941700ca006c0218047042e01140d5893b0231011601b94170086011c032801b00920404022837b00d10116131873f1c31010e0ef827d0536135c0dc403f852e0e2c1224037800a51dc008401b86be087c1af814d0cc208a45bb85ef003500ae06a937e80370d7c0a6866104520bfc01b8632802307c4080802f002200041af801b282e00ac10f8721045100ae026801b808a0044002835f000200bc08081f100363e349818ae302a216546548bab06b600ac01a803f008501360178011000207c40278101282e20b43f88065000a000402685fb16de21441628354808b4e7c008c005002200840034011802200bc07d81ee802307c40178055002219841819187107e015c273804480af0b8452f814e802307040c180c10022333a02ac0210009013e0c1804983a2053c2e681ce808f060c060823d09ae0932022c05703bd010e0808e4f00de39aa01fc18d010213449f4400d829e003413340318202007c018820900d23d4c0fc4031a30e018200fc1df06ae074402b91a8803b00c400e801e805b035402440298a7a08a2013c7f902010016289802f0009003608c872702ad0016013800d03820014013800d065e4a5c1ae81ac800b009c006825f03820a8400282a2801b00b40068029007e00a402193e50239010e014865f291e0092014c101037a010c1ae80290455010e0d0820b022a4f345e48238807f52f40bb4029837a082c5b38232804f009c12893e50415009e01393cd27ca0092013c027279a08ac08a82390d1e1c2c03a4027a79a00041ae8027005206f40d08bc9022900a61ae93cd004e20cc8bf802900e246aa014d3cd004e4a5c9e68027026a0c12006c00d27ca01ac08a85cd04650036003803f096e15e4014813b195a00fc00693df022a082c002822a801b001c25b85790a6e011c268835d060a21f40d082b90392003475a403f838632b401f93250f5e45fc379870b02ba052408c8007032a022403684b712d100fe02384d100fa0c8c119400d8ac6113c8df93250eae1e943d7842f08ea45dc379870b0e9a1e148ca815d02be01940729487094e1e7437b86d9218e20140ca4007807e001c0068563008a4f34419917f066e000414b8239004e518c03f8064807f01140218115001a00fc003804f279a20b4909883322de01f448c93830a6e1aa41b181848087003401f80070ac6011402784a306164f348c387d100fa13349eb80730d520d8c080804324da094a027c29f010a4f7a021c35f0085012603d801e804705842178022808b00342b180010092004408e80450add01260278007001a0cdc00086610092048c0a384a30f5224649c180a70a6e056c0aa8429084a025c1be8d3280934a5c00340458fa20004003927303821fcc3ac8043066e461c31c863d06be05340808347291201242f34043801a015402280430fa21ef429c8a9d0201010e022800d0086015429c938c808b003402a80450086035403b842f013e14dc04587d12719022e02280d500ee10bc0118161000e0cdc3ac937124e6461c032863d068a291c1a34077808a003402a8043000e01dc3e887d926e249cc3bb806504a2074c9aa8a47029901de251807710020f4c053812311c64a5c12840778cc2238c1284055800e0034149871f053501160038045061632b4547404580ee0942021c00700020a140e0866106161904419882d041a45fc021811328c6456c03283d3150a040409781f08087003400081c10cc20a8c021853721fd010e02180010382001c19b8661105a484c04b81610352272a021c00d0ac600040e08661105a45dc021400d801a00fe00080070382051c94b400d801a00fc0808045282e011c2688007009e011c4b68304809f0a5c0278006808b001c0228297009f2aa4135404582020dac0238435000e17c465c87f72006205408e863b0ae100fe060800701f64a5a006c101000e0cdc022803f01820a9c114800d05ae019409f820d04c619845ea80a0807f001c0808047009e198401f829909a2) (ReplayFast.packedGroup 6 0x5600380030016030400a801b1612074c01391aa802b001c00580c100060054012814923561ebc379815d03960082013c7af0f4e1ddc3e887230a6e3b4401340158016001c06081d30292057437787a723560052001c007048e001c0018035001600340148015025a008438f802d008214dc013836321f20d7442f4003800e00d4005800d01ee000c00d4035800e04cc012800b00620032019c007063100c63308002805f19bc266853d22e500460088b4e805b13349958722805729cc5d940058ece03b41b68005025a0092014c65f0cc20052002c0050219000e9488002801300240014027a766000a012c0050415008e0028b2480430014518401f800a2caa00ec0051665006e0028b06802f00145c740138026293200aca3500270014105800b00d6004c3928b09034a01aa009c003000a082c005806b002619e400a80f70d75005600280030026002c33c820b00d607340f08a6d0a75004e5d3800b00d617345a7400b8a22000a002c003066600149f2802f000e01ac0098015001600143308017151619ac5414017800e002c01781af00d6004c09d8015000a198409581cb1dc63aac8a48a9b0c2e50247724013835e00bc0028007002601ac5d185cd150d004e001802f00160b040098017177209d45e840178026001c002802f0129004e00182c100a20012005cfa3000500160018013000a14440608007166a002c59f82751465004e00180130036002400b401b8006006c37485110182002c00e81d700230044522401d8006002c00d851101822dec13a8a408037000c00986e90a2203040038b4500122d2c0eb91b7169d004e00185110182001c32e921b00162d3c29e944914690016002801707ea004a00bc0030a2203040038b451476072c02c8b0e802b4df4001401380060ddc8da4005a73e0012008c1cb04ea016458c40058006001c28880c1000a2d2c52081cb00b22c52002c0130022000c4f48007027614440608005147a173c7d18ee3148a33643124005800627a4003813b0a2203040e5812d1d563e8c77191a50e76173c73d8ee102920012009c003000e28d41998003000e144406089e9168e002c43f8b4e80230ccc001400d864a0302005d1b70005001e2878002800b2ed429e8bca8007000c0028a47001a001c0bb82510cc220cc8b78f7f0469001e0038055000a0354005800313a228fc2c58589012608bc00e802c8017020c02f400780aa002c0088025002e00444169177222e20cc0038003018e00d45af8013220d00460038003018e00d465e8661052e060c0c6801b1966269c82c400b80aa001c0058661052e00540c1400b80aa002c02580550022001c010814e8017001c0f3828509a2002a00dc0070006031c01a81f10d0a040200bc4d1000e000c06380350306077c330801a802b07045aa81008027040454e85df00b50046003814d0532087c26886610017151400d40038006019432e801f105a1ec4005850280070044001895500ca197400f8013001a000c1ae91870fa2005416188868007001428580650cba003400f80130d1e1ddc01c8371002e08a4176802900062ddc8cc8365073d005e032865d230e1f4400280d527c2001406a801f00ca047450d80368023004c00f801100660a840a6807901f9004600b80110026007c032865d105a445c1b4802b041219bc0134017802e004a008c01106ba007c032865d004605cc5bb40238026007c1b4803a803f015400880650cba00ac00f8011005607440a78065000a004c32e8031043e0d740ec882d22ee4b4401180a7024643fc04d93c480470014008800d0062087c1ae81d9029e00ac0e880650cba20b48bb92d101aa004c05282d1102e1c240878023031e048c05686348047004c02a801103be01940a7802b03a2003432e8031043e0d7440b87090f320764002882d22ee4b4406a83d30046043c8c5818906722a3c0c140239ca6008c22e4031850200c201dc0130b8a019201bc03b018100ce0198013801a00dc1ae82b90026094201bc00d044609440328217000a00340bb80550526197459d826127c20194006801103ee19744169177000a195c06a944f0a8a00dc59c9194807700149f08228806f0044032865d001a05dc0fb8941057100ae2858004802b055c50d806880170054006801106ba002c015817715520ae2015c015060a0054008800b1552005400bc01100160d7403281d9026e06aa00ac0550022019432e800d000a005400b803302ee07dc1518293106620b488b825105e2085c01582910c3e2d7a019c00d002200cc12f8087023900ce032865d0043072434787770e164d5403a81c0802f00340088021008500560218055001a0194018801504460dbc1b8800d0cba1a3c3bb883322de094c14c82230c36018c0a681290066084c00b86830532018c32e80371e8200ec23e8614806f018c23b80ca802f003432e80050a1600a41148003002e4662019c65d001a20b48bb8833000a0914015850b162208a4228800311650056018804300aa019432e8005002a09ac40a8833105a1b448b79177023a085c015831b016e2c442a29391061e0c3422a8067106a4e1a00ac05500ca005401f80550062010c006829306e20dbc00280330a160b4a019c0650cba003441691170d1e1ddc419800505260e7c16a8033052e0e2c15e8b5f0055005601880650cba)) (q (ReplayFast.packedGroup 3 0x4400480c103a614f400785690e522c3a004c027000e001400f802500120f640118003143a00042f78625003900260018001003a001c012801b005d00160048003800e00540018767000e004c00280150266009400583c50019004e0038005002a04cc012836d002500160038021002a000c0024021800e008400a800300160304014800f0ecd00a60038025003a39040aa89d28043005400380ec8037052400d4015800e00549ef8024802b001c00a802127be2c22010c021002a003c013c00b0181008600a8003000e4f7c5a740158d863134009c0070025000e00180150042001c36180248043001c00580310631) (q (ReplayFast.packedGroup 2 0x3132002c0050012001c9f28012800f0044004800702660064195800e80330014004800b0055001e00280110032002c87d800700d5006600388aa802f001c3b34015800e2e9a009c00700310046003800d0049003e0038003000200145e28017173a17dc0058bb2801b4f94004c005000e000c000800b0182) (ReplayFast.packedGroup 1 0x6004400080050cba43ea001c009001600ca000c007000600040068014800f00240018001002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34914 : (runProg 6 (evenMask 217) (s34914,get4 s34914 0) p34914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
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
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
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
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h78 h84 h90 h91 h94 h100 h107 h108 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s34914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,Z7468,(R u1 Z3 1)⟩,⟨(R u65 Z847 65),Z4703,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z5612,Z1757,Z1757⟩,⟨Z2850,Z6901,Z2850,Z2850⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4104 u78 78),(R Z7646 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z5015 u78 78),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5842,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z7046,Z3071,Z3071⟩⟩,⟨⟨Z386,(R Z4318 u91 91),(R Z7842 u116 116),Z386⟩,⟨(R u84 Z1227 84),Z5310,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u43 Z2207 43),Z6731,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3451,Z7176,Z3451,Z3451⟩⟩,⟨⟨(R Z650 u78 78),Z4468,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1588,(R Z5421 u91 91),Z1588,Z1588⟩,⟨(R u57 Z2516 57),(R Z6808 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3641,(R Z7297 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z7516,(R u65 Z26 65)⟩,⟨(R u84 Z891 84),(R Z4930 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1851 100),Z5642,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2888,Z6926,Z2888,Z2888⟩⟩,⟨⟨(R Z297 u78 78),Z4216,(R Z7691 u28 28),(R Z297 u78 78)⟩,⟨(R u94 Z1116 94),(R Z5041 u78 78),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2033,Z5872,Z2033,Z2033⟩,⟨Z3256,Z7067,Z3256,Z3256⟩⟩,⟨⟨Z436,(R Z4352 u91 91),Z436,Z436⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5333 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6750,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3506,(R Z7200 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),Z4571,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,(R (R Z5469 u91 91) u117 117),Z1637,Z1637⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6829 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3692,(R Z7356 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R Z7578 u28 28),(R u1 Z42 1)⟩,⟨(R Z969 u91 91),(R (R Z4949 u78 78) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1899,Z5767,Z1899,Z1899⟩,⟨(R u57 Z2940 57),Z6953,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4258 u90 90),(R (R Z7752 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5209 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2072,Z6325,Z2072,Z2072⟩,⟨Z3331,(R Z7085 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4404,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5374 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2411,Z6767,Z2411,Z2411⟩,⟨Z3551,Z7235,Z3551,Z3551⟩⟩,⟨⟨Z754,Z4640,Z754,Z754⟩,⟨(R u65 Z1692 65),(R (R Z5495 u91 91) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6853,Z2658,Z2658⟩,⟨Z3738,Z7411,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4067 u78 78),Z7615,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z4977 u78 78),Z1023,Z1023⟩,⟨Z1951,(R Z5785 u117 117),Z1951,Z1951⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7006,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4294 u90 90),(R Z7794 u116 116),(R u7 Z339 7)⟩,⟨Z1206,Z5270,Z1206,Z1206⟩,⟨(R u121 Z2128 121),Z6713,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,(R Z7134 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z599,Z4443,Z599,Z599⟩,⟨(R u94 (R (R Z1547 u78 78) u90 90) 94),(R Z5401 u90 90),(R u94 (R (R Z1547 u78 78) u90 90) 94),(R u94 (R (R Z1547 u78 78) u90 90) 94)⟩,⟨(R Z2453 u107 107),Z6787,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3596,Z7259,Z3596,Z3596⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4667,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R Z1734 u36 36),Z5544,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2735,Z6884,Z2735,Z2735⟩,⟨Z3780,Z7438,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3829,Z7478,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4708,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u43 Z1776 43),Z5625,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨Z2860,Z6910,Z2860,Z2860⟩⟩,⟨⟨Z247,(R Z4114 u78 78),Z7654,Z247⟩,⟨Z1088,(R Z5019 u78 78),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z5850,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7051 u116 116),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4330 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R Z5317 u90 90) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u43 Z2214 43) u44 44),Z6736,(R (R u43 Z2214 43) u44 44),(R (R u43 Z2214 43) u44 44)⟩,⟨Z3456,Z7185,Z3456,Z3456⟩⟩,⟨⟨Z657,Z4536,Z657,Z657⟩,⟨(R Z1600 u91 91),(R Z5433 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2541 121),Z6812,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,Z7301,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R (R Z7529 u28 28) u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),(R Z4935 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5712,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6933,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4235,Z7709,(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5046 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u36 36),Z6001,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7071,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z446,(R Z4362 u91 91),Z446,Z446⟩,⟨(R Z1362 u28 28),(R Z5344 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2336,(R Z6754 u28 28),Z2336,Z2336⟩,⟨Z3522,Z7214,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),Z4582,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u94 Z1644 94),(R Z5481 u91 91),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2619,Z6834,Z2619,Z2619⟩,⟨Z3710,Z7367,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3911 u90 90),(R Z7588 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),(R (R Z4953 u78 78) u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1921 u117 117),Z5772,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2947 57),Z6973,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4263 u90 90),(R (R Z7757 u28 28) u116 116),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5216 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2080,(R Z6409 u28 28),Z2080,Z2080⟩,⟨Z3339,(R Z7097 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z4415,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R u94 Z1475 94),(R (R Z5378 u90 90) u117 117),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2429,Z6772,Z2429,Z2429⟩,⟨Z3568,Z7241,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z770 12),Z4648,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1700 65),(R Z5501 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),(R Z6861 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3754,Z7415,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4080 u78 78),(R Z7621 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R Z4985 u78 78),Z1041,Z1041⟩,⟨(R (R Z1971 u110 110) u118 118),Z5818,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7022,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4300 u90 90) u117 117),Z7820,(R u7 Z343 7)⟩,⟨Z1212,Z5275,Z1212,Z1212⟩,⟨(R (R Z2157 u44 44) u46 46),Z6717,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3386,Z7146,Z3386,Z3386⟩⟩,⟨⟨Z615,Z4451,Z615,Z615⟩,⟨Z1557,(R Z5405 u90 90),Z1557,Z1557⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6793,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3611,(R Z7270 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z811,Z4672,Z811,Z811⟩,⟨(R u100 Z1739 100),Z5564,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6888,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3794,(R Z7445 u28 28),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,Z7495,(R u1 Z17 1)⟩,⟨Z871,(R Z4720 u117 117),Z871,Z871⟩,⟨(R Z1788 u36 36),Z5632,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2873 u117 117),Z6917,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨Z268,(R Z4120 u78 78),(R Z7665 u116 116),Z268⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5032 u78 78) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z5859 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3211,Z7056,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z418 65),(R Z4339 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R (R Z5322 u90 90) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6740,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3475,Z7191,Z3475,Z3475⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4546,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1604 u91 91),(R (R Z5439 u91 91) u117 117),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2560,Z6818,Z2560,Z2560⟩,⟨Z3666,(R Z7322 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7550 u116 116),(R u65 Z34 65)⟩,⟨Z932,(R (R Z4939 u78 78) u90 90),Z932,Z932⟩,⟨Z1874,(R Z5734 u117 117),Z1874,Z1874⟩,⟨(R (R Z2928 u118 118) u128 128),Z6938,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4245,(R Z7721 u116 116),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R (R Z5053 u78 78) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z6057,Z2058,Z2058⟩,⟨Z3319,Z7075,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z455 12),(R Z4368 u91 91),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1366 u28 28),(R Z5350 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6758,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3528,Z7219,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z739 71),Z4587,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R Z5487 u91 91),Z1659,Z1659⟩,⟨Z2632,(R Z6839 u28 28),Z2632,Z2632⟩,⟨Z3716,Z7383,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3966,(R Z7592 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R (R Z4959 u78 78) u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,Z5777,Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z6983,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4275 u90 90),(R Z7767 u28 28),(R u71 Z331 71)⟩,⟨Z1182,Z5233,Z1182,Z1182⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6545 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3353,Z7112,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4426,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1484,(R Z5390 u90 90),Z1484,Z1484⟩,⟨Z2437,(R Z6777 u116 116),Z2437,Z2437⟩,⟨Z3574,(R Z7248 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u12 Z776 12),Z4654,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1706,(R Z5507 u91 91),Z1706,Z1706⟩,⟨Z2668,(R Z6867 u116 116),Z2668,Z2668⟩,⟨Z3759,Z7420,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4091 u78 78),Z7631,(R (R Z164 u20 20) u36 36)⟩,⟨Z1049,(R Z4990 u78 78),Z1049,Z1049⟩,⟨(R (R Z1976 u110 110) u118 118),Z5826,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z3031 57),Z7038,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4307 u90 90),(R Z7825 u116 116),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),Z5290,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2164 108),(R Z6721 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3434,(R Z7156 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z625,(R Z4456 u117 117),Z625,Z625⟩,⟨Z1563,(R Z5409 u90 90),Z1563,Z1563⟩,⟨(R u108 Z2485 108),Z6797,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3616,Z7280,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z821 1),Z4686,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1746,(R Z5582 u117 117),Z1746,Z1746⟩,⟨Z2826,Z6892,Z2826,Z2826⟩,⟨Z3801,(R Z7450 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7506,(R u65 Z21 65)⟩,⟨Z883,(R (R Z4921 u78 78) u90 90),Z883,Z883⟩,⟨(R u100 Z1845 100),Z5637,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2877 u117 117),(R Z6922 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z289,(R Z4195 u91 91),(R Z7676 u116 116),Z289⟩,⟨(R u94 Z1107 94),(R Z5037 u78 78),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2022 71),Z5866,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7060,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4344 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,(R (R Z5326 u90 90) u91 91),Z1296,Z1296⟩,⟨Z2313,Z6745,Z2313,Z2313⟩,⟨Z3498,Z7195,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),Z4560,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5465 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u54 54),Z6823,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3677,Z7337,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7567,(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R (R Z4945 u78 78) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,Z5750,Z1893,Z1893⟩,⟨(R u57 Z2935 57),Z6943,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4252,(R Z7738 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5198 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2068 100),Z6245,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3325,(R Z7080 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4392,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1459,(R Z5368 u90 90),Z1459,Z1459⟩,⟨(R u43 Z2402 43),Z6763,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3545,(R Z7228 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z746 71),Z4628,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1669 1),(R Z5491 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2652,(R Z6845 u28 28),Z2652,Z2652⟩,⟨Z3724,(R Z7401 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4059 u78 78) u90 90),Z7599,(R u65 Z71 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4964 u78 78) u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5781,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6995 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4286 u90 90),(R Z7780 u116 116),(R u7 Z335 7)⟩,⟨Z1198,Z5258,Z1198,Z1198⟩,⟨(R u121 Z2115 121),(R Z6665 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3373,Z7122,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z551 12),Z4432,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1499 u125 125),(R Z5395 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2449 u107 107),Z6782,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3591,(R Z7252 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z794,(R Z4659 u117 117),Z794,Z794⟩,⟨Z1729,Z5514,Z1729,Z1729⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6872 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3764,Z7428,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4096 u78 78),Z7637,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5010 u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),Z5837,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3045 121),Z7042,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4312 u90 90),Z7834,(R u71 Z367 71)⟩,⟨Z1223,Z5298,Z1223,Z1223⟩,⟨(R u43 Z2200 43),Z6726,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3445,Z7162,Z3445,Z3445⟩⟩,⟨⟨Z644,Z4463,Z644,Z644⟩,⟨Z1577,(R Z5415 u90 90),Z1577,Z1577⟩,⟨(R (R Z2504 u110 110) u128 128),Z6803,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3620,Z7293,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z830 1),(R Z4695 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1752 100),Z5606,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2833,Z6896,Z2833,Z2833⟩,⟨Z3808,Z7455,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,Z7474,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4704,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,(R Z5613 u117 117),Z1758,Z1758⟩,⟨Z2856,Z6902,Z2856,Z2856⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4106 u78 78) u117 117),(R Z7647 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z5016 u78 78),Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z5846,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7047,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z387,(R Z4319 u91 91),(R Z7846 u116 116),Z387⟩,⟨Z1228,Z5312,Z1228,Z1228⟩,⟨(R (R u43 Z2210 43) u44 44),Z6732,(R (R u43 Z2210 43) u44 44),(R (R u43 Z2210 43) u44 44)⟩,⟨Z3452,Z7179,Z3452,Z3452⟩⟩,⟨⟨Z651,Z4524,Z651,Z651⟩,⟨Z1589,(R Z5423 u91 91),Z1589,Z1589⟩,⟨(R u57 Z2518 57),Z6809,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,Z7298,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R Z7522 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R Z4931 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5648 u117 117),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2897,Z6927,Z2897,Z2897⟩⟩,⟨⟨(R Z298 u78 78),Z4224,(R Z7692 u28 28),(R Z298 u78 78)⟩,⟨(R u94 Z1119 94),(R Z5042 u78 78),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2044,Z5961,Z2044,Z2044⟩,⟨Z3257,Z7068,Z3257,Z3257⟩⟩,⟨⟨Z440,(R (R Z4356 u91 91) u117 117),Z440,Z440⟩,⟨Z1352,(R Z5338 u90 90),Z1352,Z1352⟩,⟨(R Z2321 u61 61),Z6751,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3517,Z7201,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),(R Z4574 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,(R Z5470 u91 91),Z1638,Z1638⟩,⟨(R (R Z2611 u118 118) u122 122),Z6830,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3696,(R Z7359 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,Z7579,(R u1 Z43 1)⟩,⟨(R u84 Z997 84),(R (R Z4950 u78 78) u90 90),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,Z5768,Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z6961 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4259 u90 90),(R Z7753 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z5211 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2073 100),Z6329,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3333,Z7089,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z496 12),(R Z4407 u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5375 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u43 Z2412 43),Z6768,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3563,Z7237,Z3563,Z3563⟩⟩,⟨⟨Z758,Z4643,Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z5497 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z6855,Z2659,Z2659⟩,⟨Z3739,Z7412,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4068 u78 78),(R Z7616 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R Z4981 u78 78),Z1032,Z1032⟩,⟨Z1954,Z5786,Z1954,Z1954⟩,⟨Z3018,Z7010,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z340 7),(R Z4295 u90 90),(R Z7806 u116 116),(R u7 Z340 7)⟩,⟨(R Z1207 u20 20),Z5271,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2131 u107 107),Z6714,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3382,(R (R Z7135 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z602,Z4446,Z602,Z602⟩,⟨Z1553,(R Z5402 u90 90),Z1553,Z1553⟩,⟨Z2454,Z6788,Z2454,Z2454⟩,⟨Z3608,Z7262,Z3608,Z3608⟩⟩,⟨⟨(R Z808 u78 78),Z4668,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1735 u36 36),Z5549,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2738,Z6885,Z2738,Z2738⟩,⟨Z3782,Z7441,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R Z7481 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z4712 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1777,Z5629,Z1777,Z1777⟩,⟨Z2868,Z6911,Z2868,Z2868⟩⟩,⟨⟨Z261,(R Z4115 u78 78),Z7659,Z261⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5020 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z5852,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u108 Z3107 108),Z7053,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4331 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R (R Z5319 u90 90) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6737,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3458,Z7188,Z3458,Z3458⟩⟩,⟨⟨Z663,(R Z4540 u117 117),Z663,Z663⟩,⟨(R Z1601 u91 91),(R Z5435 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u121 Z2542 121),Z6813,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,Z7302,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7533,(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R Z4936 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5713 u117 117),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2914,Z6934,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z306 7),Z4236,Z7712,(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R (R Z5047 u78 78) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u36 36),Z6005,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7072 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4364 u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1363 u28 28),(R Z5346 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,Z6755,Z2339,Z2339⟩,⟨Z3524,Z7215,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),Z4583,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u94 Z1646 94),(R (R Z5484 u91 91) u117 117),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2620,Z6836,Z2620,Z2620⟩,⟨Z3712,Z7371,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3935,(R Z7589 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),(R (R Z4955 u78 78) u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1922 u117 117),Z5773,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6974,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4264 u90 90),(R (R Z7761 u28 28) u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R (R Z5218 u91 91) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6425,Z2083,Z2083⟩,⟨Z3341,Z7101,Z3341,Z3341⟩⟩,⟨⟨(R u43 Z509 43),Z4416,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u94 Z1476 94),(R Z5379 u90 90),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2430,Z6773,Z2430,Z2430⟩,⟨Z3569,Z7242,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z771 12),Z4650,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1701 65),(R Z5502 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),Z6863,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3756,Z7416,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4082 u78 78),Z7622,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R Z4986 u78 78),Z1044,Z1044⟩,⟨(R Z1972 u110 110),Z5820,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3022 57),Z7024,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4302 u90 90),(R Z7821 u116 116),(R u7 Z344 7)⟩,⟨(R u84 Z1213 84),Z5276,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6718,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3388,Z7147,Z3388,Z3388⟩⟩,⟨⟨Z620,Z4452,Z620,Z620⟩,⟨Z1559,(R Z5406 u90 90),Z1559,Z1559⟩,⟨(R (R Z2478 u46 46) u64 64),Z6794,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3613,Z7272,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),Z4676,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1741 100),Z5570,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6889,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3795,(R Z7446 u28 28),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,Z7496,(R u1 Z18 1)⟩,⟨Z873,Z4724,Z873,Z873⟩,⟨(R u100 Z1794 100),Z5633,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2874 u117 117),Z6918,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z269,(R Z4190 u90 90),Z7667,Z269⟩,⟨Z1103,(R Z5033 u78 78),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5860,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3231,Z7057,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),(R Z4340 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z6741,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3488,(R Z7192 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4547,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1605 u91 91),(R Z5441 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2576,(R Z6819 u28 28),Z2576,Z2576⟩,⟨Z3668,Z7326,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z7552,Z35⟩,⟨(R Z938 u20 20),(R (R Z4941 u78 78) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1877,Z5736,Z1877,Z1877⟩,⟨(R (R Z2929 u116 116) u128 128),Z6939,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4246,Z7722,(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z5054 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,Z6089,Z2059,Z2059⟩,⟨Z3321,Z7076,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z456 12),Z4371,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u84 Z1438 84),(R Z5351 u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6759,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3530,Z7221,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z740 71),Z4588,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R Z5488 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2633,(R Z6841 u28 28),Z2633,Z2633⟩,⟨Z3718,Z7385,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4055 u78 78),(R Z7594 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),(R (R Z4960 u78 78) u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,Z5778,Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z6986,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4276 u90 90),(R (R Z7768 u28 28) u116 116),(R u71 Z332 71)⟩,⟨Z1184,Z5236,Z1184,Z1184⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6597,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3357,Z7113,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4428,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1485,(R Z5391 u90 90),Z1485,Z1485⟩,⟨Z2441,Z6779,Z2441,Z2441⟩,⟨Z3575,(R Z7249 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u12 Z777 12),Z4655,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1712,(R Z5508 u91 91),Z1712,Z1712⟩,⟨Z2671,Z6868,Z2671,Z2671⟩,⟨Z3760,Z7423,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4092 u78 78),(R Z7633 u28 28),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1050,(R Z5006 u78 78),Z1050,Z1050⟩,⟨Z1977,Z5827,Z1977,Z1977⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7039,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4308 u90 90),(R Z7830 u116 116),(R u71 Z364 71)⟩,⟨(R u84 Z1220 84),(R Z5294 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2166 108),Z6722,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3439,Z7158,Z3439,Z3439⟩⟩,⟨⟨Z637,Z4458,Z637,Z637⟩,⟨Z1564,(R Z5410 u90 90),Z1564,Z1564⟩,⟨(R u108 Z2487 108),Z6799,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3617,(R Z7281 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z823 1),Z4687,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1749 100),Z5584,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2827,Z6893,Z2827,Z2827⟩,⟨Z3803,(R (R Z7451 u28 28) u116 116),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,Z7507,(R u65 Z22 65)⟩,⟨Z884,(R Z4924 u78 78),Z884,Z884⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5638,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2878,Z6923,Z2878,Z2878⟩⟩,⟨⟨(R Z294 u78 78),(R Z4196 u91 91),Z7677,(R Z294 u78 78)⟩,⟨Z1108,(R (R Z5038 u78 78) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z5868,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7061,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4347 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5327 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6746 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,Z7196,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),Z4562,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5466 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z6824,Z2596,Z2596⟩,⟨Z3689,Z7344,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R Z7568 u28 28),(R u1 Z39 1)⟩,⟨Z943,(R (R Z4946 u78 78) u90 90),Z943,Z943⟩,⟨Z1894,Z5752,Z1894,Z1894⟩,⟨(R u57 Z2936 57),(R Z6944 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4254 u90 90) u91 91),(R Z7742 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5202 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2069 100),Z6281,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3326,Z7081,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4396,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1461,(R (R Z5369 u90 90) u117 117),Z1461,Z1461⟩,⟨Z2404,Z6764,Z2404,Z2404⟩,⟨Z3546,Z7229,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z748 71),Z4631,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5492 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,(R Z6847 u28 28),Z2655,Z2655⟩,⟨Z3733,Z7405,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4060 u78 78) u90 90),Z7606,Z88⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4969 u78 78),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5782,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4288 u90 90),Z7782,(R u7 Z336 7)⟩,⟨Z1202,Z5261,Z1202,Z1202⟩,⟨(R u121 Z2117 121),Z6677,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,(R Z7130 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z557 12),Z4438,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5396 u90 90),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R Z2450 u107 107),(R Z6783 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3593,(R Z7254 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z804,Z4664,Z804,Z804⟩,⟨Z1730,Z5519,Z1730,Z1730⟩,⟨(R (R Z2691 u20 20) u36 36),Z6873,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3775,Z7433,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4099 u78 78),Z7640,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5011 u78 78),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1987 7),Z5838,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),(R Z7043 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4314 u91 91),(R Z7835 u116 116),(R u71 Z368 71)⟩,⟨Z1224,Z5301,Z1224,Z1224⟩,⟨(R u43 Z2202 43),Z6728,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3446,(R Z7170 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z646 u78 78),Z4464,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1578,(R Z5416 u90 90),Z1578,Z1578⟩,⟨Z2507,Z6805,Z2507,Z2507⟩,⟨Z3632,Z7294,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z840 65),(R Z4696 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1754 100),Z5609,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2836,Z6898,Z2836,Z2836⟩,⟨Z3809,Z7462,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,Z7476,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4706,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z5615,Z1763,Z1763⟩,⟨Z2858,Z6904,Z2858,Z2858⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4107 u78 78) u117 117),(R (R Z7650 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R Z5017 u78 78) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z5848 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7048,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4320 u91 91),(R Z7852 u116 116),(R u1 Z389 1)⟩,⟨Z1232,(R (R Z5313 u90 90) u91 91),Z1232,Z1232⟩,⟨(R (R u43 Z2212 43) u44 44),Z6733,(R (R u43 Z2212 43) u44 44),(R (R u43 Z2212 43) u44 44)⟩,⟨Z3454,Z7181,Z3454,Z3454⟩⟩,⟨⟨Z653,Z4528,Z653,Z653⟩,⟨Z1594,(R Z5424 u91 91),Z1594,Z1594⟩,⟨(R u57 Z2521 57),Z6810,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3644,Z7299,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7524 u28 28),(R u65 Z28 65)⟩,⟨Z897,(R Z4932 u78 78),Z897,Z897⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5650,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6929,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4228,(R Z7696 u28 28),(R u7 Z302 7)⟩,⟨(R Z1125 u118 118),(R (R Z5043 u78 78) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2045,Z5969,Z2045,Z2045⟩,⟨(R (R Z3258 u125 125) u128 128),Z7069,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4359 u91 91),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1355,(R Z5341 u90 90),Z1355,Z1355⟩,⟨Z2332,Z6752,Z2332,Z2332⟩,⟨Z3519,(R Z7205 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R Z4575 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R Z5471 u91 91),Z1640,Z1640⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6832,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3707,(R (R Z7360 u28 28) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,Z7582,(R u1 Z44 1)⟩,⟨(R u84 Z998 84),(R (R Z4951 u78 78) u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1919,(R Z5770 u117 117),Z1919,Z1919⟩,⟨(R u57 Z2945 57),Z6965,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4260 u90 90),(R Z7754 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5212 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2075 100),Z6337,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3335,Z7090,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z499 12),(R Z4408 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5376 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u43 Z2413 43),(R Z6769 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3564,Z7239,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z764 12),Z4644,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u65 Z1695 65),(R Z5498 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),Z6856,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3741,(R Z7413 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4071 u78 78),Z7618,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1036,(R Z4983 u78 78),Z1036,Z1036⟩,⟨Z1957,Z5787,Z1957,Z1957⟩,⟨(R u57 Z3019 57),(R Z7014 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4296 u90 90),(R Z7815 u116 116),(R u7 Z341 7)⟩,⟨(R Z1208 u20 20),Z5272,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2136,Z6715,Z2136,Z2136⟩,⟨Z3384,(R Z7136 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z605,Z4447,Z605,Z605⟩,⟨Z1554,(R Z5403 u90 90),Z1554,Z1554⟩,⟨Z2463,Z6790,Z2463,Z2463⟩,⟨Z3609,Z7265,Z3609,Z3609⟩⟩,⟨⟨(R Z809 u76 76),Z4670,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1736 u36 36),Z5550,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6886,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3783,(R Z7442 u116 116),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R Z7491 u28 28),(R u1 Z14 1)⟩,⟨Z864,(R Z4715 u117 117),Z864,Z864⟩,⟨(R u43 Z1779 43),Z5630,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2869,(R Z6915 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z265,(R Z4116 u78 78),Z7660,Z265⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5029 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z5855,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7054,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4332 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1244 57),(R (R Z5320 u90 90) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2280 108),(R Z6738 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3469,Z7189,Z3469,Z3469⟩⟩,⟨⟨(R Z673 u30 30),Z4544,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1602 u91 91),(R Z5436 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 Z2547 121),Z6815,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7314,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,Z7546,(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4937 u78 78) u90 90) u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5715,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z6936 u28 28),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4240 u117 117),Z7718,(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z5049 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2056 u36 36),Z6029,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3317,Z7073,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z453 12),(R Z4366 u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1364 u28 28),(R Z5347 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6756,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3525,Z7216,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z733 71),Z4584,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1649,(R Z5485 u91 91),Z1649,Z1649⟩,⟨Z2623,(R Z6837 u116 116),Z2623,Z2623⟩,⟨Z3713,(R Z7375 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3947,(R Z7590 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),(R (R Z4956 u78 78) u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1923 u117 117),Z5774,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4272 u90 90),(R Z7762 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5220 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6457,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3351,Z7104,Z3351,Z3351⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4419,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u94 Z1479 94),(R Z5380 u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2431,Z6774,Z2431,Z2431⟩,⟨Z3570,Z7245,Z3570,Z3570⟩⟩,⟨⟨Z774,Z4651,Z774,Z774⟩,⟨(R u65 Z1703 65),(R (R Z5504 u91 91) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),Z6864,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3757,Z7417,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z141,(R Z4083 u78 78),Z7624,Z141⟩,⟨Z1046,(R (R Z4987 u78 78) u117 117),Z1046,Z1046⟩,⟨(R (R Z1974 u110 110) u118 118),Z5821,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3029 57),(R Z7025 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4303 u90 90),Z7822,(R u71 Z361 71)⟩,⟨(R u84 Z1215 84),Z5285,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2161 u46 46),Z6719,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3390,(R Z7150 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z621,(R Z4454 u117 117),Z621,Z621⟩,⟨Z1560,(R Z5407 u90 90),Z1560,Z1560⟩,⟨(R (R Z2479 u44 44) u64 64),Z6795,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3614,(R Z7276 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z817 1),(R Z4678 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,Z5571,Z1743,Z1743⟩,⟨(R Z2745 u61 61),Z6890,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3799,(R Z7447 u28 28),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,Z7503,(R u65 Z19 65)⟩,⟨Z881,Z4728,Z881,Z881⟩,⟨(R u100 Z1797 100),(R Z5634 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2875 u117 117),Z6919,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z270,(R Z4191 u90 90),Z7673,Z270⟩,⟨(R u94 Z1104 94),(R Z5034 u78 78),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2019 71),Z5862,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7058 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4342 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5324 u90 90) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6742,Z2295,Z2295⟩,⟨Z3489,Z7193,Z3489,Z3489⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4548,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,(R Z5454 u91 91),Z1606,Z1606⟩,⟨(R Z2581 u54 54),Z6820,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3670,(R Z7333 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R Z7555 u116 116),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R (R Z4942 u78 78) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,Z5741,Z1879,Z1879⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6940,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4247,(R Z7734 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5056 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2062 100),Z6173,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3322,Z7077,Z3322,Z3322⟩⟩,⟨⟨Z459,Z4372,Z459,Z459⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5363 u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2347 u125 125),Z6761,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3531,Z7224,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z742 71),Z4623,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5489 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2634,(R Z6842 u28 28),Z2634,Z2634⟩,⟨Z3719,(R Z7386 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4056 u78 78),(R (R Z7595 u28 28) u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z1013 84),(R (R (R Z4962 u78 78) u91 91) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,(R Z5779 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R Z6992 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4283 u90 90),Z7770,(R u71 Z333 71)⟩,⟨Z1196,Z5237,Z1196,Z1196⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6641,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3359,(R Z7116 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z547 12),Z4430,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1487,(R (R Z5393 u90 90) u117 117),Z1487,Z1487⟩,⟨Z2443,Z6780,Z2443,Z2443⟩,⟨Z3579,(R Z7250 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z778,Z4656,Z778,Z778⟩,⟨Z1718,Z5511,Z1718,Z1718⟩,⟨Z2677,Z6869,Z2677,Z2677⟩,⟨Z3762,Z7426,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4094 u78 78),Z7634,(R u100 (R u84 Z186 84) 100)⟩,⟨Z1060,(R Z5007 u78 78),Z1060,Z1060⟩,⟨(R u7 Z1981 7),Z5831,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),Z7040,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4310 u90 90),Z7831,(R u71 Z365 71)⟩,⟨(R u84 Z1221 84),Z5296,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2177 108),Z6724,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3441,Z7160,Z3441,Z3441⟩⟩,⟨⟨Z638,Z4461,Z638,Z638⟩,⟨Z1566,(R (R Z5413 u90 90) u117 117),Z1566,Z1566⟩,⟨Z2489,Z6800,Z2489,Z2489⟩,⟨Z3618,Z7282,Z3618,Z3618⟩⟩,⟨⟨(R u1 Z825 1),Z4688,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1750 100),Z5586,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2830,Z6894,Z2830,Z2830⟩,⟨Z3805,Z7453,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7512 u28 28),(R u65 Z23 65)⟩,⟨(R Z885 u20 20),(R Z4926 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1848 100),(R Z5639 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2884,Z6924,Z2884,Z2884⟩⟩,⟨⟨(R Z295 u78 78),Z4200,(R Z7688 u28 28),(R Z295 u78 78)⟩,⟨(R u94 Z1113 94),(R Z5039 u78 78),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2030,(R Z5869 u117 117),Z2030,Z2030⟩,⟨(R Z3237 u61 61),Z7062,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4348 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5330 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6748,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,Z7197,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),Z4567,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5467 u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6826,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3690,Z7347,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,Z7572,(R u1 Z40 1)⟩,⟨(R u84 Z947 84),(R (R Z4947 u78 78) u90 90),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1897,Z5762,Z1897,Z1897⟩,⟨(R u57 Z2937 57),Z6950,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4255 u90 90) u91 91),(R Z7748 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R (R Z5204 u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2070,Z6305,Z2070,Z2070⟩,⟨Z3327,Z7083,Z3327,Z3327⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4399,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1464,(R Z5371 u90 90),Z1464,Z1464⟩,⟨(R u43 Z2407 43),Z6765,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3547,Z7230,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z749 71),Z4632,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),(R Z5493 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2656,Z6849,Z2656,Z2656⟩,⟨Z3735,Z7406,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4063 u78 78) u91 91),Z7609,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4971 u78 78),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5783 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6999 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4290 u90 90),Z7784,(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),Z5266,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),Z6685,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,(R Z7131 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4439,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5397 u90 90),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2451,Z6784,Z2451,Z2451⟩,⟨Z3594,(R (R Z7255 u28 28) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4665,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1731,Z5520,Z1731,Z1731⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6876 u116 116),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3776,Z7435,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4100 u78 78),(R Z7643 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5013 u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),(R Z5839 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),Z7044,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4315 u91 91),Z7836,(R u71 Z369 71)⟩,⟨(R u84 Z1225 84),(R Z5308 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 Z2204 43),(R Z6729 u116 116),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3447,(R Z7172 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R Z647 u78 78),Z4466,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1579,(R Z5417 u90 90),Z1579,Z1579⟩,⟨(R u57 Z2509 57),Z6806,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,Z7295,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z843 65),Z4699,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z5610,Z1755,Z1755⟩,⟨Z2847,(R Z6899 u116 116),Z2847,Z2847⟩,⟨Z3818,Z7463,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R Z7477 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4707,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z5616,Z1765,Z1765⟩,⟨Z2859,Z6906,Z2859,Z2859⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4108 u78 78) u117 117),Z7653,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5018 u78 78),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z5849 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7050,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4328 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R (R Z5314 u90 90) u91 91),Z1235,Z1235⟩,⟨(R (R u43 Z2213 43) u44 44),Z6735,(R (R u43 Z2213 43) u44 44),(R (R u43 Z2213 43) u44 44)⟩,⟨Z3455,Z7182,Z3455,Z3455⟩⟩,⟨⟨Z654,Z4532,Z654,Z654⟩,⟨Z1595,(R Z5429 u91 91),Z1595,Z1595⟩,⟨(R u121 Z2535 121),Z6811,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,Z7300,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R Z7525 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),(R (R Z4933 u78 78) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1857 100),Z5652,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6932,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4232,Z7699,(R u7 Z304 7)⟩,⟨Z1129,(R Z5045 u78 78),Z1129,Z1129⟩,⟨(R Z2052 u36 36),Z5977,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7070,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4360 u91 91),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1358,(R Z5342 u90 90),Z1358,Z1358⟩,⟨Z2334,Z6753,Z2334,Z2334⟩,⟨Z3521,Z7209,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R Z4576 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u94 Z1643 94),(R Z5472 u91 91),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2613,Z6833,Z2613,Z2613⟩,⟨Z3708,Z7364,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,Z7585,(R u1 Z45 1)⟩,⟨(R u84 Z999 84),(R (R Z4952 u78 78) u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1920 u117 117),Z5771,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2946 57),(R Z6972 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4262 u90 90),(R Z7756 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5214 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,Z6377,Z2076,Z2076⟩,⟨Z3337,(R Z7093 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z4411,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R u94 Z1474 94),(R Z5377 u90 90),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2425,Z6770,Z2425,Z2425⟩,⟨Z3566,Z7240,Z3566,Z3566⟩⟩,⟨⟨(R u12 Z765 12),Z4646,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u65 Z1698 65),(R (R Z5499 u91 91) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),Z6857,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3750,Z7414,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4072 u78 78),Z7620,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R Z4984 u78 78),Z1038,Z1038⟩,⟨Z1963,Z5788,Z1963,Z1963⟩,⟨(R u57 Z3020 57),Z7019,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4298 u90 90) u117 117),Z7818,(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),(R Z5273 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2145,Z6716,Z2145,Z2145⟩,⟨Z3385,Z7139,Z3385,Z3385⟩⟩,⟨⟨Z609,Z4450,Z609,Z609⟩,⟨Z1555,(R (R Z5404 u90 90) u117 117),Z1555,Z1555⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6791 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3610,Z7266,Z3610,Z3610⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4671,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R Z1738 u36 36),Z5563,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6887,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3789,(R Z7444 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,Z7494,(R u1 Z15 1)⟩,⟨Z869,(R Z4716 u117 117),Z869,Z869⟩,⟨(R u43 Z1782 43),Z5631,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R Z2872 u117 117),Z6916,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨Z267,(R Z4119 u78 78),Z7661,Z267⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5030 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R Z5858 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7055,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4338 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R (R Z5321 u90 90) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6739,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3472,Z7190,Z3472,Z3472⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4545,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1603,(R Z5437 u91 91),Z1603,Z1603⟩,⟨(R Z2556 u117 117),Z6817,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3665,Z7321,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,Z7547,(R u65 Z33 65)⟩,⟨Z917,(R (R Z4938 u78 78) u90 90),Z917,Z917⟩,⟨Z1871,Z5716,Z1871,Z1871⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6937,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),Z4244,Z7720,(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),(R (R Z5052 u78 78) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2057 100),Z6041,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3318,Z7074,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z454 12),(R Z4367 u91 91),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1365 u28 28),(R (R Z5348 u90 90) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6757,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3527,(R Z7217 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z736 71),Z4586,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1657 u128 128),(R Z5486 u91 91),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2629,Z6838,Z2629,Z2629⟩,⟨Z3715,Z7377,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3955,(R Z7591 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),(R (R Z4958 u78 78) u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1924,(R Z5775 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z6979,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4274 u90 90),(R (R Z7766 u28 28) u116 116),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z5224,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6497,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z7107,Z3352,Z3352⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4420,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u94 Z1481 94),(R Z5381 u90 90),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2435,Z6776,Z2435,Z2435⟩,⟨Z3572,(R Z7246 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z775 12),Z4652,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1704 65),(R Z5506 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2667,Z6866,Z2667,Z2667⟩,⟨Z3758,Z7418,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4084 u78 78),(R Z7630 u116 116),(R u12 Z152 12)⟩,⟨Z1047,(R Z4989 u78 78),Z1047,Z1047⟩,⟨(R (R Z1975 u110 110) u118 118),Z5823,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7037,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4306 u90 90),Z7824,(R u71 Z362 71)⟩,⟨Z1217,(R Z5288 u117 117),Z1217,Z1217⟩,⟨(R (R Z2162 u44 44) u46 46),Z6720,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3433,Z7152,Z3433,Z3433⟩⟩,⟨⟨Z623,(R Z4455 u117 117),Z623,Z623⟩,⟨Z1562,(R (R Z5408 u90 90) u117 117),Z1562,Z1562⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6796 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3615,Z7278,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z819 1),(R Z4680 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1744,Z5575,Z1744,Z1744⟩,⟨Z2825,(R Z6891 u28 28),Z2825,Z2825⟩,⟨Z3800,(R Z7448 u28 28),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,Z7505,(R u65 Z20 65)⟩,⟨Z882,Z4732,Z882,Z882⟩,⟨(R Z1817 u107 107),Z5636,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2876,Z6920,Z2876,Z2876⟩⟩,⟨⟨Z271,(R Z4192 u90 90),Z7675,Z271⟩,⟨Z1105,(R Z5036 u78 78),Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R Z5864 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7059,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4343 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5325 u90 90) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2310,Z6743,Z2310,Z2310⟩,⟨Z3491,Z7194,Z3491,Z3491⟩⟩,⟨⟨Z705,Z4559,Z705,Z705⟩,⟨Z1614,(R Z5462 u91 91),Z1614,Z1614⟩,⟨(R Z2582 u54 54),Z6822,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3675,Z7334,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R Z7559 u116 116),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R (R Z4944 u78 78) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1885,(R Z5748 u117 117),Z1885,Z1885⟩,⟨(R u57 Z2933 57),Z6941,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4248,(R Z7735 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5197 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2067 100),Z6209,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3323,Z7079,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4384,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1447,(R Z5367 u90 90),Z1447,Z1447⟩,⟨Z2401,(R Z6762 u116 116),Z2401,Z2401⟩,⟨Z3534,Z7227,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z745 71),Z4624,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),(R (R Z5490 u91 91) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2651,(R Z6843 u28 28),Z2651,Z2651⟩,⟨Z3722,Z7398,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4058 u78 78) u90 90),(R Z7596 u28 28),(R u65 Z70 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4963 u78 78) u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1937,Z5780,Z1937,Z1937⟩,⟨(R u121 Z2963 121),(R Z6994 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R Z4284 u90 90),Z7776,Z334⟩,⟨Z1197,Z5245,Z1197,Z1197⟩,⟨(R u57 Z2100 57),Z6661,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3372,(R Z7118 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z548 12),Z4431,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1490,(R Z5394 u90 90),Z1490,Z1490⟩,⟨(R Z2448 u107 107),Z6781,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3589,(R Z7251 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z782,(R Z4658 u117 117),Z782,Z782⟩,⟨Z1720,Z5513,Z1720,Z1720⟩,⟨(R Z2688 u20 20),Z6871,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3763,Z7427,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,(R Z4095 u78 78),Z7636,Z194⟩,⟨Z1070,(R (R Z5008 u78 78) u117 117),Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R Z5833 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7041,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4311 u90 90),(R Z7832 u116 116),(R u71 Z366 71)⟩,⟨Z1222,Z5297,Z1222,Z1222⟩,⟨(R (R Z2187 u110 110) u122 122),Z6725,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3443,(R Z7161 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z641,Z4462,Z641,Z641⟩,⟨Z1574,(R (R Z5414 u90 90) u117 117),Z1574,Z1574⟩,⟨(R u108 Z2498 108),Z6801,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3619,(R Z7292 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z827 1),Z4692,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1751 100),Z5598,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2831,Z6895,Z2831,Z2831⟩,⟨Z3806,Z7454,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,Z7513,(R u65 Z25 65)⟩,⟨(R Z887 u20 20),(R Z4927 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5641,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2885,Z6925,Z2885,Z2885⟩⟩,⟨⟨Z296,Z4204,(R Z7690 u28 28),Z296⟩,⟨Z1114,(R Z5040 u78 78),Z1114,Z1114⟩,⟨Z2032,(R Z5871 u117 117),Z2032,Z2032⟩,⟨Z3254,Z7063,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z431 65),(R Z4350 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),(R Z5332 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6749,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,Z7199,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),Z4570,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5468 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6828,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3691,Z7350,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,Z7575,(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R (R (R Z4948 u78 78) u90 90) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1898,Z5766,Z1898,Z1898⟩,⟨(R u57 Z2939 57),Z6952,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4256 u90 90) u91 91),(R Z7751 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z5206 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,(R Z6309 u28 28),Z2071,Z2071⟩,⟨Z3328,Z7084,Z3328,Z3328⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4403,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5372 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u43 Z2408 43),Z6766,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3550,Z7232,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z751 71),(R Z4636 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R Z5494 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,Z6850,Z2657,Z2657⟩,⟨Z3737,Z7408,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4064 u78 78) u91 91),Z7612,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4972 u78 78),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5784 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7003,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4291 u90 90),(R Z7785 u116 116),(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),Z5267,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2126 121),Z6705,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,(R Z7132 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4442,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R (R Z5399 u90 90) u117 117),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R Z2452 u107 107),Z6786,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3595,(R Z7256 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4666,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R Z1733 u36 36),Z5540,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2731,(R Z6881 u116 116),Z2731,Z2731⟩,⟨Z3778,Z7437,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4103 u78 78),(R Z7645 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5014 u78 78),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),Z5841,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7045,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4316 u91 91),Z7841,(R u71 Z370 71)⟩,⟨(R u84 Z1226 84),(R Z5309 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2206 43),Z6730,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3449,Z7173,Z3449,Z3449⟩⟩,⟨⟨(R Z649 u78 78),Z4467,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1583,(R Z5418 u91 91),Z1583,Z1583⟩,⟨(R u57 Z2512 57),Z6807,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,Z7296,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z845 65),Z4700,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z5611,Z1756,Z1756⟩,⟨Z2848,Z6900,Z2848,Z2848⟩,⟨Z3821,(R Z7466 u116 116),Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34914 ok34914)
