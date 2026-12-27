import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s32343 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136348502523958) (lf 122052770775128) (lf 155653)) (node (lf 794657) (lf 9371954898024021098554) (lf 794657) (lf 794657)) (node (lf 954873085387358340) (lf 7231979435594699227144) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273252903) (lf 6494019610548032061466) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 221195) (lf 7822230220953321111580) (lf 221195) (lf 221195)) (node (lf 10994520702001000833034) (lf 9372063008604333998182) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535388872717) (lf 8191048000041778364428) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129789796400) (lf 7453376406470775062560) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 11879587985) (lf 8264979109117012951084) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 1103492970386636836) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906966728) (lf 8781343814799604269076) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140204310257855) (lf 7453367402570055188518) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120407194837147) (lf 9371954894725486215220) (lf 120407194837147) (lf 120407194837147)) (node (lf 846779546229620890) (lf 6493920521460625080328) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 50033282596890) (lf 7305649325995941199894) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244369) (lf 111063023157322) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 981894678989979720) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 9150539933640156676168) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 8781541966586139164680) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584161895) (lf 7453367395972985421850) (lf 7584161895) (lf 7584161895))) (node (node (lf 112710479126669) (lf 7379535384781250838556) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 134699302060040) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 738667311682322444) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 1071944679627096096) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 9150593961442522431532) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 1103496269726875696) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 828753600833699860) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 909828291207708714) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 954873077803057206) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 7674521149379438624776) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604059) (lf 7453277321781414592534) (lf 8523604059) (lf 8523604059)) (node (lf 774704900767711243) (lf 7674737351848366751806) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 4630618117) (lf 1117012563684425818) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 9150539935839179931724) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745221) (lf 6124985642184786214924) (lf 57730333745221) (lf 57730333745221)) (node (lf 15973761194) (lf 7674584212968361459744) (lf 15973761194) (lf 15973761194))) (node (node (lf 1187975) (lf 8855392004271011168284) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 134700107235348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 792710507210866700) (lf 14966972615) (lf 14966972615)) (node (lf 991351) (lf 855785095276511268) (lf 991351) (lf 991351))) (node (node (lf 954862087049461892) (lf 1144013269854765108) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996881045) (lf 134702925807678) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973270551) (lf 7453376399873705295892) (lf 5973270551) (lf 5973270551)) (node (lf 3326235) (lf 101166881636400) (lf 3326235) (lf 3326235))) (node (node (lf 846764701413228692) (lf 1144030862041055286) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5033730115) (lf 7305631303900850290696) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 855766399552307222) (lf 53332689952801) (lf 53332689952801)) (node (lf 1035922481355735084) (lf 1071961172301643838) (lf 1035922481355735084) (lf 1035922481355735084)))) (node (node (node (lf 188423) (lf 1144040757645852683) (lf 188423) (lf 188423)) (node (lf 12416508041) (lf 9150621005030519259220) (lf 12416508041) (lf 12416508041)) (node (lf 114362699776136) (lf 6272568601973985820684) (lf 114362699776136) (lf 114362699776136)) (node (lf 140203907735759) (lf 8191147090228696973344) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2214731789) (lf 7822230229749414133804) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 134700510019610) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 5903633724897170210836) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121024600) (lf 828759099599880230) (lf 8121024600) (lf 8121024600))) (node (node (lf 2214764553) (lf 9150503893848021368884) (lf 2214764553) (lf 2214764553)) (node (lf 34638576050203) (lf 134705073340504) (lf 34638576050203) (lf 34638576050203)) (node (lf 991321) (lf 5903651740395191353366) (lf 991321) (lf 991321)) (node (lf 3309873) (lf 999895880608448560) (lf 3309873) (lf 3309873))) (node (node (lf 10805829783) (lf 7527172404258653405242) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 6494019600652427411464) (lf 46734412161093) (lf 46734412161093)) (node (lf 811043) (lf 999881586957287446) (lf 811043) (lf 811043)) (node (lf 1080962874132037643) (lf 108858631192646) (lf 1080962874132037643) (lf 1080962874132037643))))) (node (node (node (node (lf 286731) (lf 139647305891894) (lf 286731) (lf 286731)) (node (lf 88521290514576) (lf 9150666026733141884986) (lf 88521290514576) (lf 88521290514576)) (node (lf 43435608825923) (lf 855758701897170952) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407143526567) (lf 7674611231267590848538) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 8855247889082935050268) (lf 1269899) (lf 1269899)) (node (lf 11745468587) (lf 1103464381204840456) (lf 11745468587) (lf 11745468587)) (node (lf 42336164282380) (lf 6125039685380314759180) (lf 42336164282380) (lf 42336164282380)) (node (lf 16175186096) (lf 891800694129475616) (lf 16175186096) (lf 16175186096))) (node (node (lf 1812111379) (lf 8043681230626878980140) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328720) (lf 1103486373450989606) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8855446076609906933904) (lf 828750302298767380) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140204243140798) (lf 8191246172719034187814) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 102815008776339) (lf 9150666023434607001652) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107357) (lf 7453151213295266594824) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 7010510428015306260502) (lf 122610245001371) (lf 122610245001371)) (node (lf 3228009) (lf 114361558171728) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1597579) (lf 1117002667811340360) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 8855419050058031251528) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 909801898499457032) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454243913) (lf 891797395594592282) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112711552966797) (lf 9371783744745506291740) (lf 112711552966797) (lf 112711552966797)) (node (lf 26391299260428) (lf 134702523580428) (lf 26391299260428) (lf 26391299260428)) (node (lf 5302214727) (lf 7305658327697637818380) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 7010510435711887654948) (lf 2023635) (lf 2023635))) (node (node (lf 5704687637) (lf 9371981911925203976236) (lf 5704687637) (lf 5704687637)) (node (lf 3557179428) (lf 1103512762401538096) (lf 3557179428) (lf 3557179428)) (node (lf 48933972254741) (lf 7453250299084138692628) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 7453367404769078444074) (lf 3260685) (lf 3260685))) (node (node (lf 15944663597068) (lf 1117002666804314166) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015844126878) (lf 5903651732698609958920) (lf 105015844126878) (lf 105015844126878)) (node (lf 140202833862815) (lf 792716004769005590) (lf 140202833862815) (lf 140202833862815)) (node (lf 837755296490422283) (lf 8781541996272953114686) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 10000343173) (lf 1080987063388209163) (lf 10000343173) (lf 10000343173)) (node (lf 810742502000967812) (lf 8855473095452583051340) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852041) (lf 7010429357724455305228) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 828753601639006240) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 8486484144393913319452) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 1103472078725873686) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 7453340366678639755276) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800631) (lf 855774095059959844) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691175955) (lf 8855274923874838855732) (lf 3691175955) (lf 3691175955)) (node (lf 9002857884217955877012) (lf 1103496271069052996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 531476438982475798) (lf 7674755343157132083220) (lf 531476438982475798) (lf 531476438982475798)) (node (lf 3211559) (lf 855780692129726512) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 1117012562409111606) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 720650714149552136) (lf 14161584323) (lf 14161584323)) (node (lf 53332622835744) (lf 7453376400973216923670) (lf 53332622835744) (lf 53332622835744)) (node (lf 1116987273641295883) (lf 909834883848290372) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 1237127) (lf 1144046255808168048) (lf 1237127) (lf 1237127)) (node (lf 12416589961) (lf 8855446081551400173658) (lf 12416589961) (lf 12416589961)) (node (lf 120410416455883) (lf 675616915825278988) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 909828290536620064) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473609) (lf 8855247897879028072492) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 134702523744288) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573321) (lf 7453160227091591118868) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905708437688) (lf 891813892429758502) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 48380659286036) (lf 8486457135990288580660) (lf 48380659286036) (lf 48380659286036)) (node (lf 34088820228122) (lf 5460866824533992112136) (lf 34088820228122) (lf 34088820228122)) (node (lf 66526426865737) (lf 6493974572352735019030) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227973) (lf 909831590682116158) (lf 3227973) (lf 3227973))) (node (node (lf 12819095707) (lf 8486403096093294919738) (lf 12819095707) (lf 12819095707)) (node (lf 5167947781) (lf 765686709349597192) (lf 5167947781) (lf 5167947781)) (node (lf 1859779) (lf 6051252716781923729434) (lf 1859779) (lf 1859779)) (node (lf 1116991672963498036) (lf 1071965570348154950) (lf 1116991672963498036) (lf 1116991672963498036))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035930175722176523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123156108132496) (lf 8265060189303468556360) (lf 123156108132496) (lf 123156108132496)) (node (lf 5302181955) (lf 882780299661443080) (lf 5302181955) (lf 5302181955)) (node (lf 131407143297191) (lf 7010555466210603302938) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 900805692213346332) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452195) (lf 1103478674856214536) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 7305631306099873546252) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 8191264183819008819232) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 9371846803936382615596) (lf 12013707411) (lf 12013707411)) (node (lf 3557187619) (lf 134701315194918) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 7453205263087864905748) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 909818391173873702) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 954865381221548086) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 851282596235411612) (lf 5903633718300100444168) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 120410617757850) (lf 747680008495218710) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244399) (lf 122058139566174) (lf 3244399) (lf 3244399)))) (node (node (node (lf 7158066364012550996100) (lf 1035944469373550603) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020202019) (lf 9150593976835685220424) (lf 3020202019) (lf 3020202019)) (node (lf 57729796874311) (lf 999873890375893000) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032777) (lf 8191291202118238208026) (lf 8121032777) (lf 8121032777))) (node (node (lf 7527046286980976582794) (lf 8265042150715703230492) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460059301) (lf 1103464382010146836) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 7010528436916257636364) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7305676355290286866468) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 900818886352879668) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447603) (lf 134703731900490) (lf 103916265447603) (lf 103916265447603)) (node (lf 48384216432660) (lf 855785094202769428) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211535) (lf 7674755355251759988778) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 1035940071326974006) (lf 86322065875085) (lf 86322065875085)) (node (lf 139650795946142) (lf 7010456377123196321800) (lf 139650795946142) (lf 139650795946142)) (node (lf 1008928926708908190) (lf 101165136805910) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 1116978478555529244) (lf 909831585313407038) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 11074117765) (lf 1144037459983581280) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 9372062994310682837068) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614661) (lf 7674512144379207122956) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574767) (lf 8191102054232423186464) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433735) (lf 9150593952646429409308) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 1103489670912180246) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418185) (lf 891789697939456012) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114800375) (lf 891802893152731172) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134634630) (lf 7822320306140008218676) (lf 10134634630) (lf 10134634630)) (node (lf 531458844581576742) (lf 134703462678598) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 5973385289) (lf 8781559987581718446100) (lf 5973385289) (lf 5973385289)) (node (lf 3162411) (lf 891809489148756016) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 1117015860944044086) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 7453223270889304653832) (lf 15235342531) (lf 15235342531)) (node (lf 15101313232) (lf 8781541974282720559126) (lf 15101313232) (lf 15101313232)) (node (lf 837768490630152203) (lf 999906876395864132) (lf 837768490630152203) (lf 837768490630152203)))) (node (node (node (lf 1140924421) (lf 1144050654123114616) (lf 1140924421) (lf 1140924421)) (node (lf 101166211170440) (lf 9372063002007264231514) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698520779) (lf 6272586616372495335436) (lf 14698520779) (lf 14698520779)) (node (lf 140203773452463) (lf 7674701306558673305632) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436219409) (lf 900814488306368556) (lf 5436219409) (lf 5436219409)) (node (lf 7583703087) (lf 134700912541728) (lf 7583703087) (lf 7583703087)) (node (lf 114912724066449) (lf 6125012668180596998164) (lf 114912724066449) (lf 114912724066449)) (node (lf 2089087) (lf 999900283486847014) (lf 2089087) (lf 2089087))) (node (node (lf 50031738724379) (lf 8265123228703135580212) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399648939) (lf 6272523563778688778248) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288969) (lf 7674566193072293806102) (lf 6510288969) (lf 6510288969)) (node (lf 3293511) (lf 909834889216999492) (lf 3293511) (lf 3293511))) (node (node (lf 14966841503) (lf 7822338323837052616762) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 792708308187611144) (lf 117111478853827) (lf 117111478853827)) (node (lf 6980124740) (lf 7231844337501482516506) (lf 6980124740) (lf 6980124740)) (node (lf 112159514787894) (lf 8781587038866296668234) (lf 112159514787894) (lf 112159514787894))))) (node (node (node (node (lf 1335429) (lf 1116994971498381370) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 8043735289215570313288) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 7674737322161552801800) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 909828290133966874) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000834017453136398098442) (lf 1035913683047727132) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 1103490769484300296) (lf 1417261) (lf 1417261)) (node (lf 114362968260748) (lf 720652913172807692) (lf 114362968260748) (lf 114362968260748)) (node (lf 811059) (lf 936836690403262496) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 9371900847131911159852) (lf 14161207443) (lf 14161207443)) (node (lf 3691405331) (lf 1103489672254357546) (lf 3691405331) (lf 3691405331)) (node (lf 14698586323) (lf 8781370836397368541204) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 7010555475006696325162) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 1080966172666970166) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 828744803935240200) (lf 8523341883) (lf 8523341883)) (node (lf 8523620447) (lf 765694405930991638) (lf 8523620447) (lf 8523620447)) (node (lf 3252619) (lf 7674728344649111994430) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 1144030862041055243) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 9150666034429723279432) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 5534689831825006821388) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040878251) (lf 8781650062872800903194) (lf 16040878251) (lf 16040878251))) (node (node (lf 385035) (lf 9371846795140289593372) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 1103478675661520916) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 765688909446594572) (lf 16040730831) (lf 16040730831)) (node (lf 2007221) (lf 7010555471708161441828) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283269) (lf 1008905279020384308) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 16443179112) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 7674701299961603538964) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326223) (lf 8781559999676346351658) (lf 3326223) (lf 3326223))) (node (node (lf 103914654638229) (lf 1008922871206674486) (lf 103914654638229) (lf 103914654638229)) (node (lf 4161142816) (lf 693629116385280008) (lf 4161142816) (lf 4161142816)) (node (lf 1144036915530023070) (lf 7305766419586253045782) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 94567328563244) (lf 999903577189843006) (lf 94567328563244) (lf 94567328563244)))) (node (node (node (lf 13221798021) (lf 1117019160485757030) (lf 13221798021) (lf 13221798021)) (node (lf 12416508069) (lf 8855446078252865290324) (lf 12416508069) (lf 12416508069)) (node (lf 114362699792580) (lf 8781316788803793485836) (lf 114362699792580) (lf 114362699792580)) (node (lf 17114734831) (lf 7305703374689027883040) (lf 17114734831) (lf 17114734831))) (node (node (lf 1695919) (lf 9150666010240467468316) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 134702523695130) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 909804097522712588) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039929) (lf 90166933520420) (lf 2039929) (lf 2039929))) (node (node (lf 5972877333) (lf 8855337974269622157364) (lf 5972877333) (lf 5972877333)) (node (lf 16711622837) (lf 134703731245130) (lf 16711622837) (lf 16711622837)) (node (lf 8120967257) (lf 8781587009179482718228) (lf 8120967257) (lf 8120967257)) (node (lf 3309867) (lf 909823887658270768) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 1144040757645852726) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 7010510420318724866056) (lf 1613893) (lf 1613893)) (node (lf 15101198496) (lf 909809595080851478) (lf 15101198496) (lf 15101198496)) (node (lf 954862086377865268) (lf 936857580050448454) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 13490069641) (lf 9150359765465805717532) (lf 13490069641) (lf 13490069641)) (node (lf 32438747504683) (lf 9372026976508780085344) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 7305604284502109274124) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 7305793446681575456800) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14026940557) (lf 1035922479140749356) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 1103478676735262756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353737) (lf 7305604288900155785236) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826907979838) (lf 7453340380972290916390) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 85232590831888008332066826) (lf 9371927873127721943092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 7453115184498247565320) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 8781370837496880168982) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244363) (lf 108863999901766) (lf 3244363) (lf 3244363))) (node (node (lf 270365) (lf 9371900854828492554298) (lf 270365) (lf 270365)) (node (lf 117111478853765) (lf 936849886690279432) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 7453223280784909303834) (lf 1892455) (lf 1892455)) (node (lf 126450682740747) (lf 999910174930747466) (lf 126450682740747) (lf 126450682740747)))))) (node (node (node (node (node (lf 286725) (lf 136348770959414) (lf 130849266532440) (lf 286725)) (node (lf 6509830161) (lf 8855473085556978401338) (lf 6509830161) (lf 6509830161)) (node (lf 954875284410613892) (lf 7305766411889671651336) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808136231) (lf 7010528444612839030810) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 8043591149838238384156) (lf 352267) (lf 352267)) (node (lf 10994520702000933650442) (lf 9372063014101892137072) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 43985633099844) (lf 693631315408535564) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129386946608) (lf 7674737335355692335136) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 14027071633) (lf 9150422824656682041388) (lf 14027071633) (lf 14027071633)) (node (lf 16174686381) (lf 1103496268921569316) (lf 16174686381) (lf 16174686381)) (node (lf 8265082710607389065360) (lf 6051252713483388846100) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203773386943) (lf 882796792335859750) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102814874558611) (lf 8855473082258443518004) (lf 102814874558611) (lf 102814874558611)) (node (lf 855786745484361882) (lf 828743704423596040) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 423388398255423514) (lf 7453223278585886048278) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3342673) (lf 999910180299456586) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597575) (lf 1008916276754251848) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 9371900862525073948744) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 7674755336560062316552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032807) (lf 882790196339834906) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552868493) (lf 8043618171436002656284) (lf 112711552868493) (lf 112711552868493)) (node (lf 26391299309604) (lf 1103472078054785036) (lf 26391299309604) (lf 26391299309604)) (node (lf 5436465223) (lf 6272640659568023879692) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 999887085186564128) (lf 2007251) (lf 2007251))) (node (node (lf 29139004465171) (lf 9371954890327439704108) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824083) (lf 134701986283568) (lf 12550824083) (lf 12550824083)) (node (lf 981901281160872082) (lf 7453232284685629177876) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326217) (lf 101166478983210) (lf 3326217) (lf 3326217))) (node (node (lf 144131132739452940) (lf 1008916274136809526) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 96114251522628260181950494) (lf 675614716802023432) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862875) (lf 7674638250666331865110) (lf 140202833862875) (lf 140202833862875)) (node (lf 810733698323546123) (lf 891817185730150462) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 4630683653) (lf 1144034161448697946) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 9371900864724097204300) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 6272559594774731063308) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973564586) (lf 738678305724858400) (lf 15973564586) (lf 15973564586))) (node (node (lf 1302673) (lf 9150539909450900865052) (lf 1302673) (lf 1302673)) (node (lf 846773498580123788) (lf 134700107366420) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714439) (lf 855785093665898508) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 891813892295540772) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230220957683957892) (lf 7379535397975390371892) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 1103503967247908926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376022039) (lf 7674737328758622568468) (lf 6376022039) (lf 6376022039)) (node (lf 3195173) (lf 1071957878195994672) (lf 3195173) (lf 3195173))) (node (node (lf 846764701413228684) (lf 1008926169741606966) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5033746499) (lf 7453205256490795139080) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 7453367393773962166294) (lf 53332287299617) (lf 53332287299617)) (node (lf 1035922479140667403) (lf 7674737355146901635140) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 319495) (lf 1144040758518464614) (lf 319495) (lf 319495)) (node (lf 12416589989) (lf 9371981933915436531796) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 6493929530858903093260) (lf 1663051) (lf 1663051)) (node (lf 140203907735727) (lf 792721502327144480) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288473613) (lf 8043591158634331406380) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1103472079396962336) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461164236816) (lf 6051207677487115059220) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16712122612) (lf 7453277330577507614758) (lf 16712122612) (lf 16712122612))) (node (node (lf 5972959253) (lf 9371864822732938641460) (lf 5972959253) (lf 5972959253)) (node (lf 32439015923739) (lf 16442523736) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287332425) (lf 828747003898052630) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211583) (lf 96764003287088) (lf 3211583) (lf 3211583))) (node (node (lf 12819112095) (lf 7822320309438543102010) (lf 12819112095) (lf 12819112095)) (node (lf 5167980613) (lf 7010528434717234380808) (lf 5167980613) (lf 5167980613)) (node (lf 1892579) (lf 82470352125974) (lf 1892579) (lf 1892579)) (node (lf 1080962875944468532) (lf 1071965570348023878) (lf 1080962875944468532) (lf 1080962875944468532))))) (node (node (node (node (lf 548875) (lf 900822184887795723) (lf 548875) (lf 548875)) (node (lf 1008894837821505680) (lf 9372062984415078187066) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56629748359235) (lf 855758702970912776) (lf 56629748359235) (lf 56629748359235)) (node (lf 127008828350631) (lf 8191120065332397817882) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 9150395794262824747036) (lf 1400971) (lf 1400971)) (node (lf 102815948431523) (lf 1103469878763061256) (lf 102815948431523) (lf 102815948431523)) (node (lf 43985633050636) (lf 6272613637970259607564) (lf 43985633050636) (lf 43985633050636)) (node (lf 132507124760752) (lf 8781541979780278698016) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1812127763) (lf 8265042159511796252716) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1103489671985922086) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 7010483405318030360596) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203706269886) (lf 7674755353052736733222) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120409073901723) (lf 9372026952319524274228) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058221) (lf 7674512142180183867400) (lf 12685058221) (lf 12685058221)) (node (lf 122060489244874) (lf 7305658333195195957270) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309929) (lf 1071971072872398928) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335443) (lf 1117002668079775816) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 9150566955237920948296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 8781559980984648679432) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 7674755346455666966554) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 6346382602072256233604) (lf 7527172387765978988572) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 1103490769752735756) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 7453232280287582666764) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 7305658340891777351716) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 9150666019036560490540) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557179412) (lf 134702926594110) (lf 3557179412) (lf 3557179412)) (node (lf 48384216547396) (lf 7453277320681902964756) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293453) (lf 882798992432857130) (lf 3293453) (lf 3293453))) (node (node (lf 17594132365324) (lf 1144024264971190326) (lf 17594132365324) (lf 17594132365324)) (node (lf 139650796044462) (lf 6125012661583527231496) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202699612367) (lf 855785094336987158) (lf 140202699612367) (lf 140202699612367)) (node (lf 954848892238331932) (lf 7674755366246876266558) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 11074084997) (lf 1117015861950873696) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 9150621000632472748108) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 7231790286609372577804) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574823) (lf 7305658338692754096160) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433739) (lf 8855419025868775440412) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 1103478675795738646) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434573) (lf 855760900920426508) (lf 62127843434573) (lf 62127843434573)) (node (lf 974951) (lf 855774096133701668) (lf 974951) (lf 974951))) (node (node (lf 450583) (lf 9150422829054728552500) (lf 450583) (lf 450583)) (node (lf 9002857885867424645268) (lf 134703328460868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 531473140044840982) (lf 909808494495481876) (lf 531473140044840982) (lf 531473140044840982)) (node (lf 3227943) (lf 855780693203468336) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 1144034160575987766) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 6272631650169745866760) (lf 15235326147) (lf 15235326147)) (node (lf 436900846807679008) (lf 891795195497594902) (lf 436900846807679008) (lf 436900846807679008)) (node (lf 1116987274916986924) (lf 936856480538820676) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1368199) (lf 1144046255204073483) (lf 1368199) (lf 1368199)) (node (lf 828759099600830600) (lf 9150593986731289870426) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893214411) (lf 8191029985643268849676) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 101165807894560) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957257) (lf 9150395803058917769260) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 1103486373048336416) (lf 16040452263) (lf 16040452263)) (node (lf 132505178595529) (lf 7674521155976508391444) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712106168) (lf 909828290939273254) (lf 16712106168) (lf 16712106168))) (node (node (lf 48379988181000) (lf 8855392017465150701620) (lf 48379988181000) (lf 48379988181000)) (node (lf 32438948806682) (lf 5682227753418909384712) (lf 32438948806682) (lf 32438948806682)) (node (lf 5973385289) (lf 828750302432985110) (lf 5973385289) (lf 5973385289)) (node (lf 3342661) (lf 104465953390654) (lf 3342661) (lf 3342661))) (node (node (lf 14966579355) (lf 8855337977568157040698) (lf 14966579355) (lf 14966579355)) (node (lf 5704818693) (lf 7305703361494888349704) (lf 5704818693) (lf 5704818693)) (node (lf 1859747) (lf 6125039693076896153626) (lf 1859747) (lf 1859747)) (node (lf 102258474139659) (lf 936859779073704010) (lf 102258474139659) (lf 102258474139659))))) (node (node (node (node (lf 1106053) (lf 1035930178205564986) (lf 1106053) (lf 1106053)) (node (lf 123156108116112) (lf 8486421118188385828936) (lf 123156108116112) (lf 123156108116112)) (node (lf 6912860231) (lf 8191237149027105013768) (lf 6912860231) (lf 6912860231)) (node (lf 135805189808295) (lf 7453277323980437848090) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 954848888547098652) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550791339) (lf 134702523547656) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 7453205258689818394636) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 909815092638990368) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 9150503889449974857772) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 134701315325990) (lf 3557187603) (lf 3557187603)) (node (lf 745555) (lf 7674566191972782178324) (lf 745555) (lf 745555)) (node (lf 3227907) (lf 91266445148198) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539944263818) (lf 981886979388424246) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 6124994647185017716744) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 6494019608349008805910) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 130854232637544) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 1080980466318344203) (lf 1089541) (lf 1089541)) (node (lf 3557072931) (lf 8855473093253559795784) (lf 3557072931) (lf 3557072931)) (node (lf 44535120453641) (lf 74773770731528) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 936833391868379162) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046286980775231620) (lf 8486403079600620503068) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 1103469879568367636) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 7305676342096147333132) (lf 14027448523) (lf 14027448523)) (node (lf 1108019663920054450) (lf 7453250307880231714852) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 99516339626117) (lf 918833285130797108) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 134704134553680) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 909828289731313684) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244303) (lf 909820589123387434) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186389) (lf 1080976068271767606) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228259873) (lf 7305604282303086018568) (lf 4228259873) (lf 4228259873)) (node (lf 1144037465621479582) (lf 999900282413105174) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 1116978477548142603) (lf 936853182003937342) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 13221601413) (lf 1080990363466727526) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 9150566961834990714964) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 666609716570521612) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503521126143398363182) (lf 747685506053357600) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695879) (lf 9371954881531346681884) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 1103492969447112726) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 891789699013197836) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 7674755351953225105444) (lf 16712130791) (lf 16712130791))) (node (node (lf 10604437638) (lf 8043681235024925491252) (lf 10604437638) (lf 10604437638)) (node (lf 531458844581576726) (lf 134703462809670) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 8120901717) (lf 936830092259754004) (lf 8120901717) (lf 8120901717)) (node (lf 3195179) (lf 8191246178216592326704) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 1144037459110920246) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 738665111585325064) (lf 14161633475) (lf 14161633475)) (node (lf 15101313184) (lf 7674755344256643710998) (lf 15101313184) (lf 15101313184)) (node (lf 900818886352863243) (lf 7674755370644922777670) (lf 900818886352863243) (lf 900818886352863243)))) (node (node (node (lf 9740205138888510980100) (lf 8043555121041219354652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882275464) (lf 9150621011627589025888) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698537163) (lf 6493947545257412608012) (lf 14698537163) (lf 14698537163)) (node (lf 9372026984762097385646) (lf 855771896036704288) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9731940489) (lf 954857684640120876) (lf 9731940489) (lf 9731940489)) (node (lf 3288702993) (lf 1103503965234642976) (lf 3288702993) (lf 3288702993)) (node (lf 132506252353741) (lf 6272586620770541846548) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438225983) (lf 101166210678822) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738740763) (lf 8486484157588052852788) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399583387) (lf 6493884492663606050824) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120967257) (lf 720658409657204758) (lf 8120967257) (lf 8120967257)) (node (lf 3342663) (lf 999906881764573252) (lf 3342663) (lf 3342663))) (node (node (lf 8191210140627843104918) (lf 9150503897146556252218) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289283) (lf 855785093397463048) (lf 117111747289283) (lf 117111747289283)) (node (lf 6980124708) (lf 7305631313796454940698) (lf 6980124708) (lf 6980124708)) (node (lf 119856096297014) (lf 999910174259609674) (lf 119856096297014) (lf 119856096297014))))) (node (node (node (node (lf 1597573) (lf 1144016568389681163) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 8265096218100487585864) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 891787498916200456) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1108012517094375590) (lf 7305766421785276301338) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000834017453136196747268) (lf 1080949679992520732) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131685) (lf 1103492968507588616) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713499443340) (lf 7010501415318493364236) (lf 112713499443340) (lf 112713499443340)) (node (lf 679987) (lf 8781587015776552484896) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 9150566939844758159404) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 1103496269324222506) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 7453223277486374420500) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 7305703380186586021930) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 1116994970222805046) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341879) (lf 7010438362724686807048) (lf 8523341879) (lf 8523341879)) (node (lf 6510338079) (lf 828759098526138390) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 882809986475393086) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 1008926172627337306) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 9372026963314640552008) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852101) (lf 5682263784414951669772) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040681643) (lf 7231862355198526914592) (lf 16040681643) (lf 16040681643))) (node (node (lf 647179) (lf 9150503880653881835548) (lf 647179) (lf 647179)) (node (lf 103915728511117) (lf 134702523645972) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 7010555458514021908492) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 7305703376888051138596) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 1035926877187260468) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447589) (lf 134706147819630) (lf 103916265447589) (lf 103916265447589)) (node (lf 134154714382484) (lf 855765298966937620) (lf 134154714382484) (lf 134154714382484)) (node (lf 3195163) (lf 855785096081817648) (lf 3195163) (lf 3195163))) (node (node (lf 103914654638221) (lf 1035944469373550646) (lf 103914654638221) (lf 103914654638221)) (node (lf 393248) (lf 828750301493461000) (lf 393248) (lf 393248)) (node (lf 1843297) (lf 7453340372176197894166) (lf 1843297) (lf 1843297)) (node (lf 918828887084204043) (lf 104460584681534) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 7231862348606289805445) (lf 1117019159478976523) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11208532105) (lf 9150593983432754987092) (lf 11208532105) (lf 11208532105)) (node (lf 936859236700815496) (lf 5682272791614206427148) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194319) (lf 7453277327278972731424) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842271574581133446) (lf 9372062967922403770396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1103489671180615706) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487368) (lf 76972793987084) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 66528373178456) (lf 828755801064947750) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 2214780937) (lf 9150485879449511854132) (lf 2214780937) (lf 2214780937)) (node (lf 16644513972) (lf 134704133767248) (lf 16644513972) (lf 16644513972)) (node (lf 794713) (lf 81370840498196) (lf 794713) (lf 794713)) (node (lf 3178801) (lf 8191264192615101841456) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 1117024657037197366) (lf 6375596055) (lf 6375596055)) (node (lf 42336097181763) (lf 7305658325498614562824) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859683) (lf 8781559988681230073878) (lf 1859683) (lf 1859683)) (node (lf 1008905281637974068) (lf 936857581124190278) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 900799099506311300) (lf 810733698457960476) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32438613270563) (lf 9372063005305799114848) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921925) (lf 7453178237092054122508) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 7453367399271520305184) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715081) (lf 1080958476085542956) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 134702523777060) (lf 11879702701) (lf 11879702701)) (node (lf 123709085524113) (lf 7453178241490100633620) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826371108926) (lf 855775194571587622) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 85232590957989897410068490) (lf 8486511179185817124916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221098) (lf 630578720528236552) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 51683154083914) (lf 6272631657866327261206) (lf 51683154083914) (lf 51683154083914)) (node (lf 3342667) (lf 108864000032838) (lf 3342667) (lf 3342667))) (node (node (lf 6509830173) (lf 8855419042361449857082) (lf 6509830173) (lf 6509830173)) (node (lf 117111747289221) (lf 101164197281800) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273482311) (lf 828753601236353050) (lf 57731273482311) (lf 57731273482311)) (node (lf 126453166161974) (lf 1071967769371410506) (lf 126453166161974) (lf 126453166161974)))))) (node (node (node (node (node (lf 548869) (lf 139647037456438) (lf 1071978764487688286) (lf 548869)) (node (lf 123705863954589) (lf 9150620990736868098106) (lf 123705863954589) (lf 123705863954589)) (node (lf 954875284611965060) (lf 7453340364479616499720) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 4353927054535982596134) (lf 7305676349792728727578) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 614411) (lf 8264952078723155656732) (lf 614411) (lf 614411)) (node (lf 96218878664867) (lf 1103458883646619656) (lf 96218878664867) (lf 96218878664867)) (node (lf 360330306353922060) (lf 8781343810401557757964) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 132507191877809) (lf 891800693055733792) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 9371783753541599313964) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 134701181108260) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855378520966094717072) (lf 6125039689778361270292) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204243271902) (lf 7453376409769309945894) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 120407060603027) (lf 9150620987438333214772) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107381) (lf 7010429355525432049672) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 738672808166719510) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 111063023288394) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 1035937874518523976) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 8265123239698251857992) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 909801897425715208) (lf 1646665) (lf 1646665)) (node (lf 7047274569) (lf 7453376403172240179226) (lf 7047274569) (lf 7047274569))) (node (node (lf 95118293049477) (lf 8264979100320919928860) (lf 95118293049477) (lf 95118293049477)) (node (lf 26391299309580) (lf 1103475376589717516) (lf 26391299309580) (lf 26391299309580)) (node (lf 6376005711) (lf 828753600296828940) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 1071944679627227168) (lf 2007219) (lf 2007219))) (node (node (lf 3557007381) (lf 8855473077860397006892) (lf 3557007381) (lf 3557007381)) (node (lf 837768498751226002) (lf 1103503966308384816) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1744981) (lf 7674593213570546450452) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 7453340383171314171946) (lf 3195149) (lf 3195149))) (node (node (lf 17594132414484) (lf 1035937872303685686) (lf 17594132414484) (lf 17594132414484)) (node (lf 140200551866543) (lf 8191029983444245594120) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195679) (lf 792716003695263766) (lf 123710025195679) (lf 123710025195679)) (node (lf 810733704162213916) (lf 8191246185913173721150) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 4630814725) (lf 1035951068658057312) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 9150566957436944203852) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 6493920523659648335884) (lf 57729259970569) (lf 57729259970569)) (node (lf 15168258218) (lf 8191093047033168429088) (lf 15168258218) (lf 15168258218))) (node (node (lf 1433745) (lf 9371900838335818137628) (lf 1433745) (lf 1433745)) (node (lf 846771849111306380) (lf 1103512760522489876) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845519) (lf 909828289194442764) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 909828290805055524) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087519248516) (lf 8043618184630142189620) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002857885867424759956) (lf 134702925938750) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6375923735) (lf 891794095985967124) (lf 6375923735) (lf 6375923735)) (node (lf 3227941) (lf 7305766433879904206896) (lf 3227941) (lf 3227941))) (node (node (lf 846763051944411276) (lf 1035947767908483126) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13356277955) (lf 7674566185375712411656) (lf 13356277955) (lf 13356277955)) (node (lf 53332622901328) (lf 882787996242837526) (lf 53332622901328) (lf 53332622901328)) (node (lf 1116987273641295879) (lf 891820484265033796) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 581639) (lf 1117024658043895920) (lf 581639) (lf 581639)) (node (lf 11879620745) (lf 9150666041026793046100) (lf 11879620745) (lf 11879620745)) (node (lf 99739700883462732043010058) (lf 7305586270103599759372) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718439) (lf 8781442900588476366880) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 8264952087519248678956) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 1103473178908606496) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 6493929535256949604372) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905708437688) (lf 855785095410728998) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5972860937) (lf 8043735278220454035508) (lf 5972860937) (lf 5972860937)) (node (lf 34088820293674) (lf 134705073422430) (lf 34088820293674) (lf 34088820293674)) (node (lf 66526963769429) (lf 7010456384819777716246) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277119) (lf 882809992917844030) (lf 3277119) (lf 3277119))) (node (node (lf 14966595743) (lf 8043681238323460374586) (lf 14966595743) (lf 14966595743)) (node (lf 5704851525) (lf 7305676339897124077576) (lf 5704851525) (lf 5704851525)) (node (lf 15504007363) (lf 1071939182068957206) (lf 15504007363) (lf 15504007363)) (node (lf 1116991671687872519) (lf 999907975907491910) (lf 1116991671687872519) (lf 1116991671687872519))))) (node (node (node (node (lf 286739) (lf 981886982677020730) (lf 286739) (lf 286739)) (node (lf 123156108132508) (lf 7822338331533634011208) (lf 123156108132508) (lf 123156108132508)) (node (lf 5302198343) (lf 7305793433487435923464) (lf 5302198343) (lf 5302198343)) (node (lf 135805726941383) (lf 765696606027989018) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1663115) (lf 9371756723147742019612) (lf 1663115) (lf 1663115)) (node (lf 11611234467) (lf 1103472077786349576) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 7010483400919983849484) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507124760752) (lf 7674755349754201849888) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10134659219) (lf 8486403088396713525292) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 1103490771497566246) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 7231844334202947633172) (lf 1728595) (lf 1728595)) (node (lf 1148553160883421374) (lf 909818390100131878) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120409073868947) (lf 9372062981116543303732) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058205) (lf 666607517547266056) (lf 12685058205) (lf 12685058205)) (node (lf 122060489244826) (lf 7453232285785140805654) (lf 122060489244826) (lf 122060489244826)) (node (lf 3342697) (lf 122058139484248) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597587) (lf 1144024265575612488) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 8486511190180933402696) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 936823495189987336) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121098345) (lf 909811793030365210) (lf 8121098345) (lf 8121098345))) (node (node (lf 7526974222789667537028) (lf 7822320292945868685340) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511147) (lf 1103496267310956556) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 747674510937079820) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 7453232293481722200100) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626131) (lf 9372062976718496792620) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140413874196) (lf 134703329247300) (lf 29140413874196) (lf 29140413874196)) (node (lf 48384216547348) (lf 7674638249566820237332) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326221) (lf 7453376411968333201450) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397525) (lf 954875276826345526) (lf 88521223397525) (lf 88521223397525)) (node (lf 139650796044446) (lf 6272586614173472079880) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202699612319) (lf 891813891356016662) (lf 140202699612319) (lf 140202699612319)) (node (lf 1035913685262712860) (lf 909831584239665214) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 13221568645) (lf 1144037459715145824) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 9371981929517390020684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 7305577262904345001996) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856897103) (lf 7453232291282698944544) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695883) (lf 9150566931048665137180) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 134702523662358) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434569) (lf 855760901994168332) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 7453376408669798318116) (lf 7986798647) (lf 7986798647))) (node (node (lf 86871553228934) (lf 9371783757939645825076) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638307581975) (lf 134703328591940) (lf 34638307581975) (lf 34638307581975)) (node (lf 531476438579724310) (lf 8191264177221939052564) (lf 531476438579724310) (lf 531476438579724310)) (node (lf 3309863) (lf 7453367408067613327408) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 1035951066443415606) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 6493992579054663139336) (lf 13624729795) (lf 13624729795)) (node (lf 53332220182560) (lf 8191246163922941165590) (lf 53332220182560) (lf 53332220182560)) (node (lf 1144008871808172043) (lf 936856481612562500) (lf 1144008871808172043) (lf 1144008871808172043)))) (node (node (node (lf 1630343) (lf 1144050653250650119) (lf 1630343) (lf 1630343)) (node (lf 101166882275492) (lf 9150621008329054142554) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410282221763) (lf 675616916899020812) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718383) (lf 999900283084193824) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 9371756731943835041836) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 1103489671583268896) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556937) (lf 675621313871790100) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007229) (lf 936849888703545382) (lf 2007229) (lf 2007229))) (node (node (lf 48380659269640) (lf 9150539922645040398388) (lf 48380659269640) (lf 48380659269640)) (node (lf 105016045559979) (lf 5903588682303826657288) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901717) (lf 7010483406417541988374) (lf 8120901717) (lf 8120901717)) (node (lf 3162439) (lf 999903583229689918) (lf 3162439) (lf 3162439))) (node (node (lf 12819095703) (lf 9150485882748046737466) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 7453277314084833198088) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047241797) (lf 6272613645666841002010) (lf 7047241797) (lf 7047241797)) (node (lf 102263909990454) (lf 8191291228506517274698) (lf 102263909990454) (lf 102263909990454))))) (node (node (node (node (lf 1138821) (lf 1080966172666970123) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 8855355999663247949896) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 882780300735184904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846534) (lf 7674638252865355120666) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000833945388945089052676) (lf 981870486713974812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550758563) (lf 1103486371437723656) (lf 12550758563) (lf 12550758563)) (node (lf 114362968260804) (lf 7674566187574735667212) (lf 114362968260804) (lf 114362968260804)) (node (lf 974899) (lf 936836689329520672) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 8265096202707324796972) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 1103512761730449446) (lf 3959873587) (lf 3959873587)) (node (lf 680003) (lf 720657310145576980) (lf 680003) (lf 680003)) (node (lf 3293443) (lf 999890383721447462) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 1008908577555300406) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341815) (lf 6272568599774962565128) (lf 4228341815) (lf 4228341815)) (node (lf 6510338139) (lf 7305676347593705472022) (lf 6510338139) (lf 6510338139)) (node (lf 3309935) (lf 7305793463174249873470) (lf 3309935) (lf 3309935)))) (node (node (node (lf 872488965) (lf 1117009263874179079) (lf 872488965) (lf 872488965)) (node (lf 3557138469) (lf 9150620998433449492552) (lf 3557138469) (lf 3557138469)) (node (lf 57730333745223) (lf 1071931485487562760) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860044872) (lf 8781587012478017601562) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 253969) (lf 8855337961075482624028) (lf 253969) (lf 253969)) (node (lf 103915460059277) (lf 1103472078591655956) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 7453250294686092181516) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 765702103586127908) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670533) (lf 954862082686631988) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996995749) (lf 16443179096) (lf 103915996995749) (lf 103915996995749)) (node (lf 134154714497220) (lf 101165002588180) (lf 134154714497220) (lf 134154714497220)) (node (lf 3260687) (lf 8191264189316566958122) (lf 3260687) (lf 3260687))) (node (node (lf 103914386186381) (lf 1117004865827602486) (lf 103914386186381) (lf 103914386186381)) (node (lf 507952) (lf 7453178234893030866952) (lf 507952) (lf 507952)) (node (lf 9371954918371161129118) (lf 101165136936982) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1116978478823964700) (lf 8191291221909447508030) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 11074183301) (lf 1080990361923141643) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 9371927890719907987540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614601) (lf 8191020978444014092300) (lf 114912455614601) (lf 114912455614601)) (node (lf 110621361578709332299202606) (lf 7305676353091263610912) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433759) (lf 9150620974244193681436) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 134700241453078) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395921) (lf 8781541968785162420236) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783975) (lf 909817290588504100) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214780949) (lf 8265042163909842763828) (lf 2214780949) (lf 2214780949)) (node (lf 531454995955236886) (lf 1103512763877933126) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 729173) (lf 8191291198819703324692) (lf 729173) (lf 729173)) (node (lf 3244331) (lf 891809490222497840) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 1080990361923141686) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 6272640657369000624136) (lf 15235375299) (lf 15235375299)) (node (lf 123709957996704) (lf 909809594007109654) (lf 123709957996704) (lf 123709957996704)) (node (lf 918833285130780683) (lf 909835982286176326) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 9731907717) (lf 8264916049926136627228) (lf 9731907717) (lf 9731907717)) (node (lf 101166882259080) (lf 9371981940512506298464) (lf 101166882259080) (lf 101166882259080)) (node (lf 14698504387) (lf 7010456379322219577356) (lf 14698504387) (lf 14698504387)) (node (lf 1974385) (lf 8191210140623480274976) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 981879282806997036) (lf 10805715085) (lf 10805715085)) (node (lf 7583703085) (lf 134700912672800) (lf 7583703085) (lf 7583703085)) (node (lf 123709085556881) (lf 7010456383720266088468) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826908110942) (lf 1071957877524906022) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 50031738707987) (lf 8855419039062914973748) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276715) (lf 7010393326728413020168) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 8191075027137100775446) (lf 1794139) (lf 1794139)) (node (lf 3162443) (lf 909835988728627270) (lf 3162443) (lf 3162443))) (node (node (lf 1318945) (lf 8855392020763685584954) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 891813890416492552) (lf 117111747322053) (lf 117111747322053)) (node (lf 6577225764) (lf 7453205266386399789082) (lf 6577225764) (lf 6577225764)) (node (lf 123154362794038) (lf 111057654448202) (lf 123154362794038) (lf 123154362794038))))) (node (node (node (node (lf 1138823) (lf 1144016569262653498) (lf 1138823) (lf 1138823)) (node (lf 11208532131) (lf 8486457146985404858440) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 8191246156226359771144) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 7453340374375221149722) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95117487743109) (lf 1116978477548355612) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 1103496267042521096) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968211596) (lf 7305649320498383061004) (lf 114362968211596) (lf 114362968211596)) (node (lf 64877763379250) (lf 999887084515426336) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14161240211) (lf 8486511174787770613804) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 134701583761450) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 7674584206371291693076) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 7453277332776530870314) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 1144016568389681206) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341871) (lf 7305586267904576503816) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701903) (lf 7010555464011580047382) (lf 69825498701903) (lf 69825498701903)) (node (lf 3219847) (lf 882809987549134910) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 1035947767908483083) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 9372062992111659581512) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874309) (lf 5903624713299868942348) (lf 57729796874309) (lf 57729796874309)) (node (lf 15235375275) (lf 7305649331493499338784) (lf 15235375275) (lf 15235375275))) (node (node (lf 81605370723245044590002182) (lf 8265096193911231774748) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 1103489670777962516) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 7305703363693911605260) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 7453277329477995986980) (lf 8523817079) (lf 8523817079))) (node (node (lf 954848892909928580) (lf 1080962874132054068) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916265447573) (lf 1103490773108179006) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376071239) (lf 855765300040679444) (lf 6376071239) (lf 6376071239)) (node (lf 3277083) (lf 909828291610361904) (lf 3277083) (lf 3277083))) (node (node (lf 103914386137229) (lf 1080980466318344246) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 7010483398720960593928) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 855766398478565398) (lf 53332690018385) (lf 53332690018385)) (node (lf 981879282806915083) (lf 1071961172301512766) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 1105927) (lf 1117019160754192486) (lf 1105927) (lf 1105927)) (node (lf 12416589991) (lf 9371954912317672259668) (lf 12416589991) (lf 12416589991)) (node (lf 110514207752328) (lf 5903633720499123699724) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175194287) (lf 7674638256163890004000) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 810742494550982700) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 1103492969715548186) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 1071933684510949388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121139304) (lf 7010528451209908797478) (lf 8121139304) (lf 8121139304))) (node (node (lf 5972959255) (lf 9371846808334429126708) (lf 5972959255) (lf 5972959255)) (node (lf 1531963) (lf 134704133898320) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 1071938082557329428) (lf 8120901705) (lf 8120901705)) (node (lf 3211569) (lf 909823888732012592) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 1144046255204073526) (lf 6375858207) (lf 6375858207)) (node (lf 5167947843) (lf 7453232278088559411208) (lf 5167947843) (lf 5167947843)) (node (lf 843875) (lf 936831191771381782) (lf 843875) (lf 843875)) (node (lf 1035926879402246196) (lf 8781587036667273412678) (lf 1035926879402246196) (lf 1035926879402246196)))) (node (node (node (lf 1138699) (lf 7379508363183486566428) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 9150666050922397696102) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 7674539165976971395084) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 882793493800976416) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456905) (lf 1116987273641377836) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 1103489671851704356) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178546321) (lf 7674539170375017906196) (lf 132505178546321) (lf 132505178546321)) (node (lf 140204310388959) (lf 855775195645329446) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 87421711769747) (lf 8855446060660679245876) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844221082) (lf 5534689829625983565832) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 51683154083866) (lf 6493992586751244533782) (lf 51683154083866) (lf 51683154083866)) (node (lf 3178833) (lf 1071965575314260038) (lf 3178833) (lf 3178833))) (node (node (lf 2214830097) (lf 9150566947541339553850) (lf 2214830097) (lf 2214830097)) (node (lf 954875284611965122) (lf 999900281473581064) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 61029942616135) (lf 7010510430214329516058) (lf 61029942616135) (lf 61029942616135)) (node (lf 131950455947318) (lf 114356189331536) (lf 131950455947318) (lf 131950455947318)))))) (node (node (node (node (node (lf 548871) (lf 139646432886795) (lf 548871) (lf 548871)) (node (lf 123705863938193) (lf 9371981919621785370682) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 7674701293364533772296) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 7453250302382673575962) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 8486313007608072929308) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 1103463281693196296) (lf 102816082665643) (lf 102816082665643)) (node (lf 43985633099788) (lf 6051252709085342334988) (lf 43985633099788) (lf 43985633099788)) (node (lf 16175186128) (lf 8191246169420499304480) (lf 16175186128) (lf 16175186128))) (node (node (lf 1204243) (lf 7822320301741961707564) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 1103512761596231716) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966672) (lf 6272613642368306118676) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140204243271870) (lf 891803991590617126) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 120409073885339) (lf 9371981916323250487348) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 7305577260705321746440) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 828753600967917590) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178857) (lf 114361558040656) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1335435) (lf 1035937872303685643) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 8486484168583169130568) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 8191264170624869285896) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642343) (lf 891797394520850458) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552835717) (lf 9150422815860589019164) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741830492172) (lf 1103478675124649996) (lf 24741830492172) (lf 24741830492172)) (node (lf 7449747535) (lf 7010510422517748121612) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 828753601907441700) (lf 2023651) (lf 2023651))) (node (node (lf 5704491029) (lf 9150620983040286703660) (lf 5704491029) (lf 5704491029)) (node (lf 1482805) (lf 134701986414640) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 747678907909849108) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244301) (lf 855777394668585002) (lf 3244301) (lf 3244301))) (node (node (lf 17594132414476) (lf 1080973869248479286) (lf 17594132414476) (lf 17594132414476)) (node (lf 140200551866527) (lf 675614717875765256) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862863) (lf 8191147084731138834454) (lf 140202833862863) (lf 140202833862863)) (node (lf 85765531074571) (lf 891817186803892286) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 9463472261) (lf 1035951066443415563) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 9150593979034708475980) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333810761) (lf 828743704692031500) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857051963562) (lf 738678306798600224) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695889) (lf 8265123215508996046876) (lf 1695889) (lf 1695889)) (node (lf 846773498580074636) (lf 1103469879702585366) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 101164465717260) (lf 1712209) (lf 1712209)) (node (lf 1040503) (lf 7453340379872779288612) (lf 1040503) (lf 1040503))) (node (node (lf 1237015) (lf 8264979113515059462196) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1103490773510832196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 531476438982475846) (lf 891794097059708948) (lf 531476438982475846) (lf 531476438982475846)) (node (lf 3162407) (lf 7453340386469849055280) (lf 3162407) (lf 3162407))) (node (node (lf 846764701413179532) (lf 1080983764853276726) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13624713411) (lf 720650713075810312) (lf 13624713411) (lf 13624713411)) (node (lf 53332622901280) (lf 882787997316579350) (lf 53332622901280) (lf 53332622901280)) (node (lf 1116987274648551468) (lf 891820485338775620) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1122439) (lf 1117024658312331376) (lf 1122439) (lf 1122439)) (node (lf 12416491657) (lf 9372062998708729348180) (lf 12416491657) (lf 12416491657)) (node (lf 12175202411205714526218) (lf 7453160222693544607756) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911055) (lf 855785095008075808) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731785) (lf 8486313016404165951532) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 1103478676466827296) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595533) (lf 828744804740546580) (lf 132505178595533) (lf 132505178595533)) (node (lf 136905708437688) (lf 882806693175001126) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5972959241) (lf 8265096207105371308084) (lf 5972959241) (lf 5972959241)) (node (lf 34088820293658) (lf 134706147213416) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510288981) (lf 7453178242589612261398) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 891817192172601406) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 8265042167208377647162) (lf 10671579287) (lf 10671579287)) (node (lf 5704884293) (lf 7453250292487068925960) (lf 5704884293) (lf 5704884293)) (node (lf 15504007331) (lf 1071939182069088278) (lf 15504007331) (lf 15504007331)) (node (lf 1116991671687872523) (lf 8781650087062056714310) (lf 1116991671687872523) (lf 1116991671687872523))))) (node (node (node (node (lf 548899) (lf 1008908580441292858) (lf 548899) (lf 548899)) (node (lf 1008894837821505680) (lf 8043699260418551283784) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6912811079) (lf 7674728314962298044424) (lf 6912811079) (lf 6912811079)) (node (lf 135805726941351) (lf 8781415875692177211418) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 837755296490635292) (lf 1155085) (lf 1155085)) (node (lf 12550774955) (lf 1103473177297993736) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 7231844329804901122060) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174940336) (lf 909815091565248544) (lf 16174940336) (lf 16174940336))) (node (node (lf 10403094675) (lf 9150485875051465343020) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 1103492970520854566) (lf 3959857203) (lf 3959857203)) (node (lf 696403) (lf 7305631310497920057364) (lf 696403) (lf 696403)) (node (lf 3187075) (lf 8191264187117543702566) (lf 3187075) (lf 3187075))) (node (node (lf 6862900449933387776138) (lf 900822184887795766) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12684992669) (lf 666607518621007880) (lf 12684992669) (lf 12684992669)) (node (lf 122060489179290) (lf 747680007421476886) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162479) (lf 12348883032) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597603) (lf 1035940071326973963) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 8855446071655795523656) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933703852103) (lf 936823496263729160) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584161865) (lf 909811794104107034) (lf 7584161865) (lf 7584161865))) (node (node (lf 7527046280383705464964) (lf 8043681221830785957916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 134699570495500) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 8781397853597086302220) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 7010528450110397169700) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 837768490630168628) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557064724) (lf 134703463465030) (lf 3557064724) (lf 3557064724)) (node (lf 46734747664404) (lf 792714905257377812) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162383) (lf 891806190613872682) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638235) (lf 1008918473160097846) (lf 103914654638235) (lf 103914654638235)) (node (lf 1144019321196232862) (lf 828747002958528520) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1144037465621479630) (lf 909828289865531414) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 1035913683047514123) (lf 8191264200311683235902) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 10000375941) (lf 1144037459110920203) (lf 10000375941) (lf 10000375941)) (node (lf 11745419427) (lf 9150666036628746534988) (lf 11745419427) (lf 11745419427)) (node (lf 3837319128084159971396) (lf 7453151215494289850380) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 62129856897071) (lf 7674593220167616217120) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302663) (lf 8486511165991677591580) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 1103486372377247766) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 7453376395475658784780) (lf 53331750395977) (lf 53331750395977)) (node (lf 974903) (lf 891802892078989348) (lf 974903) (lf 974903))) (node (node (lf 86871553228934) (lf 7527172400960118521908) (lf 86871553228934) (lf 86871553228934)) (node (lf 279253416822489110) (lf 1103496271203270726) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 6510288981) (lf 909808495569223700) (lf 6510288981) (lf 6510288981)) (node (lf 3326247) (lf 7453376415266868084784) (lf 3326247) (lf 3326247))) (node (node (lf 4228128799) (lf 1080987063388209206) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 7305649318299359805448) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 891795196571336726) (lf 123710025113761) (lf 123710025113761)) (node (lf 98959670804491) (lf 107759119564868) (lf 98959670804491) (lf 98959670804491)))) (node (node (node (lf 1122313) (lf 1144050653854679160) (lf 1122313) (lf 1122313)) (node (lf 96768164659336) (lf 9150666044325327929434) (lf 96768164659336) (lf 96768164659336)) (node (lf 13758980291) (lf 6125012663782550487052) (lf 13758980291) (lf 13758980291)) (node (lf 140203773452495) (lf 7453340377673756033056) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436088337) (lf 837764092583657516) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 1103492970118201376) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 675621314945531924) (lf 132505178579145) (lf 132505178579145)) (node (lf 1999036) (lf 101166210547750) (lf 1999036) (lf 1999036))) (node (node (lf 1269787) (lf 9371900851529957670964) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 6051162634893771505672) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769417) (lf 7453205264187376533526) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227975) (lf 104465953521726) (lf 3227975) (lf 3227975))) (node (node (lf 14966579351) (lf 9371846811632964010042) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342723) (lf 792708307113869320) (lf 112713432342723) (lf 112713432342723)) (node (lf 7046996005) (lf 7010483408616565243930) (lf 7046996005) (lf 7046996005)) (node (lf 109960223064118) (lf 936859780147445834) (lf 109960223064118) (lf 109960223064118))))) (node (node (node (node (lf 1204357) (lf 1116994970222805003) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 9150503904843137646664) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 7453376393276635529224) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720846502) (lf 8191147086930162090010) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017446539126980612) (lf 1008892084880850972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 1103489669972656136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936861435992506508) (lf 720652912099065868) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811091) (lf 8191291205416773091360) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 9150539918246993887276) (lf 12013723795) (lf 12013723795)) (node (lf 3691405347) (lf 1103478677137915946) (lf 3691405347) (lf 3691405347)) (node (lf 679955) (lf 720657311219318804) (lf 679955) (lf 679955)) (node (lf 3318163) (lf 8781650069469870669862) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 1035930175722176566) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341807) (lf 6493929528659879837704) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701915) (lf 7453250300183650320406) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342703) (lf 7453367415764194721854) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409359877) (lf 1117009265149542484) (lf 1409359877) (lf 1409359877)) (node (lf 3020201989) (lf 9371981927318366765128) (lf 3020201989) (lf 3020201989)) (node (lf 48933166964745) (lf 999873891047030792) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040878283) (lf 84669375381530) (lf 16040878283) (lf 16040878283))) (node (node (lf 647185) (lf 9150485866255372320796) (lf 647185) (lf 647185)) (node (lf 103915728511141) (lf 1103475377126588436) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966989007) (lf 8191120057635816423436) (lf 14966989007) (lf 14966989007)) (node (lf 2007253) (lf 828759099465662500) (lf 2007253) (lf 2007253))) (node (node (lf 117110136348821) (lf 981883680853508148) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996995733) (lf 134705074077790) (lf 103915996995733) (lf 103915996995733)) (node (lf 134154714497172) (lf 7453340371076686266388) (lf 134154714497172) (lf 134154714497172)) (node (lf 3293455) (lf 909820590197129258) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 981901273039798326) (lf 88521223348365) (lf 88521223348365)) (node (lf 507936) (lf 693629115311538184) (lf 507936) (lf 507936)) (node (lf 1144037465621381278) (lf 7231979443291280621590) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 810742494416699403) (lf 936853183077679166) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 13221666949) (lf 1080990363735162982) (lf 13221666949) (lf 13221666949)) (node (lf 11879637157) (lf 8486511196778003169364) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 666609717644263436) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175194343) (lf 7453250305681208459296) (lf 16175194343) (lf 16175194343))) (node (node (lf 1695903) (lf 9371981903129110954012) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 134700241584150) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418129) (lf 909804096448970764) (lf 62127843418129) (lf 62127843418129)) (node (lf 139654621749478) (lf 909817291662245924) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1543675913) (lf 8486403092794760036404) (lf 1543675913) (lf 1543675913)) (node (lf 531458844581478422) (lf 1103496271471706186) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 6510288969) (lf 936830093333495828) (lf 6510288969) (lf 6510288969)) (node (lf 3260715) (lf 7674755358550294872112) (lf 3260715) (lf 3260715))) (node (node (lf 6375596059) (lf 1117019159478976566) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 828753600028393480) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709957996704) (lf 8191264178321450680342) (lf 123709957996704) (lf 123709957996704)) (node (lf 918833289358835764) (lf 909835983359918150) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 13490004101) (lf 8855211860285916020764) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 9150666047623862812768) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 7231817308207136849932) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856913489) (lf 855771897110446112) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456909) (lf 1008900880973873196) (lf 11879456909) (lf 11879456909)) (node (lf 7583703057) (lf 1103475378200330276) (lf 7583703057) (lf 7583703057)) (node (lf 132505178579089) (lf 7231817312605183361044) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826908110910) (lf 7305766428382346068006) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 85231410240267290920763402) (lf 9150566944242804670516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 7305541231908302716936) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 720658410730946582) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195211) (lf 936857586492899398) (lf 3195211) (lf 3195211))) (node (node (lf 6509830175) (lf 9150539925943575281722) (lf 6509830175) (lf 6509830175)) (node (lf 112713432342661) (lf 909828288926007304) (lf 112713432342661) (lf 112713432342661)) (node (lf 6979878948) (lf 720660608680460314) (lf 6979878948) (lf 6979878948)) (node (lf 126452897726518) (lf 1071967769371279434) (lf 126452897726518) (lf 126452897726518))))) (node (node (node (node (lf 1204359) (lf 954873081494143048) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 8855392028460266979400) (lf 11476967587) (lf 11476967587)) (node (lf 1035937878814244998) (lf 891787499989942280) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870067985174806694) (lf 855768598575562778) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112709673787525) (lf 1144000075715231772) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741897609229) (lf 134699301928968) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 7453223273088327909388) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 87967910264864) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 8855446056262632734764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 134702523875376) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 738671708655091732) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 792726999885283370) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 918844280247222326) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341855) (lf 7453160220494521352200) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 7305703369191469744150) (lf 6376087631) (lf 6376087631)) (node (lf 126452897726475) (lf 7453376422963449479230) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 2483134469) (lf 1117012562409111563) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499043) (lf 8855392030659290234956) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120437257) (lf 6051198665889813790732) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973761226) (lf 7453223284083444187168) (lf 15973761226) (lf 15973761226))) (node (node (lf 1187979) (lf 8486457122796149047324) (lf 1187979) (lf 1187979)) (node (lf 846773498580123812) (lf 1103496267847827476) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714443) (lf 7453277316283856453644) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 792723701350400036) (lf 8121147495) (lf 8121147495))) (node (node (lf 954862087519248530) (lf 1116991671687888948) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101716973625493) (lf 1103492972131467326) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376071191) (lf 7674728321559367811092) (lf 6376071191) (lf 6376071191)) (node (lf 3293467) (lf 936849889374634032) (lf 3293467) (lf 3293467))) (node (node (lf 720662262378037388) (lf 1117009263874179126) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 7231844327605877866504) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 8191210135125922136086) (lf 53332690018337) (lf 53332690018337)) (node (lf 1008900880973791243) (lf 999903577860980798) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 73735) (lf 1144040758250029158) (lf 73735) (lf 73735)) (node (lf 11879637129) (lf 8855473099850629562452) (lf 11879637129) (lf 11879637129)) (node (lf 114362699792520) (lf 6051207673089068548108) (lf 114362699792520) (lf 114362699792520)) (node (lf 140203907735783) (lf 792721501253402656) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140957193) (lf 7379508371979579588652) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 134700509888538) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 5682272796012252938260) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121139288) (lf 7453250308979743342630) (lf 8121139288) (lf 8121139288))) (node (node (lf 5972877321) (lf 7822338320538517733428) (lf 5972877321) (lf 5972877321)) (node (lf 34638576115739) (lf 1103512764549021776) (lf 34638576115739) (lf 34638576115739)) (node (lf 729161) (lf 1071938082557460500) (lf 729161) (lf 729161)) (node (lf 3244337) (lf 8781560002974881234992) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 1144050653250650166) (lf 10805829787) (lf 10805829787)) (node (lf 5704818755) (lf 747672310840082440) (lf 5704818755) (lf 5704818755)) (node (lf 811075) (lf 936831192845123606) (lf 811075) (lf 811075)) (node (lf 1035926877187244043) (lf 999907975236354118) (lf 1035926877187244043) (lf 1035926877187244043)))) (node (node (node (lf 106507) (lf 7527082315773431414812) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 9372026979807314968678) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 42336231399437) (lf 693631314334793740) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129789796432) (lf 882793494874718240) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14026940553) (lf 1144008871808253996) (lf 14026940553) (lf 14026940553)) (node (lf 16174686383) (lf 1103490771363348516) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353681) (lf 693635712381304852) (lf 132506252353681) (lf 132506252353681)) (node (lf 140204310388927) (lf 8781505954281794551846) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 102815008792731) (lf 9150593965840568942644) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844155546) (lf 5903624711100845686792) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 51683154018330) (lf 828752501456273430) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211601) (lf 936859785516154954) (lf 3211601) (lf 3211601))) (node (node (lf 6509830173) (lf 9150593969139103825978) (lf 6509830173) (lf 6509830173)) (node (lf 918844288368394372) (lf 101164197412872) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029942616103) (lf 7453232287984164061210) (lf 61029942616103) (lf 61029942616103)) (node (lf 131950724382774) (lf 1071971067906162768) (lf 131950724382774) (lf 131950724382774)))))))
set_option maxRecDepth 524288 in
private def p32343 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8a1edc3db00c60b5c266834d1ace36845cf8d97010207541b0821b05061d543a987590f321e743c2871f0e961cc439f824d0bf2438c6eb916922d70ecc6b7516983aa03d40f2820922cf02040cc81b702ee0424674515582ca3752871c0e9017a44d42568dd31b9216cc6e1803b00e611146ec44cd85ae018c2668bb51c0e359c041821b02b6425c6fa874b02ae1e6467d875521260a6413f43db87b6438c8b2834d22aa359a871c3db21c60f6c266916597ba458e6c6815f1e19108e0368422899b0b5c0318081099a0d8410d916185061d543cc874b212d44260f285b8899b45646cb44098b4244221edcef91e8e38747928c051b76332403182cd0102086c07481d3021600d414e827f21861d543a987590bf21e643ce87850e261c7c398875d0e56004403980bd05f2025c1ed8409099a3e5c7cf85b31f55438e6ff8e1318f6381c03182d700fe0a74871417b82f6457e8798282a2bb07942db515b870e0dfa8accbe702be3cca8abc6590e1543ce879873ca2ab0754040806305ae0d346d08b9f1b2e319c0748361043600d414e82830eaa1d4c3ac87990f3a1e1438f87310eba1cac03980bd05f2024c04b81f9084a127c33a84cd08f235bc6e99153820614128a8c6a90e11453e775834d1b5d1dee3b3877aa29b13bc24a514b80fe038c150803f012545263cc879d0e961d7412691478c420be28a2c02d0805450e0878030a28301ac89fc1e1029944f60f080daa19b4334141502b809a40aa89dc6c70ded44e621284e08af315e434e513780c6093289ac0f1094a02f239ac735017944ce08284b501b544c6082912f896e036a447c39b111d44b610b824aa2570bfc06d51298cf6137a893c34d212d44963b6871aa2470664104512185a6425a3bbc79d0eed0c1618280daa23f0404105511d80d60b7406d511b898a16e288cc035012d4456250805f0786445288bc05f222b10cc20a51138efa137a888c0f70d1d1ce639c80bc8e5f02f4397879b0e3601ca887c35f0d3944362e09030a2171cbc05e5099a1320932882d105017944262ca89d2a08f01548235107a18e1d7a882c7350ecb1e4c3b2509f802202f484f8710a2071e143ac510180d207bc0a747698f321da287fc10d21a943f639880bca06302f427090310e5d43ee170868684fb0d8413e50f98a2616542be50f7810609f287ac399076943ce3c98756a1e3024c877c7590f0a1caa876c08701ee0ae486250eb8ada14b2874c6bd0db9439e39b80bca1cb0c3c19550e3843643068609096a1c313cc34550df8d8e43762cc86f8a1b70c541d08366a12703d484950d98972036a86bc0f30e31435603481ed0299434e07d8208a1a30c3c19450cf84fe433605e909f0ea51d463cd8750a19707c406d50c98f321d2a863c7990e3d42b63a990ad05f1414602490508e4b1e743925095a12a0be2862c0510155430e0418063043642e4860c27f0e9242fe3ce8752a17b018c85c50a987c617da3b9c0e305420be238cc087008e02aa38bc773017a1c6439c470f8e8e1d3438787170e361dc485447338e6602f2854d0a900e51dbe3cc876ea1771d343c28770a173086c12650b783da42d60348152a16706dc10450b181b600940a750af8e4a42b63ce875ca157023425980da8ec31c5c3b050a9800a1052849c087036e424a853c7930e79429622883fea1471e6c3a3473b8f3a1cea850c4bd0b711db63cd876ca13f1e7439841938112064a84ec10d0299426e38b874ca1331d3405e87170e6d065e0448196a12f086c1254197822a065a84ac0bd0eb61e6c3975093809e02aa848c4c70929423e0448196a11b13042dc43ad898217421d5c3ad01aa0eaa845c65f0e0d089635b83f50a69088e11182250d6537466e88d8b0bfe373a844c07908b5421e0fd85c6a10b028424e508382e20692840c6bd0df141fe17783b4a0fb1b2c20785468dcb1ad4372507b8d921be283cc201076d41de289857ca0eb07fc1db507382960d4a838c15d06a541be27b868aa0db1b4438346e38d6a1b8a835c6cf0ab6052c2a4506985ca0a5a833c6a70d421b8a285c4710929140628080c70a154196364839b06a1418e2a890618a1e14aa82fc21f05620a5a82ec339022204ea816c3cd2059292652486210c5a292a524ca4f0c46292274ad05d1d0a10c474a505d888e10d4741505ba0b630b42188c1aa0b7414c61784351831416617c87470f361d6a82bc3870701415606380d70415414e223842f183d106e036841aa0a3019c07d807aa09f0e1418d8342a09b03340698030a09701b425d841aa0931b442d75047867e04ea822c06d0dc61b4c211504392560e1c504504181f640fe0f08208a07b1a1c34782e12077131406d50398226148a81bc4b703ca16c2374c6d30dd140d62cb85c88427043409e420d8426030c10646eb8d6a1baa373c6b50da21b9a819c101061140c63cd877ca05f0b84339502d811a12ec23b5029811a0f1c81445b3896a01b422883c5083916be2d980d70b5d40ae03380ff08ae01ea814c48d096611da813c4b508aa106a812c38f0ddd408e1108296a04313a427d80daa03f1b042b086dea03b04740c8501b8ab2154c52c50198d861b7a80bc51b0a3a00c280ac6df0d2a0ca2809c2f50d05404618a839506c9403e11082e304a940362ca900b8a2615ea804c2f50545401e26884d9148d) (ReplayFast.packedGroup 6 0x1ac8074281836e44120a8c2ed21b102f61ed81511df23d1c70e8f25059a020410d873d1cde03b405e8cc9053a067413f87590f0a1cac0498035007e1d3460240bd8e7a39bc05e8c0502c21c7c69b40bd808e03cc7a3873d1cde03b470e81cb1e4a086c04082cd00c601a403d90b503de3ebc05e87310f3a1d4c13f875b1ed102f605e9135095a3eac22a8f9e82a71b3434e415187b6054c15e81511c263b8c78e8cbf0102075416b836104360a0c3ac87850e7e1044878912c82a31cf4860828102a242e45f34151859e01a410d909702a10a0604082cf1dbe2f747268cab06c203a40ce8035053a0a0289fc1e1213b01a484e42bd87b60af47098ee31e3a02040ea836105ae086c14187590f0a1cfc0a6912d9cb6449c38f8d2aa24f0204084819b02ed053603481e1029a041c78242bd82a60f6c15e8be70e7a42e672b81610e3e34a23a5c5e900611c7e086840b80d2054215ec15307b60af4034912d08162ed46fa8161224e33ea205c0690816449c89f440b859e020c10d836105061d4c3ce87310eaa1e643a5871f0e26075403181090e6e066c5e180e9006e02f485c801100e6127c2fc83bd0816109420e8e80a27f0ecc688512d80d22f7472681611a46449e0868150a20b03d41044f0581ea448c39b42bd8e7a0f6a126c2bd0ddd054e1ed824d1c263b8c78e808103aa0d8416b821b05061d643c2873f02a632fc20890f11cb603840ce8f05053e3af41338f3ca1e301a489f44118102041c0868177033e34aa0a9cf1d05ae020410d836105061d4c3ce87310eaa1e643a581d50822396c02380f300c601a403d90b91eba18047a784551eae03bc05e84a51eb607bc0a9441180d20784820814d0332041c39b424d87b61044126873d0766395a862c4a5095a3cc422a8f2c8e33011c079871902760e2c15f479380c61d548a48752849b1cf4126879321830ecc6fa479384360b3c3c98cc51cd2038c14e819d1e09425e083810d0e6e409e813819d0336313a813cc93033e34423c9c21b0f260a7414d8f0f84ce327a3c9c2cf01060d8414187550f321d141d98c9301c63c140cf879300923442782c08306c20a0c3ac87850e561cdc00080928f270664649819f1a22043409d8327067e38fc01f8238849b1e4c70c821b01060b3c1338df90536093413f47938436020c167836105061e4c1d98e688f27086c126829b04ce0ecc71f47639cd2066c699424d8ea61e743ae87550f321d2c02380f300c60b3c034807b049a1d8c07880ed1d1a3a4c22a86011d011d8e16782f907663a4c300867d1d0211547464747853a0a6c64f473d80d207840a94737810607541b0915f02ed10461678edf1bfe07541b0841107663932208c08300d207840a6802b002e041c08b810d1a46104465580e3053a00f40cf8281a1e20a02208d04101062c3c0cc81bb02ee1cf43c9875705060a0410c82991d5a099c1a2824887b70f6c2088ef91e8e3c946dd8f691c3a1cdc73781d301021d6c07687468eb70a6c1338ec68e8f086c166806300ce09fc86187530bf21e74398875d017a0be4209849f1f3e108422a8fb10cfa3eaa39bc0810e6e1d1c664474d9d8e099c7b44747859a020410d829d04fe1d4c3ce875d01c6430c17c86211f611cde07d82cd00ce011c7b482670e6e3b1c03d8fb101e20a6c7d590c308aa18047cf4737808e03ec10d82cd00ce099c763807b1f620a6c861860104fe3e7c3a984550f3a3eac3ae867d05f110462088e131dc63c746d0808103aa0d8408582d704360d34141817b0ea61d643ce87850ec61cfc1d1817703f216840cc8e5b1eb603ec0f2820888230b3c84b8f051e1e381c6cb8cb501020754085834d08223acc1338f208823038c0318067042e0a8401f824b0e9a1d1c3c2879b0e6e1c54395875b017a004404b82f9077a10442658f2d204e3cc2787c2cf0106086c7878d6718ce0d8414187550ea61e643ce874b0eba0a74071806321720be43108dd89e1f0d3410d808300c60b3c7878c7b053a4302787c34d0436020c03182cf06c24582782c2cf1dbe37fc6c68cab010607541b080610216038c14e82810ea61d643ce87850e621cfc05e8177033206740cf8e4d1a4603ec828820903ca3c3c89a84ad1e1611547825097859e431484b8d97069a441472b815d1e65441603380f3008e01ec790910501e23cc422a8f330a823cb2882d1051e6e1d1c3cd875b224e06dc69481591e65449e023806701e601ec0438719015a0a6417c867d041a13b4798510580c6099c8968eb2a12f0b3c8828d67069a086c0418063212e1d2c3cc875504fe0a6c6fc82671c31441610d808300c60b3c1b082830eaa1d4c3ac87990f3a1e143a5875d0e7e441407891270436018c02380f3059e019c6e9807b1bb2115412691658c023722882c36103aa018c1679097069a45ac8b380f30e32011c04380ad0532019c03d8dd905f2083433e84ed1ba5431602380f300ce37fc6c690c501e23c2c786807b08aa150478250378b9e40da862cd8d0216075476f836101060b3c862819902ee1cf43c987570506086475682671dd54316023806701e601ec04382cf0e3202b486282990ea61e743ae82f9076639341068f1109da19f478543db87b63014871cdbb02be3eb20bdc08102f50f6e1ed9164a18b020c04382830502086414c90c51d5913362d0859f220a)) (q (ReplayFast.packedGroup 6 0x3aca798c4db008e03cc3ae8fef00f6099c22a8e2f1bf2389414d8f2d8c021e6226dc0bd1e5a3b8c7ab808700ce03cc79a8e1301023c74169821b00c6011c03d84251eba136c72d81cb01de3ce414c80af08f2413c3c78f310efa07c426e85c11eb53cd62528f3503e23d6a79cc2d30436018c13f8799217e3cc487e81f1094a3d6a26dc0f3008e3d7403d84251e3a0b4c10d8e1300ce021c0f1900f042206dc0cc85bb216a34ac6d0810903a643cc1ae8f310f3242f414c874f015e1e0c23c8f3509b619dc84b8f5e9e6b127c25380db05da3d7a798c5ff0c023d7c88c8f4e9e5b02f47f68edf1e6203c47038081059a018c02380f300ce021c03d8267084a3cdc759867d1e5a0a6405580af08f2407472b81cb2182431479c81f11e6943063c791129e73127c25380db05da3ce280ec199042e19f40788e07059a078c10890930b7642d469484e31b2e04243c0877f03a6432439d81772022092a796c217059a0be43af90c9226e180479684530bde3ca27f6cfef1bfe38ac10d80f104ce38bc6fc867d1fd93fbe03783629fa7011c03d8067010e086c7e9845504da45a414c80ab231619142f48fee9ff30bb43394fd3808e01ec0338fd3053209b405580af010e12541f783f51fde05047f8c02b04913fbe096823d00613f4e07690ad22ca3dfa6a7c75d22d607d4023807b1a9e11541369169053246326a7c04700f645ac07681cb0eba086c03182cb0106353c873904f220609fc14c80af092a114c7ba4d4f80ce021c8b580bd1a9e30ae0b18f8086c745ac3ae80bd06c6031406180f301f2308c07681cb0436018c165808318563b5e8739103230930ae25284a7184e30ac38cc70307610d8e05e875d22d60d8c87f87191da72e7c0ae8c249d9b07c403690c08e3343fc02780ed0396086c165807b04ce1c640cc914921e60d7476684551da61e6414d918e9da73fc40ae8fee9d9b109404380ed0436018c16580831dae42f47e990e70f1e440c3be827f05320a6c0578ed31d9a407276bc0ed05961d243a790bf0f0609fc14c829b015e3b5c76984790cfa08042714fd39ff6019c07682cb217a3f4c2538ff9231f360c0ae8ed49ff3086c14d90ad1ff20eaa7fdc4a51ba605747f54ff99fa619f47fd87031ff1452610d82cb0216360c6ec829b0f2609fa80ec47909bd3fb614d90ac9fa73f4c0f88fec8e331c6486b4d4f893e352425284a71a9a35440f890c086c70d8c06180f3171205548a4436384360b2c1b1827f0536353c80e515fa2be0ea26a7c2671a9d0d8e1b1901d9712055485b8b9e86c70e4c023807b04ce0d8c6a7cd1b02aa42dc6c1436385961d5486490bd0436092c3668757214e03b414d90ad1a9e055480e836306a5463605581c1071a462e32285eb049146261e28422a30f086c3a891858506460e1ae83a8a303057c66b517f8da21b8a8becd6f02be3a3a879c17721e60a0a8bdcd3302ca3e028bcd0b522eb45d48aac15722a945de8638072a2eb33a48b9c15f1a9545c626183c5083945be377916d8d721ad41ad516ba2c202f28b4cf750f31459633e8f84a2c30e4c1db47478e8e01ea8afc2ed0e093fc67fa86011fa93dd67c286011ee93fbe8b28dd89fa73fbc30085ff1fa644647f85149a16a2e7a89ac159184944ce6998daf02b23e02896c4b50845449e59886ee8e8f086c3a390ad059609fc3cc8ecd1e221e4c66c512189f21a3a88cc2ed0986036a38cc2bf071603cc02780ad00f61c640a2911782260892885c4ef0d1d42b616590ad04fd44163be84dca1a706ec05550c38e060bb41d84ad395a61bba860c2ed01b5425e17683a89d9b3b5c33e86011da611547664d4f9a9e19f43008d4908aa35023aed0971c9a02f43ae8bdd02c2348c87f815b1b1942e607c8493015d42661e284008ebb425c3ae4f11807e0864780c09321de09fa3aece4d01da3bac16582671d5a3c4414d821904fe42fc3ae82f90bde3c0284bd09701793c0633e8f00a12f0e4c834c1f5076d0f2e1e583c90d653c2e0eb878e9e033c048158f0aa0bf067c82ec1090e6d414e85d8414899b0774266504f80c64262387c0650e1d1cde16a873684fb020c13e50458d6a4112825c06d22651e7625191168f3701fc88c479985a6430a3cbc44920a501ce02f807282ef02040bb424b80c6092a04bc07f012d026e03f809a84ff020c13f4179810205e220ac0650829024e03f809288cf02142334465810a119204ac07f0129026603f80988f2b134c241428381060a0a389c7990e251e263cc87888e8b1e643a2478f8f36442a3c6c79b0f1d1dd63cd87748ecf1d9c3cb478b8ece1e323c1c7670f051dae3b3876a8f0b1e143ca47438f0a1e2a388c79d0e211c563ce874280231c5400847138e260042388c7110021408e0319120a03b072c893500f83c6434a792c08b20d11ba635a86e88eb7015482e47598116417a23bc08d08ed02ce04380b2815f021c05743478d720d1a1a4c6b9069109560358254852f022c14b47538116408a29bc6b70a6d1076036841c80f7019c03d40ad810e02b2055c087015502c604380b0829f01a40a7453b8d6e14ea29ac6b70a6914e635b8538868b1ae41a2434b8d720d2a1a1c6b906851d36044901c832302240c8418f8112063a0cac0890329107e036841e884301b421047318da61b8a208c6b9209d0f6e1e6904a857b) (ReplayFast.packedGroup 6 0x38842298e249fe700cc134826501320b4c78e8199036e3fbe6628d2b1d893e7e1698ff29e3b414413482650202458c7cf8f1d1f2d3e7e169821b06c20a0c3aa904121923fba7cbccc91d8e3ec414f87990bde18047cb84531f3d458e134804904ca467c78086b723513c3601980991e1a2fdc01980991e1a386401980991e1a458c8d7919505be078c1d881c5071e40cc8d8c6590d0d46be01980991e1a458c0cc8101010e44cc0f091ad05be0ec48b58211093e169c8608ed6a35b3f4c04c5163a08244ca786cf0d226b09a45da4f0d961e040410d806304d22e246c682090332417485b8e4da26a2e7a6c6c1c903c6079460291af184d348e5ee8c9f999234ac7634bdd8e6e327c0848d2b189d2c3e61182691efd026604c8bdd161e39340b0815b1a461c7c6c64ead87a20f3c3594b0f81322f7458780331d5a037c6558f0d1e1e348a786c1651e193ab6775803301322f748d68d23236232ac8d981991d5a3be487f91629d5b0b546958eaca367040481f9162a3632c3c787cf0f212546be25290cca35b055c39e8d8ca19b020c16a8361219946ae85f8282a353467c37751a7a27e319a8d2d14f1ed140ee0cc903a829b086c0a651a383761bba8d0c4b50839467e15d81bd21ad46760708cc4a33707148ccc3890751465e73480ef1efd3fce10d836105061d54864913f1fe546567b4821b1a35464e134905d980a41745c451919712066c5e1518f8cc21c12790c2691e414636252878ea30b0b7c8c1c1e3075145ae03481ed01b545962258dd8a28f173c108505f8e7a359a68dd1471989327e64f905f1a354526633905f19d1451e82f8d32a27b19ac38250f3973e43fc88c8b8906ba042487951318dde0aec055511983da0b7c1d451138cb2190a862c1bb03c60ea4878811707013b5e169821b0106018c76b50c183ae3e0a84bc21b20b3074c085903ba30643ca80ec0670106021c86b80db0532127c867500f976a3fde1348e189fe709a47f7d14f20453f4e7b4821b0e6e04246994f7184d23b147c285ef1ee13d76034913c9eaf07540e58e6e9e9f03541044f4d8bba17d2107c5cf041d3cf60de86ee9e6f07c41d44ead84c63ab278ec1e30411026604c8eea9e230b7c0f89130899707c42654f0f85761bba780c13d028a04441a14ee38ce63b7e2f186449d9b170c26e4ebd8cb6036a04cc269006700cc04c8f3c99b31d9c3a7415183da01a40a84099806602647904cbf879610023aed137001e10521b1c4c506c51cae260842289b70b342ff86790ca5132e176903a817b1304210409b8bc6186a04cc0331c32136c10d82cd01360a7413f91030e56038c0418063006645ac0e5819d0eba439c66c809900822fdc7b8902b1efe132c856409b806638640198cc522d600cc05e809b17ee05840ad8cbf1a65396e1e284c1083536865f68cbe9a9f3fdc2588ff2997f43fc6d74bed82ba3e021b1c7031ff1026e1b1803309b6026c8b5436381e600cc6a7409b81e63f4a019c0bd06c600cc7718f1d0136396c65f8ecd17d932fe65f8ee305a6384c72d819d01c234ac1338ebc9a570a7c788409b81362fb476f8d2b21fe36840af8f589dbf078c0ab90b51b41336601a80df1e01026e78e821b05a6018c65f8267201e3af40cc803f053e09fc7888755220603943958f57013640ac66c905108aa3d743cc86011e9d33667a68e13010234ac08483dd0e2500ce1b180bd09b645ac01980ed1c0e086c1668c7b053a09fc3c98e2e806700cc66c816102b634a487f8d969d670c3c1b24cd9859a086c66c80350eb933660b08c4f21fe056c6334747896a3fb2019c0ed006632d45f3819d04ce1d1c01f8eb28ec3120404a4747859a099c79b8eb3042e0a8404987270e5643243b09147226d00ce0e5808101da0b34031821b1dbe00cc0008f0f0e8e3362787cedf02ba309400080330436072c04080ed059a018c3a3c747053a0674020827f217e43f4076829d04360b3413f91030e56026485684cb09053b7e10d82cd0eba2de476f90b718cd3b7e166821b0eba0554627804902161d1e787821b039603b4166822d03f243cc3a3835d1bb7031406183a899b32de45cf803d21fe2e22667cccf0c0233623aec0ed033a0a7478044db8eba3b7a1b1c0bd09b60d8c5f68ddb1d9a396a794c4b508353b360b0815b1a5643fc6d04ddb95a63b346d081571a550d8e26d80bd06c62f9c6ed8d2921fe365c766815b1cad3b360f182809bb7376c0b08e569bb72b4c0ab8d9695a7078c85a436389b602f48b58ecd1bb645ac076875d017a0d8c79490ff02b6376487f804f01f23fbc14c80ab037a2b4a7f7c21b059609fc3cc90ad0eaa17e43008629218e372403985b30076370a6edc4db017a45ac6ed8ecc9e730c541b34ddb9bb645ac05e8f3906c53fb61e2841a9e733ce487f8f5f82ce056c6ea4f5b805e0ffa79cc0c302c2056c85a8ce89bb7136c05e916b1bb63b365da816119f643fc0ad8d669bb745ac3ae80bd06c6376c00b804f21aa05840ad8ce89bb73ca487f8ddb02b637626edd0ff039603b410d80630596020c043815b1ba6112c33e90ad053202bc23c90c1093e128c25384a51b92376c7668dd69e631ad43774f2982c2056c85b8ce889b7136c794902b04ce3d347ae85ef1d793ca626d8f311e513cd616685ff0cf2416489b4f29a056099c7948f370bde))) (q (q (ReplayFast.packedGroup 6 0x2fda1d1c033013205ec05a8c2503c642741d1417b816a386405a84cd01ba0264019817b226607843b28209161e1d5c0e24b0f85be07848cc476597ee4654023807b08aa2fb23b1c1e3042105ee05a84cd00660e8c0bd80dd1a361d5e0f082df218a08220bdc0b517ee0e8c8208199235902d60199135016a44fc01984cd013202d40f090b70ec502d61d184cd016a037404c82d3043600cc7108b9f021605ec16f81e3207608220bdc10b043630140bd873703ca448a1d1c4cd00662e240778b0e82f70b4c10d8c05184e0d841a6828302f61d5c3b285a107452e26266809900662e245ee8b3f1cd12f7606e8bdd184a078c10481b71a373dfc0728cc4984b2fdc1328f1d20a206dc7cf8f9697bb09a454d8c2301ca3c3c5bc4b89a2662e245ee815904d230925eec269173d2e261348b88967f09a45e1476381ba086c1048199232513363b184cd167e37d40b08cfb02b61c7c6b34b3f899a1d8c59f8bdd21fe346a5eec0990ec6133459f8d2b17ba1c7c0f94d33807201ca5eed09d1eae2f747af836105a6086c03180831ade39347484d2b899a1d8c59f8d2b03de34cc8be4d37813619ca699c15b03de059c6ea474b8bd61d2a695d09d1a373d7c8be4ce98aea16c264fc4b70b6d319e303860d0d652f76737815b1b752cfe59f816102ca3a3a59fcd1102ce352a3ccc7991ade0584674479982ae056c68844cd8ec602641698033099a1e6467d8b3f03c2359c0af8e2c967f38640808209033206dc1318c7b1a5637e23ccc15720bd1336019876301320b4c10d8799099a2cfc68d8d22967f04040f18209036e066487f8b3f02be098c76244cd806602643b1879918ce2f7464f81c903c207947b482d30436018c0418361229e3e0c2668dae993f040410d82090332327c691d13f1b5d2f765ee81c903c2079487182d30436018c1b090cd05061d548648d231bae37642568dc9217a17e42d982631b8617bc6c14d2384360b4c1b082830eaa43246c64bdd82020b4c10d8209033206dc5ee8c9f8216057c6a84c67806602643b1879905a6086c63381e3193e346c84e8dae9a3704040f1820903320b7c82c4c9f8f32078c16f82d3020208240cc81b721fe425c59f4c678202319c68d81c903c2079464f8f689a3708240cc8f6904361cdc083810b029e36ba633c2d30436018c0418c67039207840f28c9f1f563ebc25290e7220609fc14c90931992098c14f8ec6993f0b4c10d806306c243341418755219236347824c6782020b4c1048199036e327c169821b0e6e042c5eed13f167f319c69582631b051e660808d231a6607843cc82df041208441d88dd323351e666918d3303c22f743cc810105a6086c0318f6906c207548668283093e1d5c8538b3f1da6346a691c7991a46078c8bc4d2382020b4c10d80631a6e08246a08199010e098c6914d37839207840f2915505a6086c03180831a6e33a47868d4c899b042c2664d41967e04041048211209606642e78ed71a6e35346a081d5095a433259fc10101aa0b8410482110332173c59f8ed7821205946a8c7371f592cfe69b8d511a9a075425890cc8f3304041698b3f0f320b7c0f182110762374c6628035230e1c6c0398f7f08963e126e9cd3305be021c8b5849f0b4e430416f8ed69a672f746d74799967e086c7b487991a352f760ab8d32967f2f740f182df05a62b4c59f8dd319d200dc8c3871b22ca01ca5eec2d304361e645ee8d371992067c64fc263193d2f760808b3f229240fc0cc826317b92cfe0ab91728f330404169821b00c61e647968d37167e055c6dd91a3207d3cb6169821b00c60d840ea90cd0506127c3aa87572192429c6c68ed303c20794782cdd3094a375a769c0870412036c03491669b1b0d34811479981aa0b843cc8d499a6e05947d6479983aa433478281091a92129c6a8476381320b4c10d80330f321d8c5da8bc317a22ed46c68c0521fe3b4a6c6cd8d0e3e2e7a6c6c21b021607e439b4bd19786072c5c4919102aa43cc82e4763813200cc5e88ff701fa1d8c024826900f611546c68bec9b43324c71f8e931d020a7c7964d8d84d236825f6c2d304363dd47b490bd06c246ac3a4476384ca0b4c134876305be2fb407e804700f611548b48299015e13bc1844c2b9a6630ac7344bd1806609a470c8033013209a41328bd11b193b1666b8d2b1da92f460198bd1013136866d08e6897a32f448cf8269224d36361698cc51cd23b140ce8d2a97a303f47fb826917a21d8c0df82df010e39a489981cb22d607b424f8ed697a3099407e82d304d21d8c16f8bd117db409c7f74bd18ec60b4c10d80630106435c14c827f217e39a40e58bed203a43f40f681f11ff6375a3b1c7631fa51e6604c82d3006604043cc8d8d1c422ed47b88bd09fe70b7c1844f7185a6086c03180830392078c0f081e5180a2e7c6138f0d86c23936085834d099b13340bd4e21806609948158f709b1b0404169821b1b1a2ed45c48e21033241740f182110b9e3094613815903ae43ca710c101207e39326c6cff7020236340cc82691fa60b7c0f182112336019c0438047204201ea6c6c10104d2082410681e3232a011c05684ed00f51e66019810101320b4c10d80631e1a1e645da8c231b1a2f461048199036e2de46958bd104c62fda3ccc099006609948288ff315ba37e471791a918f60a7c3cc85ef0c02) (ReplayFast.packedGroup 6 0x3f4c043808b1886066c6454d278aca33ea3ecc5110a591eae04680891fed1e963d28127024a1f623d2c7a502521eaa5c2cb8502be0d346934cdf99be30e40ce8ce0970b2e140af8d3aa01f1b3c83950038a1e15542964ffb810e02240e14ff78a3216427f7cfef069a337c6b081a118b53dd61c58f749fdf021c0448deb19e206846374fd3810e022c0448c711bda06846794809872a0e644044faf806a2a6e2548a9a9f5b023404591129eeb09041624d0b810e022467accf5191b3dd4685819f191933d667a8dee9f5714442be4f9f8a1212627cbc5970af93e161ca83b69f070094064814e9eff19643454cf599ea068463a4f75833606746244f71833e325a406c59710193da611382290d653d7e1b7838f01593d5e2db80c30a0d3cf608285069e5b0b5c0ee87329e431b1437b4f1d82023c3e0f180da9e1b0404782c1e501b53c06261842085570b6c1558ed7843e0a5a769c04b00f53b1e318862d14653b163158e93a0063c4c3018fe09d230af41374e8d9c56036c04483809cf70bd41da435798a6057c61c434f869e1a541ab4e6f853643da72bc67b00e139362bb84649c7f0a7404990ef21ed38b630882549b9300fc6e44e2b81160b9406d4e218e221c7270cc059006137e610c829f21ed37661658219053609fa6e9c4af0bfa10526e4c47d0542025c85782f89b87079c6ddc115029d160e25d85829b5f07a41bc8da185ca0ea26cbc0a9038d36362ee85f29b07143c2a7852c9adf177434e4d6784820d0a0a2c10f031d04fe0a28017027d354628c822490b70b941d847df8a3214d23e1c0f90a0d160e1e6841c835306a442d86b50fbe1f0c2c186ee8fbf20c43ef81a910b635361ac86ea906301fc0418405846a0a9a1fec3fd003610121b7c0f9015d0dae1868328835306a41b5883106de14da430c5190a6d0dae1b588610d7a309a6a4c6990be1350618d83809a57146429c483d87320da2417c1010ba2079481e47f989f217623d7c30d07360d4a0d4c7f9107a0484040808500fe2b742c081a910621a6c41787ae8ff3350409087f890230a3c82b47f986d62184040807f03521ebc3fc88111a56061c84085930b193506090850d0a3243ac4184d2b87260e240c3837d1a531a9437747f986d6218404090db0ff1346e0c3858c86df0204042850d0a320dba688c6bd0dbd33ee29686930dbd2f9e1208348908f08042e6482f826e0cac3ef48278a32162a2c1c08101060e1c1c58be6890f01fc0418854860b0bf41824485870e1bba1b7c58110790dae243883106de0dac423808500fe160c26384f909e6209c41783e10909331633180da8b070dac42385830ba1324e32c870497bb081c10280da890f1fe41b7836b108e160c5ee86590e16121c2ea868b03c630ae0808208890f021403f84c709e6121c4174bdd8d6e2f743774c05826e0d225eec389180a0e54408485585ea0a922c1c081010a164c2d1883d0a26160a1b7cb3f107a21541b7882f17ba20c41b588470b4630ac384870507261924649885b0d6a1bbc040808500fe121c60284c70f5e17540fa81a6992718b45f6867e98571aec368885b184f154c36f436f86d6211c2d1836f184b11c42c5436f88e20dac42385a30f3e01f42c786a90e1207a438282ed0d4619ac37780db06de13d404c82070ba92f7642a8bdd0d761b4442d862d0db92fb626385d097bb0dac42385a30a3216342c586b70102020c3848705072618dc359837717d92cfe04080850a26160256fc6a10c7d15fe147864086d702042bf883d06d6204459f86ef0d6e1ad4418885b0aca2de43d7818715bd0dae5ee86ef0102020c1b58b79061e1ebc1c687de97bb020404186b917b92f0e360862d0db515fe2bf8b790f5d15fe5e18081010a2b742bf88310b261adc38486ef07263012611c28f06f53016040808307122fb61b4881097cf20445eec7df17a30c3c1b54bc38da2216c2ac8bb58d761b7a5c4c70106f92de6040807f161d2cfe040807f07121ebc587c1ff034d2bbe25b84ff01b52b76288858095a7021c07a80da841f040c1074a9b878610e43ccc415224a01ca3b2c1e5020644ba3abc03b01d21d5622280728ca7178c31f44cd81c611fc02080968577161c3a6417b8cee17f4329414d821e077c0d6818e8133063c0c9811d0b1501c614d8219215900ce01980711e422f9c04c8e5702c2056c694871f1b2d02d608090b28133026405a913f1b2d02d6790915881333c845f38d2902ca3cca038c0330132133406e80b501ce03ac03880df029a3a346498e6905a6086c0bd804f15de098c7498e3f1e7a02b424985ef1cf505ee6fa87991a2205ec73790d52232005c08b905707020e24055417b82120d8439b8283033204943aa90ed0e8a38fc11c82990156005c205414d829a05ec6629093036e013c15d82b91e020e8e35b86ee82f745ec0a6c14d18f605ec67d81651c5905360a6817b2302469a0bdd093057645ba0a6d175029a313c0b28cd6829b0b4c569814d1a9102d6019900f016a133404c803302f60e8c3ab8bf7099a037404c803304ca012403d84550eca46746d047658066467c893475781ba09a45e180e116f2013c1348a9b1e7a44c21d1c2d304362f441348c2a82f702d42668033232e2cfc13480ef184502d6266803302f602d456e8bb52352388463d80e51c5502d605a83a31c42)) (q (ReplayFast.packedGroup 6 0x10cc7fe42d9804201b46a2820300420b6403680690b9e2dec5dbcdcb02b63a125d4c2d321792dee010844d04060b642e787c180da3a24034806d02b6373a206c2f510c90b660368fdf089a3f92010c06d00ce008482d8c1f00da019c00fd05b186601b4033905b085e30ba009c01f00260cf40dc813a804301b4034806700422fd45cc854117f50086101861d1d8a173c036806900ce2ea401082d9086a2e740ae8bc085b300840368067183e01a40338541174d08be150909480bb307c2148c148043019c060842501a6141454f919d16f630cc8e6833d003e004c8d5806b00ce2f7c0368c1b0c0247342e78bc701c201fc0348ba3039a00845f886850c3230d413187c10fba0b642578bd3045e413a010c06b00ce2f7c0368c1b0c02038403f806917460734068802105de0b34344805d053a2fa414b83730712195c5db819d0f59017633a805d081a42528e6c067153e1bba8cec0c100263d7c3774ba980da019c5d4919d2397306c608842b186546765d4806d00ce46746068441183d47161d48c02a33b019c8ce51c380da019c54f8a9908522a5a8cec429086a30525d4c61d084a008c377833d233a007c0098021175204ea8cec61d0406109401186ef067a13cc06880c1003e004c8ce8bf1061246ae1c7813a97e301b40338bf0a33b01ac033919c97e32fc45f5843517dd008e01180130d6e1002762c06d00ce30c460e8435186d18ae19e86ee84074714101862b086610e420791c3108918ae10191a91096019c8d588450c563b1461951aba352212c21280d3019e03040368067235615742db8c3316da142482d51c9888a3f828e2c2032352212c03686311fc23b1610191a90aba212a6a2cd450892112c7f04d459fb211347ed461d8c3a019c0368d45170d187630e879f887210dc6ad461d80ce01a45be85411719080e03385bb0c3a155c5c685570b76187403680671836155c30e82031d8a1e7a8dbc42b181d3b16033801f0026008454f8bd3067e04ec3778ba9871e09223cfc61d00ce2fea101cba90406155c2e54203845a187421280d3018201ac03391c50a12080c342826e840746a4035806d0c3201a403391b70ade3b1461a8ba317be1e7c25782d9039a085c101904ea38f1ae48c951c59752019c2ab8c2ca36f103c42c461d975210948db91c52386155c30e51c3884a034c06084371ffa40048e18508a38b109422684390c3b034c06780c100da3f7c7ec861d0a1146de03691c5236e11348e38f151d09471e226806d00d2056c6e551b780da01a46e78f15236d471621b91a90872103c3708858a387034c067861ca38301b46a2cd47089a351230ecb6d0b6d186630e86a70c3146ee8dd844d237f10dc7bd51bb9ef210e47c74df3a37637cc0cf8c90a37706840cd8c78975346ec2258449175201b47f046958d361a542a351bd88e218fa8ddc55700da2ea40338c1aa37302a424e5197842e461a5d4c067086210cc2178c3296db1b548cb4b6b96d62db40cf8ba896d706840cd8b6a8f3308d42fb4003801e000c3cc51b782b63a228cfc389233d46d62ee85f0a367052c6b951ad80da019c61a86031835441e88382f8a35346b48d486e29047156c2af8822a353034c06791a8a35b46b40348de12356033c0608211235f056c74e51ada35a46ac03480cf018208440b38d74a35b057c8d5c06d00d2019c6188ba50a8230728d4c6d10b6d40165fd815d17313f9e0aa8b989a1334240ad816119cd342668481571ad52e865d0815517153c5e0ad8e6c9e2b033c06082109e133f9c78a8f090bfa3c5a7f3d0051fca17fc7f350058c02180c80251a7873641ea6cbc38f1b2d467e0c381c0a33b0bbc137519b82b605846755199881e373a8cbc06d00d6197c30e5195870a1bba8c9c38d0ddd464631d863d0c29461e166904e8e1f1c3c89b51818d5a1ac4115517d870e0df28bdc2d9226d45e629a8140a2ef13748bb8780a2eb011c079807aa2e7405c29c516f898610728b5c5e30c8d38fe06b80c704211cfe33385878bc618520bbc3c708ed00362c3908e80030d8414e873f02ee00040068e3e8e7f1cfc85391030e5209f40018092a2d30e243774e3f859638fa8b3c06103b6439a1eac3d50d65459606080bf078e015c018516380ae117c1ff51598232053a8aac16f06cd42c603490b0a29f02440d551498cbe451636a8704a26b1afc36d512d88ba44b4230513387c618c42f851318a32173c2c6814d10c144be0f18e2a8d7b1af436d512788e2126a891c091091535266a4832aa2330c7c0988348a1ef0e3c05482c2814313d40508498a1e7005c8a250ef87360eda76fc08d01163b7a875c2410695438e36a86650e0d436e2c985c8a1ab1b94862c08d01161a9c32250c1824e400a845c6d521152146268867e90870234044858e9077214441d8599108521462ca85a110a142ce26985c4a15b13b42ec4fef811a021c01480151fdd425e1f385f0a10308d4868507382e243e282fc5590dbd417632486f6a0b31b0436f50418cae1a2281dc6c3184d3fbe24d849909da1002685c6810c921c1a645cc8b1a160d847f75027861a04941955023861a0caa80ec087011207127fbcccd053e3b2a7f7c08701123fbc6854eb9853e0a6c65d4c9b99360a7475c4fd3811a021c27984989a0f023404485a30b1d322e0458fd3191606740cf8d069917) (q (ReplayFast.packedGroup 6 0x3ed42e18e749ce316fc2de8e70a5fb39cc7d985c11f711f1e19083230061103620687c6a5f707040e280f504214be607c8508a5ef0b9c38352f581b216c2979c6390d654bc62b88846a5df16642ab85c4a5db16648f152e58a1a1a6c97252eb8b42478a974c61b0c2e4b9e261841aa5cb493429c52e382de160291ac51324694b8617a92df83fe0eea96ec599210d4b6e150832ea5b3165c37c52d78c621b6a96ac25f0c314b4e4e4928d12354b4602780f701554b3e31186daa59b111c22084351f854b2e357837aa593127486b845aa58f146429a8861258b0f1c02b83fea5870f6c30c52c181222c3a95fc2510bce08aa95ec1ff21dd4aee28c805900aa14e295cc2ef256f0e6c1da4a578ab2295a2f6c5ed0d394ad602c8400a567144429552b186d62722957c23520294ab627791b88a5f0f9c29752ab8de60ed2954c69f0d421852953c6ab0d5e1852937c12b24dd4a960c583a722a21632951c30d02a54a86183868ea0ff0e4c83f529f898e173287dd0fb0d1d4376364839b21b94a761c48f30a40f08d4903529b89e61752895c30722554a662778686a52f1b443825295846a3d32949c05101654a46263928f85de1a32946c23506d50f561e983d4a51713e42e85289846a0cba943c6e504ba1a22942c4f90d0d4a0e3a28238a50312fc06d42a781220a9a93fc091091149f602880aca4f7192493cc2ef0d1149de17782bea26b188c89a4d1986561a6c2974d019a0234640ce8c58a44312cc91052758a4206342c65273898e1a3a938c3e724df143c297526d8a1e14b2935c55324d3143c933c3e70a5549962cc85c6a4c70dec0f48190a4c3023c587525f811a405c29a8537078e04bc018525d83fe48ea92dc6c70b421be292cc0d70761450e04685350a6e0f1c8a15257821e04ea92ac14d0ba5494e35b8484a4a3004c414524f9476189453f524d82420caa196c30d0659492e17783baa49313cc2e852478d920e6c37b5245805a006c0a0524389e61a1a911c4f3244549063139134a47f15942b48a2ea47b1a6c296523b8b2a171a91cc4ed0ba948de2ee917aa46b16842bd523383fe06aa918c5dd0c4217c2917c6c50c961bd2916c25504e148ae35a8484a4531b4c30a5227873624c2912c39322f9488e181868a96f740e4359479796f61e5a910c4bf0d15487e06a8210a43b156482c506387ca418a90dc4ed0ba1349e0958d26a4331b2c6b7521789e61a3a90ac55320b1484e276849ca42313c41fb849ca41f04ac296520d91b204ac532520b8c963c82904c1df01b5481e095832ea40b22dc31688b4a40707fc0d252018da21c228ffc10f028547f6181868ea3f7158c2b2895aa2ef07fc2e650cd81d645da000c2cf00013e1e0ea90cc9d73188c8d5409381da024a64dceb919353cb60318f2c9eaf12dc7ab417b895e05ea5f4c03f17d13b160318f868c3b10e4762420384061872763c6231d8d1d8607287609e3b0b7c78e427d85aa09f28e8c4a123a1473e0f591ce9eef00f47bb51dd8c423632716c2eb1c59430e0f890c29ebf03e47af420f83ca083a3cdc0df0f351d4e18d91dc801b07ac00642bb83d60aea171c2e30ea547e60288248a3ef09a434651f58c06000a8f9c1870b1d47c6040808317a147be26291ed85ce036a8f5c02f04a947a636086daa3cf061c8eb51e58252400a8f1c6c70de9478629a91df8d521b8a8eec38506f5434e07a90d2a0b71abc30d4f7186360e141be470f81f202c2001c0030e1d37de02a8142803f007c7b88df69a8b1b2c36086c715012dee5bd905a8f2f2dec617879718652dee5bd8d44949729841f38a4a823b1884317862d1469003608e800ca3b7085c16b824aa3b3012410951d78a3216328eac1eb0289474e2f38030a3a30f0423d84648503078414051cf897a16242da51cd8bd211bc31f51c9843a09528e1c28f057d40c616780f10cfa40c28e0c053015546ee040810b03a6427a8dbc5550ab6158452d51ab8d7e1b728bdc30d0d391e7e301917a802701a43cf8013235610dc21c8de2a35701a40338ba3086a2e9a049c1a101253c563a4913698ff195c30c4c318b12064200fc1a1033631fa009c01f02ae004a00fc01f0a821e7a00fc79f0026019c0aa8bc7003e019c78a85cf10471514618479f8026208c0ab806d00d21e7a049c2a10125467617a83baa17b11145a34f7783423dda7c3c08304361c427bbc0e10129208e033806d104630643cb8c1a9047208c033806d00d22e740098f871eed413e35485369f0f019c0368069173a173c60e853f1835208e033806d084a208c60d4f7782aa2f02762c431236d2fa615080968f8306bc104479f9b9611346e74021886a1104606401380da019c0098021170e2e34011c435171d0086009879f2381004e010802300da2fa48dd806900261f0421c8437176f15146f147c180da01a43e0844d176d2fa6036806900ce2fa460d853f17392fa603480670a7a15145d14bd388923dda00fc06d00ce2dec00f461d8c3a3f142268fc68c3b110c8e44023884a01b4377802323860b661018b5108862d1a101c42d087210dc7e7402180420b6421b84330c3a080c5e98be91f0e004c2ec4df98436413a5f4c61d0406008416c843717a62fa421c80691d3e30d60ad8de297e30b4c6fc4be98b9e004c7c64bd3884a10b421b86ef00462d2a5bdc4370872) (ReplayFast.packedGroup 6 0x432e27b90caa88f11d42c5544580b24f6a3e1c48f0f85510e30185ff1ef551060ef818ea25303c4894472f80be1cba114c297045218faa1fc3bf085214a41f64ce582c2056c6724e619cc239642a28d68a8571994a15507fa0fe1a2aa1ec6590d1150ee26985c8a8731964320543781d201ca9b4c22d04e146ce2f1857e900b20142ad87da900b50dc40291a92365346e35586a9030e346c1c48b88a36720043ed80cf018201a48d94805a86e1f6c06780c100d2201440091b384220d6c9b448058fb616643688805019e03040348211040246caa1bd21d0fb550d640286d50fed45562c6831522a93c5e6d98f1717f950ce231863e86cf0c3c1b354318c02378a710c0130b3220b2426c12b0655212e0ab815517911f6e3ed901f1095211603485611b611fd671080728fb701b4035806923521f6c3fa8d8b0a7a363a3fac14b0fe91f6e3fa814b109a1f6c1ac806d00d236d46d686010dd22112426d17f0fea1ebc426409b8da6026aa17c315072a0d42a16c06d00d631fa611c387184550ae036806b0c31024e2bf828f259500f601e8092a85302a424d51c3870e470a5f4c0e317d14f7e1c293de8f270b343c94b8582ae2e12829c60320a61e7a96dd2db0775509e093852ca84b1b4438282ed2401508e024807aa843158436d4d678716359aa0fc6d50ce21c1aa0ec2530c2d506e1c586eea83316a42ea541782064362662c661198950561708f0c9a6b34d45fd81571b61504e2cb907aa8231904171861ea81f021c046849aa81b02240468590a397080c8e5540b836a1bbaa04c4710b21501e1ca83b4a80b09a43cb54038d521aac08f53078712032406583b1260d500607980ae8003038c00053ff81be3eba9fec16102aa2e5a9fdc0c90b6d4fe630786b2a617164c2e952fb8f8e4bea4d1c9a326154bee97d8030a43f031490f53f783be423a9fac05702814fce018818325fd4fc62679330a7df19743204fe78ab62482684cd0917763f9c5c152c385360ed27a0c6570c813c8e17192c29d5f02240458380998f3c8c7a0829d198d32c664d8f1919620a8475753db811a4f6a9f6c1f106f923be1cd839911dd4fae1ca8940a75f06149d753e98b6e163a9f3c2db05c219029f2c01927c70b6c14b533981864ce29f0cf3b19860a84760476180821d829efc31b06894f760f4908ea7b70f1c01853d9878e488423b53d781b20a5a5c6d3d71a2a2e340ad8ceca7af2f1c5d181611ae52f1e0aa8157178d0f4e1e98476a61316842cc8a6a93474c242b789a2a707030c9c14c359d3e30d4619417d82fa07040f0811e8f5f1b243d753d594160e544ef53d387320eda9e8c5130a1e294a0c0c1810b194bee097818325f5268e4d089a30aca26a29e7c399131d4f362cc89fea797191432e8296a7930c7418f8030a173014c85c4563921e24842b18916a78f12dc28153c585d609529e1c3990df14f0680b8031025e14da985d30b137d4efe2b28990a77b1b144eb53bb9ed63d041d98e6aa7730e641b253b787360e644cd53b58222044c35943af83c60eba9d9c30f061a26529d8c39924154ebe290858ca75b15542af8a22a757130422f53a98aaa29929c4c02527114e9e2a9855d14314e962aa855f14414e8e2aa8916a743188c3168982a73f061c2c8539d8d5214d27c6cf8d0a8a3de29cdc0c501860ec29ccc927046a26129cbc07b04d54e562e885d90b4e2f729c9c3c5083d4e461398ed304d94e3e3128a7ca71b13e422f538b85be0ec29aed35d0db54dee1f3937aa71300540a0901ca70f24ac11a8988a70b24b473d8a82a707031c2dc53818736482a9bfc39b1cf54df62c985d482ff0e241d3817f06f94dee1f28a16a6ef0f9c9bb5379874a198c383537787ca283a97bc3a525ee0dea9bac4f509ca036a9b9c12120454c5e35691d38a364ba22f2c5e523a545361fa914c8bcf179c98b5371a02e4dbe1f98538a6d704849b5536d846a4d1e197832902421a649a38538a6d70f6429d53698402052c6b55367847a091401853658832186a9b1c3b105da0ba430c53618aca405495985ef0dc14d7e32f91490d123c44343535d8d2217ca9adc0f10cf60b4484a531d82de4c729acc65f25314d5e1f383e5142928461f383e514214d5618686cf0d394d4e11a91dca6a3164c37c52698a9e49a29a7c463092d4d3626985cca47b159c094923d06554d2e1c98e7aa69304a4197534787b217d29a2c57d0d360ca29a1c4bd0b614d061ac86e6a67f3ab4211533d89a2120a99dc1c10386013c0a0533981ae140a2b5c56b12a94cde08c840aa66b1b54383533381ae141a848c46321214cc62cc85c4a65f030c42d532d82de0e4c7b8532b8402171a994d313264f014c0e2506b8a2616548355321861a4c8242dc38110b60df2992c2f50d014c8e2868590a64304a4195531f818e16da98ec12103814c6e26385930b894c6633084eb0d0d4c5e128861aa62b164c8a453138382071407a80aea62301341374f978a223e5a987c6c90ded4c362b98a5ca61727442b189a8a3f747ec4ad897f0ac625b28fdd30b23f615bc4a8530b92aa15a44b35309937215a44d14f9f810e023405f80cd1f3d4c1e044801d25fd4c163e3837aa607106c30c5301897a12fc94b52fb87124bec1be81e303814bfe1be837f01161f1a7dac08901160dfa73ac0bf019208447fd4e719ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x35fc1a68ea682930324012814f01c2200c0468087011602242fc8b9d10c6099412f82690ff646941c18819072a40447b38dab19863b9476083c302921fc2431c0e1173a218c433808701162e543ff82c1103208b412090d10fd12e56401808701161f2c5ca8819072a0bd478c8f3b04ce326a5cac7cb002a009c3dc835b04922e525cfc24929512e568028eb696eb032c06483a890c7022c4018087211621c41cd886304be096c5b8c2c119621f2a431c61910af192492347fb8d56416a3a7c35921a90b4e3c5874e84fb30fc2f78c4a81c34314371403396e209f442b8b950c02218c3fd80cb004e0954064808d010e01f40458089176600cc35784a907620e0c409839b27a62dd45d88be3039603841698df8972b032c01382550192022c0448bd517562ecc35783b117b20e0c1b087ed0736207242bcbcb0c021fec064808d004a022c0a7885702962e545cf84a90786383420a48578c5e3eb442b4bcb804a0324065802704aa2f2c0a78b929797032c01382550a822f7a5d9c08d011619125cec58701924d8a5b8c58716e2032c06483b096e31cc45b84b77819a4fea5b8c58710e2200c1cd88031f06052c5cd47ff811602248ad47f185a6086c01f8ec48f73022c04483851a811c665b88bcb05422f822c3c6d50bc652c213ec7f104fa02245d9808b17ca2a6406580bf0ffe1c6436a85870e06197c601886706c2206424283090f960bd45f547198ffe1c64a0680cd019216e238cc0cb01921aa435885870e3202245d9808b17ca300c1c187b88fff02245d9808d29111ee61b0881884fb1b4c37286d306b21ee42fc80891766022c5f280cb019200540138bdb0c36086c5d486af0e9242fc3ff8bcf04920a6482b827d23891ffe0458be5043602245d9808716ee032c064829f17e209f41ae91c48f730324012814f173a022c5f2808704ba09645f582c1179e0a6c0a587b88fe3032405f8029004a0054a8a87f10ffe053c5ce8c17178208447e9938d07fd305e0ae8c1a8fff03240128621029e545c3ff47f1810e2ddc0468c17181a11fc24d80c9004a053c3f8951782962e72a44c58f29122102a8ac0c9004a053c5ce814b0ff546862c191a10931544e017802d0649544600c807aa7fb16449fe858aaa1f0e1c15782df070207a406d550d8062063497f550b851e0e1c8e182c501ee02b2a84c38b04820afa091c31302460caaa81caa12a062d72a80d50112d9541e07d8ed2aa0b164c612550388662d4aa80c3e712c153fe07580e91641447688e8616a9fb12f4262863ea9f71a6419454f9891e03e42598504a9ef110c5a654f5842e53ce1669136a9e3124420154ef84aa09aaa76c029084553ae23e90cca7df1a849f754e98d6a1adc35c8a2112b6539e09588b6a9cb1b0c36e54e391a204ac52d54e18d6a1adc8db54df809a4262a6ec6b72131536e3168a1ea9b31ad435b94d4905f15b435b94d1105e188c52b54d7918604a444547a582421bb435b86b9203a1e92a6aca650c422982a69c6630d11534631686b7299f188c52f54cd91aa188446c54cba82a1a1a417c4f9224220bc3fc54c98d6a1ae40948984a98f03e4079845ea87f010ca1f54c5a81a16c2a61c5e30c8153062f194bf8cca190293bc39520220ed413b9276a97b1adc8124eb785ea3adaa5dc5850b6152e633285e30daa185aa5bc59123aa162aa5ac28b20ad52ce324867ea963199430a4f5b80323d6aa57c04f016552b62a992b2a82b1314a0a54ab88e247caa54c35b04d9529e26284bd0ca54fb60f593eca94b1b1c37c5401808e5002a51c0570a6952861d0831506c93d062f18f408bbf1d243928be90bbe0f742f8549f891e013c1b7549d821e044c2c6549b89e61252a4cc6570ca5505e04582e7282d525e37681c0a3eb06840cd8c6ea1773d9c3008ee4a0a715545304e0da1762ea26f8c08301023832687c4af23e9343606f80729a0b12d42104d0187c617c21a9c3530d36152a647c5d10206174a63bcc77033e066c6474c7798ee06846f84cf999f23132678ccf1188133de6808cf719ff314c67f819d1a2933dea4b8cf1042e33e46828cf7033a343267ccd0f033a33e2682c4af20a533c6678819d1a09525e6258c41189a12bc10b9053877e10a48295495885214a445654939cfe3a7c2148e88a00b1f2c11a87e897df524c8024b97972e059c0ad8da4972f2e5c0ae8beea927059c0ad8db0a92300ac09d548f80520ffaa46c10b02f1522e7b48296813307a41bc8098a91330742bb8c16a90f00ac2055485897a05da5bec15d16f9520e0f785370a3a053aa40c575032151fe7b48f2499df056c6774d65839e3592a3ec3ff005a04ea001c601000551ee2288746a8f30f0c2548414a8ef030c06b8504a8df005ca3753fd83d6063a672c1ef21692e0667293fd170151d6041808118e151ce1698ec4a8e3052c4da546f805a0ffaa36c2290c8551ae81585d8a8d30e3c79854678402233a97ec1e1042139c673892fca8cb42d420580c3002e01eaa31c4bb079a108a78ac20103f2234a766c42f1d993b167628f14a8c3168c2c6545f81d2441c039545d85d64722a2dc4a109bd516602c8248a8af0e141a4535d8c5a4d72a2ac4bd08ed514e48b8567124151462b9856d12294e8e2b093a2a89f178c30b544da02e14d2a25c50908d6126aa24c2771d654886910865b0c7d) (ReplayFast.packedGroup 6 0x1d9c3c687390efa13840fb859b0ab2171a65dc36d071e3c92658c3070d1e03fc13a4ca7994e30442198fca994f109c2168c2c99370c0ca844c899912323475c93d4991b281c1ca89d899134edc75c890587360e644cb48ef91de23fc1ca890498bf317c5ec85670ada29ea643d1c904e931de6b885bd1ae92eee7358bbb02be35aa631d3b727a9317e9db83990f820e6c9df4c4b82be05940b38ce096d70e1c5b54c3f987e0a7c14d8c62987f317c14e8d7c982f5144a294bf1803202b41604beb8c22130c17591eb08452f961df8dd297c7128c2e1842f09c12f862d3918e97ab2d9c5a9860316252f3e02c8402979b013c0a14b5580a61adc1e394f0962b11eca2d47ed8fda0b12586cb0d0bfe18045aa4b0d962a17f45864bb180a653725cfc6d30cae513a5b5d05703d20dea45fc8bf0252221a00fc6b5003e1bba577c129024e2232448c939046a23da433c1f91ced1ffe11691c28f830e641cd89948e9f16d43a780da803f007c37147198236063a011c0ff2845007e5e78867096e1f048bf86a90d561a9c36990c517622f2c05e84ff09e6173c57786eb03de07c40f585a50ffe19141c1948508ee00b400d8f5f003e0cf48bc401f837e01ec5e68719003e01ec9d68b6b173e080c01147ff90ce45fc5d886eb218a1f043538bcb15de16940f581ef0b9e13cc36980bd0d522f3c25b82bd17c2224434282ad0c7e521423b835904d2098c017802d00364f8c8bc8389179a007c3ff8b6b19ed2f365f28b8c9123219c3538bcb22fe2ec42798be10da60af486287c115de07ac0f881ef0b9e02f45e7859317aa06fc5e68be317ca0ff45f588b9234e22425f5cbeb0bde18947818dc51f360d3444c4beb9ab6524c0aa8de297cb157c2aa88ac97c7007c38c83fd17c6058c63b81590bde35da5f1c54119bd2f3686288670f8245fc5d886a717962bbc0f58bd50b9e13cc5f081bf0d12192437581ef09fe1b4c05e8bcf0b261ffc769833b17c62e345e68b6b82ca2daa3ffc3fd0ffe361468f81551c851ffe3ff815d02c6338a5f1ced3171a4eb48d388930aa222425f0cf5f056a006414b83890e1d1ffe0df8e3b1c7a340c3ff949497b70e6c9e74bd993820e544fc4bd58dd62f3c19e8bd5071e04fa5eacbcf10ce45fc5d886eb0d121b4c15e86a7179613fc35a833d0c7604fc8b48759279654441374bcf8dc63cc48bf8867176243143e086a717962bbc2d285cf0da602f43548535205218fc32286490d0a1bac15e85350a6e0cf438f8121205609bc116875907122f365e68bcf065e491c4ae4bcf865e24c25e6cbcd065e24ec43d855f081e07e47424bcd8296157c6f18ba30872372a5e5d3e70cba1a225d8c6a9096e41242db933903d650225d5d409258d2e7e00f8cf5173e0e842aa89a0973f15544f148678f821a1c32d90fb0d1e1b8c8628f0d0d761aac35488670c920bbc2c9917f0bb2430c82485b703d6164431d83830dea26aca0389ee973b03f4438c04d00f5219e343868f0cae02f4433461d8c3a21c47e6842d185d21c621984271829219ea0286ea904310f47ec47c1802645fc41687c1234e1fba3e0c6e30b2645fc3e08013105a168441047c18d52219c798858d0ba6033c06087c090cf45fc8d48e210fb5218e09b838d20392176046808b01120e0c358859090571444a134813810e022c7ba401f803e33fa00ed01f00391fb600a80270fd91fd62b68cfa8fdb0c0c12447cb8b2a17123a7c0cd0192023404493e884f30f9c298401d803a0334014904504f115e6181868884f309e4401827b0c921994923887084f3007406694ec80670e6437b401d84f200743dc80cb0192009c12a83a90066206440983590dce20743f690ba806709e4065802704aa00743dc8f830066032404483a90f961d3c4018315072a218c2bc882b0fea18040a58db890570074019806f019202fc0438089067e1884312886710564e3410881bf191a1ed22bcc8030d9a032c064801d0f720ea413c802704aa3e0c0468089234a17742bc884126461a723e5c01d04f21d3c42e4279803a09e4374c3590dd109ee046808b22d509e6019801d0f72021c0458f751f06200c40c805f019602fc0468087011602243e58b75072a2e74433830905ea384478c8f4519763d1c6ce827b04f212a41e180df006a46ea5cec08b1e812e56043808b058503867718642803b00cc070806f003a0054012813b0192053c05f835b0412342200ec03301c2200c0648025029e032c1ad801d1ff60e2440c83a9072a2dbe733815b1b5500761ad8803019200940a78b6f003a0e240dc8819072a36ac5b9c1571a61007600e8029002a022497f8819072a2dc60a58daa96df1fa440180c9061a032c1d48389249a40723f6c39907361fb2431ce1b0c0237f23ffcc871bd2067c68147f580be0234043807d0116022476e8dfd194e3be46c48ef71d52086406f8035021610e41e187f48fe3067c64447199be633e20a4c71902922dbc14d8b7282930a7414f8bcc8067032c00a802700660384401814910ba09543f8886316e20e5440c87b90ffe2e7a5b8c087011642ec1338b7090c7032c06483a9010e005404580270f72218c12483870585218e3dc94a88fe303840a4885d0c42219c065802704aa0324012814f1006099418182690fe242ec1d487b9200a3b0c3008ea68fe30e5440c87b9200a)) (q (ReplayFast.packedGroup 6 0x151a9d2c6c70d9e277a984d30914e1469608191a4989f0b5c6274be381de2f8a8a3c1e5228d44a62539128a6af4d5c845400183aa0002075c44b01d51c4608287109d6f019c75b4cf7871633da62cc10518b14e3ea6894d89a1b00d468647c389661f0a983c6f11a8900a601493069c7706dc71d4e43835a390a9b8c07f28e9065e0f38196a6c70e249f9535b894e4d6a9afc6d30c2d2e160378b849b93038c6e4535796da4d7a5e3c159178d4c1e00a9306a54b15849d252118b5a4a928f6c09f24212c561e28b148e8f0f6c3a384989f8718fc32284c323d9321e6438272973316245cc4ca7827604fc02b87de98330b343b34c0d80aa09223b7c4b30edd08be071822e8c3b18746538c0d088610ec60c4c0d9f8611246064ca7994e3f129a1c55320c142961e290a4a2671b6c3489132a6731714848857aa6470bc43278680a5e70eac7b752bb872a4932947d1df04494a0e325867ea50311848c4845ea49b0c5480751eb821a046429b5159a2b2427429b51db82e215f28e4c62d21d147161cc925aa3774a0c39351a98a1e509a8d2c4b90ef5463631285dd1a011fd609387f4a30f0bac1395179824e453a653cca71fb1310664785050ba12dbe1fe840100a6126238acb6f17e51c4625c8c408bbf085c03182a1007e01fc3a485df0e4a1c54388914b024608e28b5c5ad0b1e162c0f486a90e19457e06d85ab0cd6163c2c586a90d5a1c346d78646a2b7024415451378cca194a897c01b1e51443623894b70a4204f402b804f224d43ee322863f21b30b9c33950cfa9961a3a6bdc55b0aaa157c50d4c618106433a61fcd7b187e3182108c10104210d560a58354a1ab052c71050b1852a08aa84bce491b0e056c5eb505b85d2095210dc21b28e5415e0fc9082a0931ad4354862b0dc940c62ee90969ff7134c3414f75a9f617ca7a7c5db0d2241743204f4799f21ab4a044f458ae63442257c065095d3c7e1cc90de9e331d2c3224f0f8c1e182411183249e0b18bc3168a3c947f4d5c50f83e3147d3c0e2ab87ca9b27146423894b70a7119be36a85a70cde1c120c7c18f032a07ac2c54d7b811e30fc6bd82a11b253be6756841a9dbb0064015813c9d8f0ba479b4ec5818a3d3a761c02f08013b064a783e712a13afe099812d0bc93af602b8cbe917f22fc093812512d13ade07d912e9d6b457c3844ea9896611da726c4ab1c993a161ac8d669cd7043c0c84e43821e077c0c84e3b81ea013c0564e21824a05a270dc63123d1386635c93c90d6538469848a7a823b0474318862f271d3836017829705ce47325f2c47122251c5e2f58cf8895f2f9425787169bfb0a3c1c382c4848f04cc1234df98cb21c1a6f9c2ff29a537a632e8ebc9ba70fec29c4dc583f20eda6cec38f0381091e1238c509b0b00b400d813a9aff049c09488849a6b34d40938129111134d6460812512d5330e046806b05d64a0252bc56d14ad330604684bd1e0932866618cc119420a6c65c4ce791b204944c44b9983d64d0a5c1cd351706339c0b28b989707057c0ac8b82994f329c21f8c1a97df188433f4bbb97de2eea6bec6b9283535ae1fa853a980b0e346024d41a51e0ed268fd0b52805340e0f885b699ff0a3c3224cfb82724aec6284cf988e2191267bc24702720d22671c0ab01f2142a670d3710061337e07c80aa99b30e241d1477b85da3c3a394c4a501ca11f42bb81790e82429c3bd872908ca001404a4cc399863c7c14f8ebe99870a8414e8eb498b30b84342830898af03bc8c6411d9d8e047451c4c558ce612fc3224c5388d6194a628c31b28ad311621283da987b00ec21f800e987300e4039871b0ea237623b7c48d0a091d7616684a3086218043c287810ede43243ae4b15879e14e239cc79104dd0d5e0828b1485bb0b7412a400b8e7230e41ab800b188a30f2627c34d04951ce639c90b48c17182c30986b28c1318249fc4c4d8dfe4bca624c7050d4e18fa2dec1d10b792c5617090d88e732c5462481ed03e21ce2623c01b00f531160ae8c5298870d348ed4c418d0a14225b4c5e30c76185a1abc35716d130ee2469338962b2c545b4800b187a311c13483b318892c56629835702ce078461e47918c221e3626184228ee304047ae465589420f04233427d8cfa2c52005c27d18a6013462b80fb00f640ac2298c510016313213ecc570caa09f239ccc3918aa14fc62945bd894a443220ac06701fa036a164c08305aa1cca0bdc3cb1c3103ae01c800f81d601ca005c01d01f61ce403384a300ca0b24005800f0786313c0bd84bf082a180462082eb01b607240f281e318aa31242de90310f21105607d80670946150429e8c3918aa07846e190b1282a132c61d82eb188a31240ea8c4101e2461a164c2c902f731640bd8790859303ec39c84a30592105430085410a7a310461c8c5505d6078426290b08593007407d873900ce128c3b8876f21361e04621878d188a0b243c24c438ede1e0439c84a3098a31542de87850f2331143c6c269188d1e16078867d09c10b262de8c5503ca036c16482e705d6310c620821b0ecf180489b4739885e314a32ac267188d07de66c913682f717f421882d1094607dc20a87710f0a05ea0fbc00b0cf60b4407885fd0862128c03281f70f021e4439984e10caa166c363839f0df107de005867b05a203c42fe8431094601943c4863502f6) (ReplayFast.packedGroup 6 0x216206fc40d0fb6214c0368067108a004c3f787fd10be03440698673019e01ac03483590fba0ec43fb902707361eb47de8efb1b7a3e8c604865102b62e1406f8e73036e332a3fec85f01a2033c036806907621fdc1cd93b120f51fbe8bf901f10b11f6e206801300da019c3f78b6d22fe209442c845f271a131c3ed82010ae617323f7c40d108a1ff43f7942d10bd1fbe402938d24a2158400990190fdd20163ed840d285a3d1442c47fd80261cc44028824881b2114009840d22fe1ff4432882d100b4e34402486581a2033c206917f0ffa0ec4422801300da01ac0348805271a1fbc1cd814b1b1236e43008dc08ffb2194206917f01a217e406986730ffa01ac0348e93172615046c886031bcd2e4e036806b00d2019c60f815f1ba11ff6310886921de1ff2432c40d22fe03442fc80d30ce601b4035806900ce21947d48dd102ce2e9c3008b9290cb05740ad8bde881b3ae400980d1018201a4033882910ca50c410087db271a0c242068b9690cb019c0368845002620a422f84c70bf201ac432826f04820d6a432c2ef06062194aa68682a8631774033806b2862492c137543180ce01b4009882908ba0f6411685f49f5301b403580691b1e50c46e548058dc60d644024eff9f823bfc3008fa8a5870e549619010a35b04dc29d4bdf80d6019c8d68bde9ebf07047af81beaa9f0e3c15f4da39b4636faaa6c62d0c4221629c6c06d00ce4e322f6c5ed0a55211680f86eb10020304034806717762114036814b1b5a36c429e8db3228e117aaa5c5612031211600987ef02961bac4229250813701b4035809aaa9313e43454e9380da01ac74955478a8a3792aa2cda31b79550e358952b2a830a541c0532780ae4c9aa9fcd2910211d3628c874caa7b28c43178a76aa7740bc32055398c7e1914173948aaa6f0c541878938aa6b07e468b4f919f223dec2a28db4aa6705c45e85531941218bc4f6520981124822a90c6b7236e2d8a2b1d5210ac554be53b923f14b154b62299392878b0f1422980c7083520862158820a54f3f3c7f084271ff93e960788fa498f701fc0428c7a8b0b161425e83d29f4b03bc72c4f53870e0dea6d4c5410a7e3d4a6d1cda30a8a14fc7d14da39f4a15047dc4d75882e4a9a6b4cd771b820ecc6d44c7798ee35a473883b31ae931de2c98da30b7e31da6d1d52d1bb935a66d18d690b863692a96c5c11ae554ae290851f006154a64ed83951411549e38385b889c3129c33d84e0aa4b17640f285d0a07314cc81c552389f211628d2c7090ba646942e852418aa649029fcccff097e15fa6b2ca0927e62a0a27fc4ff0d15358653b854f14c907662f5828d0c8107366b081d3039a07646f74d619ac2072c0ea8d6c9ac335946b051ef857a19025b9cb7317e5441e1c3828f058543ae1c590ea84fb03c421e827c9e17022c8f7471981023c2a1bbc1e906ee1c62687c0e9220e1d5a06fc0df1a1d22a606180d70a11223e44793f911514c6e285931b184954862b485651215547e0268402aa3b15845e1551b8aaa15844df55198a32148409e551795021884541551594ce159c53d55118a823ba2a84c9270c4224aaa78c707282a1c22a76c08305961ccaa6bc5610ab628c2a5fc08300fe32caa59c4f329631a3c24c80f70d954fa6358851b0a3a4d9c60251d5801a475429b53b18a7a14fc6dc51c18d561abc30b46cb8932470424a461f871e187c461838b23ca222a30fc61f071e0e2c44583870d96229a30fc38f0c3e22726d0c0c701ae082230fc38f1b42144c2ba861f0716222c1c388a7061e1b3c34e90110bb609dc3208645097e05da6d0c387071e229ca6b838b071e52c4466888b070e229c28c836702de51848eb88db17db164ca5247b18b262fb4241461fa962187c337c303242d187e1c78387114e236430f88db073219bc36386f70df219242d088cd08e2194a365d0e5024214ea337d3b111a9187e1c788d90716222c1c388a7061e187c46a86cb0c4235bc8da83d925c9187e30f86d529620e1c2ed8665228a1c1c32085a91b41187ea58838f0f621ed437693e9098e13b427a88b70c5e17c41ec94b30daa19bc8a287070b5214d406d86ad0d620ba477c861ea7d30e3c1c586ed27d217c41ec849d056a029ca7686ad297d53b636a85390276178c9da54dd8a6a536429d53e9871e52c41c5862f116e0fd490993e90a69536628e813aa7d314ec28e93e8a9630e3ca588387076e229ca6bc395113941f62ab85130b2a41f2a69c6492379534614685eb045552c61c794028ad752c42b58966a99705c49fd54b18ae2159c4a84fab8a2205c47d5852d0b7e420a857cbe9215e1dcaa4acbdb13dd44ce3189132a91f0054a475493897e11daa44c67907692bbe0f18eb4875b12d41d648c595de2314092896ea8eb04848725473804a04eaa2dc6690ca5515e186884c911f4fe444754538476090c018460b84460c943055451884a01caa27c171024a0692a20cc8f0412174aa03c62f11b15016a6b8127024a25b2497c39b073224ba9f5d3eb1299500e10088d0a7f70e5479c53f987320e5444f4e9b9a2e212c6bb4e659cca397433c8e9a9ccb19f433b8e64a7e707e49e953e9814e04ea0aacd311cce05546d553d594ee07fc46c53cfa7660caa9dfc19b27a54ede1cc836690771eac41d53ada3aa51042eb411b823606522a3c5130b42))) (q (q (ReplayFast.packedGroup 6 0x4acc1ec9135109a4d84432484da38e25544ab931526711b6e5a28a1302a605d436d8959109a28ac4a98a251a4e22ba426d1b710992566009838f204a0c0c5ca90f70d421a7c32c8df924420a2434590cb0e09213628892b30a5a0f64090895914320c3c4268a3292b30e3c0549429038a118c97146db85320c9c36d8a2b144a25642b288b383fe171c2c991352292289a36dd1b70cbf14448e3865f116e28c40b891772566131c1ec85810db62c3a32fc511238e4acc1ec91350cbe131c45991db22ee164c8a48a2c916722c445993150b89197e8e3865f02e2476c2c0859308c6452424b92611459197e459865f20fe422a5a2c15302ea004c7e984f30cb21a2c5a285a90b4e44aa5e1c5e328212d162ea918522ad28ce45b901523d217bc2954a198a22256c43e91db0b2644d48a48956942727b42a98a0fa032263a0a9d17f02a5283611a8f7493cb0e5483a49e180a6434a4acc90912a622bc35c902482a7054c4a7ca1f121b547451046db811e4d3a162c0a905891afe35c86ee82a7054c5148a2b0c5a1b049d386da82a71afc0a9811d0bc619943208277202220164d3862d1351054e0a986be8f6346dc5e141538a22054c3d8901104ee5394a608a348f63269489b866508c615ec2c9914482a714442ee87b1062a054a3d8d1ab13511afe4f589ed0ffa2f0a34dc2e504521b74a3f4175a2fe05d2282d113100a50e20bac175141a1ec435f8a1682eb05d44868a1882eb05d4282894f14423ae450e91492932422c7a0859308c60e4c13b857b0d360d924a7c3e70a0a196434384c7116a118c24148b580261964343943d1f5a312431f8f110d4e37e2450c303287905d64f689e513c60f9c3fe92b282e705cc0ba909e837f023c0df4505a2fe141445a88a0921b49ac51548b58cca178c36a87050e0e4f7401688aba8aa18fa450c11d11420474626811d11560f9c5a248ab87ce48c451394ad146914168bf85050f63161c81691368a0b0474450811d0a0a313236ec6a907a6161489e45058a0a047428683e7168a48c42958553146914168bf8505142e285431686dd0d86267a282c505205a161c2828d91023a313408e87b1146628fc8da47b18a22118c1f38795246228b43d8857a8a0b45fc28288b5023a228445a83fd1156364245ac5e30cca191a455c11d189a0f9c7958cbb1c4622ac1b08f9d0e06191c2ed85f091570f9c9a189ec9143285c8d58a128a0b09dc28290e311421ad4368906d24023da433686390b260a5c37786b31afa0e3c18588b5141e27844a79533115522d66c888b51a6e14441f3890d23b627aa486d23123b627a245ac8ad1166143c90c48a18a0a438c4508a17141a1afe50986bf0aa64b3a450c505116a438c6c890e3023a0ff44508199121a278c48381710122388c7178c8308f61c3c719490d87ce388c0b8895891430ff408e8c4d07ce2d1448688a0968b46d4519490da46217dc48688b3046a0e344ab4959a36a27a245ac277226e047445a8959141e27840b88bd115c2506c4a74959916a44dc6c89137023a09dc1fe89590716301245ad137023a22d45078a1713c228344558a130a220e3c35f85dd0dde2b848878b449b2328645148a2726ee48c245ad137116a04741fe8958916b187c1c788ad116a49044594959a26e2564626ca21235628724acc3e711432d34377450584ee0e4c45085050d6a1b44a3f8d7d226e256450789e12a66253a4acc959143228a41f38c4c92b3256469bc9e32a6625424acc3e7189a27aca998958989b48c44f48eb312ad1416450839304ee34dc28291371b220b9414b85eb044e047431f8703189a2b845ac857716c914161c98d370a0a0e2c89b8c051b2328645148a271b130f9c9184c05980a3624a9989e29b131444095852e9a6f283c4f0817106d114161fe86ef0d4218fc332866b023a2d645a6847f08f62abc5ae80f90a0932ee7e88fc90aee388a602c95b12a23b049a148a185ca0ff445082970452089c3818665189a1ad469b48a1872609dc1468c050d6a1bbc6be8cbb11423acc43e4c0587fa3014350863f0e06199469bc11d16b22b845b28b4d0aee4ddc50c4c05851a1bbc65d861f242a22b25efc3872a7d2e5e35790c30c812e4e0099409031a309423883791e32190c26584f7013f027c24c4b85851e4b2c67f4b6da7ce03dc184436386c60de4a04436388e233e432185e306c5026661294ab0d5a11c467c80990b1d242e9bd8a2090df004ca959447006121a62d186ad0d4e162c31b882c90cb4abc485485f8d661d2e009874a90b3004c2d18d07234a20b2429d4e71441211633291b2905b168c382482988e6457a412c6650b0e0f6c32948058bd25152400c5a30ba51ff62a989e28fef33946e191d68fdf19948a247dda7ee071a3edc1df035a0822328c013010e2f34018901709ab0fcc29a41b79c7606dc09d9117027d10361bc8192877f0efc1f640df80da0d12069c0670691034609b806d1809033e26a909e818301b41a4409b8aaa4182036c6b10a6d01ae82786e280d315d423b40678d6214e2009c7db081a037ca15806d0026034406780c100d2019c04d83b100d620a4437880108be0e6c0a58dbd17364ec40b38dbf228e35b2035c0d100da01ac30c80d31a6e194443487ad8ac23442328c56100d23444a1a814b0c5a378a06fc40d0fde217c3fe80df1a22) (ReplayFast.packedGroup 6 0x164988507f8b721752837c303224106560878194a07b04c4018502188e6162a80cc12f0061405e0978d269ed3164ca4e4f4585ea43d2049c38701253c16087813c900b3c147a288051ed2481480ac1f921dd3d1640288631e0a3d147b4862d0736405451491e70b2641ea80ac39b1f553d167828f691e8a34427e8c3a128253f0e1db81f51f853f2627985d89f874d442e941c3871e02a40e14fab8b4241ea402c153100a26aa50dca1b015238ea402c80521d13da68748f0582a626ac78294e49e8b15b4a6d4f0582a63c1451d4eb58cce19a406d4e9388020f1c24c44bb8cce1cfc25d86529c4352541ca8bdb135531de6de8c0902b639ca515cdc31ee11a6e0fc8e208cbf196434d8df882a745fc0a945b18b623ad20bac5a70cbd054e0ba819902a60834431901f146207e4515895b024a31dc4878d37a5b606aa63bc1251b8a480c69b832a945728c40fc94d7076e171c2e683930b26131c1dd8f7105de26a46e1814b18ed218e80f89ed257626a20a9c15302ea1adc7498a2b090a407c431895b024a0cba78ec4f323613a4e0a986b7232a28ae80f815302ea27b45158f1d13d9207e946895a82eb3da440f8f4502a61adc0ba86b7204a3a4c2b0928d121d05d681291691f5605d240fc81f1e893eae7d5908120b2256a7d5d059121d1a6e34d85049e1b07ec2ad90d4945705bc0b88f0d14553ea690885a328813da680f89a89e8b407c45b4f2b8bda14da78ed3fb1351330666087049e33146443094610b464952653d49d194d3c460fc919c9e1b1464a304f0b85f60c0406d4ebfa3061c2a5f3c38b17cd38ee43085370a3a07123eec019052d07163ee81c49437218429b853b0a3a146c1ff8e3b00a61f72123c5950b91060e1c480a9038a060c80e824718a208fc50d4bdf830e2f7a757c23f0bd93a4e2b0895a9d1b407c51c4e858da2330494b4e3ba64e0ffa715c471226d218e431895a858b0e3c1624e2384e238641364b9d84e22e741364e1981fa01ea6f4c6b704a217b47874cbbaa263be2510c2e1230d2876136841504e1218e11a890e903f054c296c863026e32ec29b4153a2fe054c2968a21103e3ae49ab8a1c9bcf03dc0584d9186da14120a9d17f02a534de0b7830b2449004e00995429a4f004c8b94ce180263c2a662c0132411330600991a49977004c9f44c4d802653c2624c01328a530160098fc297cb004c8674bdd802644aa5e8c0131e312e560098cc08bcb004c2f24b4580263afa569c0131c3128ce0098de8944b004c855417b802605ea50fc01328890d5e00983568ef7004c3bd4a1b8026338250cc0132a1d2856009950c8e9f004c3a74a1380265132508c013282d283e0099304905f004c41749e7802633124f1c013282926860099362933f004c97d498f80264f6a4acc0132781255600993c892a7004c9ba495180264d9a3e3c0130f8d253e00992fe9287004c8a1490d8026497a485c0131e1924260098e2a920f004c74648b180263c72182c013060922be0098ad2915b004c5ee476580261d92265c013099521f60098f1090a7004c81e40db8026036a426c013204100c600980308bdb004c80b417f8cb20a3c43e415382fe054c42691b70bda4854518895b10a6360a2f6c50f22d248544ad89a9061a1b3c2f6952082ff45fc0bf487d8a0a1c12426c15310530e1435f452d8a5a287c0a98829121a22b450f884d12a222b409281f91b8a0cac0d28393061605bc8ce917d120d213650f831b03f246747428906905314b4414934112a251a4483928d134120a6296894e8f6307e41dd452da2fe05fc29691b70a1e485445746c383fe4d32296c50f02fe1ec48db9215146214b48e3895a8a5b14ac29683d9024221f4487928d135105fe0a9817f0d860e141c39215116e256c903890e8d871bbc287921529d21b0a0bfc01302a60e2441491690d4a1a7c757817f25ee4dd4009939490534a94287926720b2285a361d2a50a59054e8bf81530d86213400986591f5a11c45f28829045245ac144830520de457a114c65908e22f948de82290d4e21a61728df8909b1b0c0a9884d1442219490e8a1a909b22c48db88690a561a4c36f884c9053004c06c80c701ae20a2459c65922ae1c1435486a70b1a36bca1c48b18d8621940a948699216487450848658cb2168c416886922ae1aa4a1c8daf28c11b6e09290e48d8745fc36181530db6219451088b10b26168c51891b70a1e14ac1ec85c5098e142a458c9a9062a288428786cf1ade1fbc51a48afa84e22da43ecd97237207d494f4865aa3a485450f46db929e1b6c3d8c7b1147228fc91f90608f631ec4426ca1724d228c236dc6db142a49ac51c46db8db6054c4859231146a1ff636a88588db718b4a72926b133d1b0e36189e302a61b6c4f39341247a250a36dc6d110b11b0e4f6898f0d861ff436f465f80263f4c27985a9060a3dfa0a9d17f02a5159635586af063a37e479294388ac708d49a44175941e27b20a9c153254a4164510415382a605d45098b450ac646dc2b28a2b144a22cc45745658aca28c445b8fab10a6197c4ad45658a2244d480c85650db6164c84393610cbe21f236dd149134915964588a2d262a476a2b1c6db168a471c2b18a2b12a6242451282350aca40522b1c17502a6471c50986db168a21348fd90810ac521368e3884d12b64204487484d8a22)) (q (ReplayFast.packedGroup 6 0x545a52bceb9120915ce762903304e915b62b68a570ae6406c9058a5c94e729cca8a920b1ac14d0e63193430dc315b4631925f0dc127d68d489f5257626f2957c71f032a16bc95747d9a4161f62a56cc5908b552ae8db8f6aa69f17b49a754a38d5a2ecc2f6525fa4be318a6dfc5af182a28a46df45b587561eac2da4427884e3e727ccc43108563e62a4ac14b13b5519e06a93bd190d3c5e40289a9073628f2605d2a51ed52f4e794802093e33e6c60484451f752076482942d0bba17c48c683e513e20e544d6480f9c36318a406d44d117520265e98fb3181210cc7d14715823a302c7d384371f7516d67c180cd019208342da87151e2e2024407880d1039514e7c18d08a89b27cc82b8a44a88f50b42fb5445818a0952a18c3ab041a50c2a1ac0d9242150c671087149d370c6c4aa8e0d1d3550b63128904a2df10748b7858301b251b2791cf412932195c79153cba79618fa6e3c02d1b8d4f5e1068bbaa77b03540618308a61330242168fa2a45b035414b8f412459472e18494eea2f30b8c1354c1b88424f5c60d4c5b918627dc48b8a4114a64f24048817118b53ff62ad8a7699df33bc4954e9b8d5e30a44aa4a7f8c5a29fa721ceb50c31384614b90b69b8f11d49fe4cef949e29948bc88d898671be436493bc985f17a49fb904d0ce530a6237864494e729842b38a728fb329b43ec8a60982b38442ca9308946b23645048a7720e629ba1a5ced300f601241a546d98db228e451a920b14792dce5b98daa981f18bc4954a319f3e1d2a3f8c7f1069a33d2223c5771851080e74d816119dd017660a8a31089a11042238c0e8043472c101802100b930b66e38ba6982b28c460a8443087630ba60acc1508923f32608c52d07f928c66088a31087a10fc6194a31985a11147fe4a179472285c2698a309097212c5d34ddf9c8639aca3b85d89b8f377c21f8dc6a8571ac428d903d069105ee36b817a98370f6c60d541f94a216845225417823a3e42a0ac55f29ad504e777815f1b0d306e78086469047306c4118ba2a16f31543204a2ba16e28aaa08c2e7052d4fde3208643011a1d2a608cfcf1f96112c60853e980ae10029eec02d003604f2105c0c501aa082a1a2c345145d0176101805ca37f12dc2e94bf9a37e2ffa5e9cbd317f210bc5fa4bd3886e2f4a9edc2170bbe53ca9e4c14b137d3e4e85b8ce50e1107ee53d81fb11b528a60a589d093d7133c527434593d628ec4d38fd114510d0e081850684270d0c1a2805504253df67be8ef50c023e4a9e0c22d23b91a5e1f285f10d2e14aa615c4f90ff2549461553bf89e605d42ea508d89f24a2ca91952521194ede9db93bf21c94e9e84980ab09ea17629d2c2eb0e0d033e1ee80ce8fdb022c04387ed05854e56084821aa71b2f743455305870e0c84145838116d639aa86ac02f060631241c390d4a14316240f590a0847f14ec982823f01814ce62ca9338a6f754941045377a21e1a3a6adcde3216a1c7ca3281e11ab630cc0b08e9ea6df07e49bb417d881642d408b817c879f107c1e78534831300940c446d98db220120c1c1370305138607884e0a4431b049d245478d8e151a766c0ef1d9940e63559220881b07a42064b85870e2e121e4c3c92071451e16f9032a0a7040c8a34c7b810231ea761c51b26dd28660438a1886a71b3c1a94793842e1e4a001c4390005315e00c8ec2942b074462b472983ae1ca242ec85d14293ed62b09052905f00744174ecd89463b32507cfb5141d4dde1008884a6eb16e4a2053679f4e302c2168f9ca4431ac49109460a6c7015c20151d38d52474a2f2c6d50bc942ae2798fd321554d86358851d0a3625441a3534fa60a14d24f8c3e507c627c29a1cbd907361f0478f8990a27b0fbc1fb8ad2845f01fc117456f8db215ba2f2c5e522794c7e11e8245067e3caa988c6b126de4c428f4c55d23d14c5681e895106954c4618e903d1ba62552986c5d9236d241e1d383a5120d2bbe5778708a60b0fe41f8903d1e554bfe128826d04e208ac16d807906114bee3118a0294ff188c53f52f5830e216a928c5e5222d47ae8f5840a8ab3156492845538ab2154c4b352e38c462752338c01d0daa33042d4884d0ce2507c174926b0c321ab4a3d8534a5b7007435485e70bd94b3e1868998a5970b34a2f52c987ea1272957c3ab041a07ca935c6190c2e51ec9ce5261827600c41f88d26a4bf188c4824d299a520dea92ac2bd057d47d62a9930c9bd7117c2308417080533c60c58c8d0b1e1ac49f64c8d831616420c4c387005a005c507894f050e062406d4905920a32323f8ccf123ea1fc46f552518ada26e28b9d1e7076d453627783f522e64532924c62314ad49061fc83f112a948fe2c991a6a37346e415f5225a2862182910c5a306ee1c22897d12f00f5486606a92f4a42b01e49405211818e0c22904c78d0e561c12902c66b08ed47ee06280d90a0d15be2b7952e980b0074940845f018e30128f3c1f928cd46e693e82c2a34b165453a44e789ee139c06d5173a8c64b228b5c4b70d0d457e18191c2a2930fc44ac4c05a8c630128a2c5eb0c81450e28c94b6a27b17b4359512b81864c7a757c6570d0d33de67b8eaea22f1adc28c86b2a21f13ac27e80daa1ab0a2c15f4943a19e250a81ec1392079434e2db81eb0b21433ea518536a1970074861c4f3215749245f28fc8a117) (q (ReplayFast.packedGroup 6 0x1f7c56986ad0a36088487d8fb91fa211da3acc41700ea1afc1c283ab07160e3476f85e31aea302c3ac807918021fd41168d6113eb3dac9d18d311eca3cec29482f50ac229923fac6bf071601d420b838d0eb2435c2f1807918023b7c6ba8c0b070a27d432487f507562dcc9f093a296e71fd482c913b20351fd64478bd90fea318a3acc6bf1dbe01d420b8d7518160e2c1c68385197e04663ac822d1ac204641d58b728233370c2058ce5216a00b408c858d01ae078491c84769aeb178c76f838b071a0e1435c833706824bfc3c88cbf00ee01e409e8c0113ea044c304826c997f178c76f827104ea094c17193bd109a1904308845a8f2304e49a744178d7e105c3c88c1b070a28861d58a20985f38441a34c1b80ce14e411e824529451e4620b86bf070a0eac3c88a21a68652aa3c8c6bf06820cdc20b8075070a0e2c1c681390a6a083438f86ad0a36528c5dd90d700f230044fa826d0f22288424d8fca95a730bc8bc49f598021904171826c88c31b5c35985eb185d105e35f838b070a01d460d8417045a14ec1c683ab236e3dac44789f518c5105e2f18edf068e118435886ab00ee2b4c74d84171f9635d260dc6bf06820cdc03a838b071a0e1476f85e325fe28c42308079041a30048db93ba98034f9c184446188c209d422e93bd27ce412a518c13914251ba636f8c62884f0eac5b99467216901d637586bf070a01d44314345875a108203aca310d7e01d419a8245047a0d141c2838b0d72306c4f486eb084d15a660086e92611109e1d58569023a109a4f4ccbf13d20ff2213c42726ce03fc7694a318d7e28c403a4f95a7ba4fa2600cf95180210dc7cd50499dba0b7203ac6eb00e93f6e2c184269fa3190417192d104d53ee631b8a21211d3156824853480eb01d47dc4a218c76093e62a824f045501d603a83450d7e0e2c1c283fd1c220d1ca6793e880eb0d1403a86bf071638441a3813919c6388c16e8a21057a45127dccfb9068a1afc1c58385023a38441a38fd122de00bc60d4e118d7e0e2c1c286af063a384406293e71fb647bc1364fd187560484a088f9d1f4e10a47dd4fb98d7e019c0988139068a0e2c71182bd27ee4a9c03d8a2099c74144a6d406780ce0d1a605d3610a711ba6221842918050d161a286bf070a1ba41c6886319be0eac6054cdf911e2f640939410868b3b7c1a28a2da6c214da513c0d51d8a41fa3acc5e328b63b5c32243458d7e0d0409c86b9070a0e2c19b834504a2388a2b7d1e918c50d162f18edf0bda0d1432082e3052e4f8c0629396868b182471140758ade1afc03a8335048a08f41c5838d070a1ae43ac8fb9068a32fc4f4c4010d4e38321a2c22d19be0d146719126868b0d148ee89e9134a289c51b8fd11459337e11691cb18360eac2138cdf2896031408280ff190d472e7108bd907ca511a7dcc6bf00ea28c611e824506822076a5185368eb308f41c283ab07161ba42f18863134611c43ac91b70ad2386c7dc47599f3e091411e83411e5515be35f838b00ea1404122823d06820e141d5856f0eb228c440e8c1b0dd6472a60dd16f0bd2306a518d4a30a711d661ff946f131e17a4966456f848a08f41a0838507561ba476f85e310c64b5c2b78d2728de263c322945b0eb101d65188347063a1abc35f94451f3e0e2c1c683851d3601d49889179a11e384432093e722f14c4635f94451f3e28c41a39311070a0eac37488630ad252aa03ad0d7009a01d4a25456998c615a470d4a3194621afca22838b071a083438f93dd17764fa4a744a31a9ce511409c81311462388a968d3e725a153a686b8023093928c615e8a3127ee0bac85b54e78dd2203aa25d44b0939203e35f838510c60eaca0a880f1ed54b469688309020a1272a22c6eb288930be3a58c2f01164fdaa22d445068e1ac435f83850756218c96b85370adf46dc2b752d790c6318c360855d25ae3882a22c1210d7e0e141d58863278a46dca08856f87fa15bc3198f9aa78b1afc1c2838d02720834a0a871f177601ec07e93baa397218c1fe84268443036406390b706120884135504d89f2117c756904d267d02be05781c49fb73f6c9e2826ca11f4a9c7ed91cb05d609aa057c0af0186423a1a5c2dd1c4651141a554db80461762a6bc56118c54eee1d593baa4b341646314fb78dd646da7ccc0d924b13bde2ff85fd1ded0f5e35486a707ad109e2138f991f2a10f47d044279f4e109c7db54cf8bd238367068c28a79728041ca89d2a59b43ec06c8e10a54f03140638672985f1d2c31c80cb185d48462f493ca9fb70b841844fcb88b212e47e54a21944219cc9088c869f9b318c37b4fcb8a0e01e422e4fc7a7da16da7e2cc5904e5208641092cd1fb63f342178fc690434a9c4108fcb08623f127edc43b08523f6a36ccf170db13f0608e8fc09f7346dc2d78c151f7150465ec856907ca14c298acec91f3617bc7dd51339e46195c9425007a99e29922b4cc630ad22f665ec8a4387320e6c4c84a17863a0b7613a82dd04e1207640e8e208d2f1a9c9e5456f8ade1a5a4d1c645282218fa319c3e307ca29022b7c9a30ade18cca7246bda00e285a34bc63122661a5c35e8a42a26b44d44824dc78f56371c98a537ba6f617629aece7b275146a653291a911b1406e53391a911b51d767dd8f491df63ecc3ae8fa29ac3223c631856113eb4d744fa4a7f94fe) (ReplayFast.packedGroup 6 0x316430c442787b6319c32943f791b229944158a6e85573c5c51c8e7b121d088e0a589de81833c5c6e288b6807f01d41ac80c1023a088c8ba826904ce09841558199064e14b48db8ed919b63d8c789803f22960a8410b91ba855720a4155811d07de0eac29d83d9282a11847dd43ef8d7218aa155c2ab070a0c6c628804900f63c1499740c1a38e03021e5ce9f07663d8a060c07506b2088c13088290556030419e826b8a6e1aa498b40c180ea0d64111826710520aac06088290556083443183ab0092008c03d80c304d64274a0a912b23ae0f2c6318e711b7d0f2e1d586310d821ba47dd42ab841a218c1d591b719be39cc7dd8631079509ae1d18f04844709ac29682228407080c4258b8e844701d41ac826b041a0aac19e8222879718bc9ea42ab874609ae03a83590d7220a48c991b710c60eac1068cdf13e230247398f9502c234ea111c537282a14742058b8c84433c04682868682f728cc9c641558c4a46d203ac0750d7e0e2c1c68221044605540bd826b09de442c1fb83ef060e1b2c0468955068e09942778687097e4a02135c6eb055601d40bd81550d7e0e2c1c6880f09e609ac86b834f809a3a4a135c07502f6203c2798fd30d7e0e141c58221055605541c68fc91d8a36844f08499078e100400c824504aa09ac9168bdc85571bac0aa8075044605ec1fd8ec304421afc1c5838d0d720aac7e984f30dae4d844aa86b30d0e18dca5942ab8d7e0e1403a822302aa0e341e5417b8dd6055415590f300ea0d3c11182210d7e0e3435c817b0eb2109c11e8245066a1b5c826417b8556055487980750d7e0e2c1c2817b2a3e00bc1e3921082f71afc1c6820d02aa088c11086b928a6109c11e817a884f285c1a342ab8d7e088c1c283ab0dd60aac29b8f6f003a4d821a7c6bf00ea08840aa8119069e0e2c1c2948f1eb651bc16e93e3048a287c5e8417b866a05ea1e5c1190b6a28b2155c2210d7e0e146444155844201d435f838b071a0f2c15586eb02a90d3e3449187190d0aae277910b093a0c1c86b90ed0156006416e4155855601d41e5822304421afc1c5838d070a15cc20b83ab0ada3d947b78427149608340aa8f6b2a2a051c6e18f2119ea17fc1a7889c8ae74a4c65880b08adb2f643708c6287971bac155822100ea1afc1c283ab10c628841e5856d09e63f6ca4d456d90c60f2c1d592f31eca100e3188632879750b45ec83e508c10aae60d82238d7e0e341558057071601d41a083cb196202ac3758221070a0eac11193dd1dba100c16e910b08a61d6412f93e326863dac60b856d1fee3c9a111c6bf071a0aac03a83cb0dd608841c283ab082e3224111902b08a61a3c12f8f6f0adb083485d91e71ccd088e35f822105561bac29983410d7209c416e86d704450f2e37586bf071a0aac7ca856d19c61afc03a822106820aac2b6833707160e341c283cb21963d6c16e43cb90c6015c1ec83ab08c20f2c0178f5b09e64e9c8d08808879704c402b86b90dae0f2c1ff8fd3006115b615586bf071a4f147ca4461a36a2412155c6bf00ea0e3423084170d7e0d0403a82ab009232c403d42ab8d7e0d041c682ab1dba088416e44618d7e0aac11083850dd62882213d24920b10aae35f834100ea08841c6838502720aac20b8c5510c632c403d82dd005e0bfe20f802085571afc1c68139071601d41a08cb1015604c419b8221070a1ae4155842705fe1bac2b642ff8d0e1a2422a82ff08c115b636b865b0cba4cfc230c5350fbe116435692af1766443a213c5b504ea09c43a582bd0c8a4fdca3194ac8557388c03d82bd0b6a09d416e93f717a21c44017865b0b06127430e84770fee50c2110c6bf00ea08841c583850cae3d04213868905560c741a3422184421afc03a838b071a0e1476e84278cae3d049f1868884431afc03a83850716088220bcc2b224108862f186571e823abc171926a8233013481592a100f5044e0f0915880eb044c35f838d00ea08842b687590dd60e2c1c2841700ea046408986bf071a08842b68759071630bc02b93dd080615cc8564119844201d41fc86bf02320d0411e881c8233088403a83f902261afc37586b908c230ba089c56d084e1afc1c6807504421d64375838b070a044c1a081188eb301e4815937a8227178c35f8edf0ada109c03a8221070a0e2c1c686b902260d1c35886ab063e54e489e83c72a3e09d42b993bd029e3422089c5e31dbe0e2c1c683850d720cdc02b93dd1dba04f4201811309da44344d1846b144e0a5c320860904da4ef450e456d8dd61f643ac86bf070a0eac9a18f6b0ada29ca3ecc6bf070a0e343ac8c89041a0eac3ec81551f0628b23ecc6bf04421d6403a83f90d72118619b81310a6611823acc6bf0442109c1ec8759070a0eaca554759871a0e144478bd918be049c29844278d7e0e2c110807507e23b7c2f19241084e0d045164427868e4bfc81e42218dd61d6435f838507560e2c110834118363224213826513e9109e35f838507161d6411084178682322421342218eb230bc3ac841700ea1afc1c283ab07160e3411090d700ee01e49098ad3027a4dec2638c8918161f649d18fb5275218848094c0b8ac23daa3ecc1212352406c3ec8f6918652b4e29a87df0d5a146c9bd84e91d5243ea110c6bf0eb20e3411090488feb0a4442642218d7e0cdc3ac838b071a0e1409c81310a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e68d818700261aca038c1f910e9016e12c94b8807b35f403a882900b60d64631803d00e244cc52b405b8d72464c03a83590796016c6e2889c80b701d441483cb06b2493402d43cb9afa00f4038882922660f2caa58eb913b10f2e01e86c1075b0ed493d86f686cb0c5436486f91ade164c286915480e301d41ac882906ca00f40388c9b04ee01d41ac882920f20eb44ff901113a10eb683c803d00e2326c13b88290f5a280480889d286cb0d941bdc7c127950d9690e8c6286774aec4814071a38e01d41ac8829007a19d419d83ad18c6016c1e5831506ca09dc7a0837b0bba1b341a883b7076a3c5407680710dee17fc2f943cba0f227421d6c3ad0d820f2c92f942087971b04a10862322e50eb67a0949905c62da435d83ad29ae344482f93ca875b52641d686571e820b8c30c902d16d21aec10683ab0dbe46dc3ef886108a61c7c06943ad90c63c8c1e58c63075a46341bd4427a58e48921e5c6c10c3a218a19dc07506b20f2c01e8427229a0cec414934309de15b4a8a84610c9235022b6c07506b20f2c01e837b09de20a42b6820d075639cc78a84610c9217fc346825d1df515b61d58fba86770f2c01e8427229a0cec82c455d83f2500a213c07506b25054213446186f61b147e64427905201d41ac8863084e0f2c1d58c6308c10dee1bd8a8088c308347398fbb0c4a479a213c82900ea0d6443185610c6220a41e583ab226a3eea1e5c03d1052195c94c8f22875b291c83a88ba8677156492494e4817b160c05e8826849f1d2c88b4241a23204e4a15885e847f0e0411c8e6a807f13bc964403d807e00f403a835910520eb419d83cb10260e2c1209119047e0ccc09c87910e960764146824e867700fc360882900ea0d6419d84270c4643a2213c9050d82109c8e48a0313aa0edc688831520e1109e360833a875b20a401f807506b2109c120838b075a11842ae8a0b24ee277a2aecc630716482c4ed9277141111864eb92771409109e03a8359105200fc1d683cb98c64e1463183cb0d8a1bdc905892b13b62824a1792c30bfe36321e5ca7d13ae4dfc49343ad807e1b0403a8359067601d41ac803f21d218b4803903b25c50dee46a901513ad0cee53f94208663015c0279212854b07e443c427b824e245a0a2c0910549034e069816702ba2e6a069cbbd02be35b201fc6b9232600fa02dcdc5114d00fe6be807506b215cc01f8145055609ec32480d300b60aae63194d720b109ee2f1827b05c6190213dd04f0c2d05162b9803f18a208f43dc82451e5503062f1864105c6185a02dd059018100fe01f882900ea0d643248b7329ae546c2b08144807f178c414803f075601d41ac822d04c609646b086170d76016c7dd8f491f7a1b7c33c91a8807f00fc01e85e3105201d41ac864105c6186413d845504de0414600427b85c6186413d807908a64dec8db83ab24b24c5213dc2e304de4f946f5403f84f620a42b985e31c1a46f4329864105c62da430c803f1dae254406a81931a3d00fe01e807506b20cc401f82aa866311542788c0104dd0aae15590d708a61272155c26f277a4f9c81990b5171909ae1bd83b104730dec0f48380838f08348db8b8c828b44ec9268a0a81a71584060d13b270900fe2b08555007e299a02dd3a30ac24d72021c561275100fe4619015137d00f603a8359007e047419385730db2016c8ba826904ce098462883ab007a0f64026939308c201ec7d38ecb199a3d2c77e92a7042e177c3cf8fc0807b0eac2b78ecb1a7a33347a58efd1f3a010c150821704721d14393803d076d016e03a8359007e15cc02d80c100ea0cec35f40c187b21b6408e8c51075611849c9871480b700fc03a83590db200fc02e8d05004100fe01f807500b6099c13080c1071a45d467181c70692407410282071d6a4702060c07500b609841338269007e0d648ba80c107160b1a060c6b901820cc462891750d72034c026826b13d1034e2f180d323a614e2069c8630756337c9528fbb1e92332c76486310542303a060c6b900924144199833d004601ec061939b0182051406989e90a66175c9c18bab2285034e43180c70186034c3ef907e81a74f7420d8820818316ec35c885b1e0a1d3421380c10556034c1d6855f07950eb6a0381f91d29034e2af875c81832014060855d0c620f2a060c55d0eb9016e8e386b92836016c06980c100ea20a42b6806d00b6034c060807510520eb42b6c5e30d720cfc1998139026214cc213856d0d65034e6be805b007e030436b807506b20aac06983330d7214cc213879680b7030403a83590d7216d4431862b00b516d62f180c100ea1ee418d853b263e28c412890b0818320a435c86e101820ff4246941b0bc6315c4d140c190520eac03a83590dae16d406046e180ea1ae4370833186621bba370c6e117ce01d41ac86d7018220a42f1805d07fa38345b783db0f2d1b8603a83590dae03049ee8f9517a601d47ca83590dae017406046d780ea0d6436088050c3b18c4a1043ada8f6178c29b886104d61aa4814825904a6185439f834907160b8c77140d38d7214dc3cb86a90d620eb477c405b8bc634ac29c86a90a364ba4128825904a6034c1c58edf09760b8c693841b0c823b8c02d861d091e0f4a323cc510f724c7a2daccdf254a27c22b9c3ef00e915b62b9856d04dd15ce2f1825105c6183c4c786468adb) (ReplayFast.packedGroup 6 0x52548cc8a7c816309a49de87972882139427a8c591fe6549a03ad3ab2501019e8e386b9232a02c4033807482371d142e840df8cb220146fc40d5940a235453694cb13ad02ce25f870480db01b41a34067823e02c40598339063a0c7c03382028167019c08f831f08160c7435880b1203e43ac2b280b320724ff4046847500624d041ac8077038d02ce08f831d0d5602c487580d50236019c18f840b0d5e407c320881301661b9c62d833f0691019e08f831f063a1aac35880b101be371c3d58335066e019c1f792411739064e06180c70b61037e05886e701be407c08f812110560c7419c8337027202c43c8831d0695037e08f831d0d5e1aac35880b121d603540c9833501bd064e35c95390c82019c3358176823f02c43738193023e065423080b11ace407c1998241048a0d04a8c8f050426518410691b70aba217c5dd82f504ca397a120d01f0162048412091b704f1090676e85a3293a080e09e804905b906569a080b11ace0d1c9498193023e407c388827a8327047c0588d67203e064c09081310272093c3688f1906760d2410182408327218408fc11f032602c46b38195295e048480f871f0dce316c938880c832702c4373811f0162359c35c8193045a08f4323901f024220ac3c8811d02a642a44064193823e04c409c901f024220ac3a580b11ace064c32c865e8327407c08f8121105602c46b38829295e0a94058813102721d2c6b386b907ee0f54359802f07921b740c98cc10c7e0af414885a90e563384711884d21110fde09881390e9602c41fb879105ba388c08e825f057a32821fbc02f0fb2064c15e829104da40cc2e94193a7ee4814322411f8162359c1a386e707ee1ae435f9293047a407c827819307de3e4c08f80bf0192032c00e8b750f6a200c18482090fe235a21fbd01f0bbe1fd41fb411f868e091411e8d670d724d8408f83d48c8f16d43ae837c8c670edc42595288baf3e0c5ba87b51032322c4014279848209e42b9c9bf257627da058d1c7016115b68cd8ba087df095482d93a4816335f40584359823a054c1fe92a50c663f3a058c3ef01610cee19d88fc854b20341a482038aba453a058c203007a02c42b68c508163407c1ac8203016200f435c82a50d7e219413dd1b7041a09041a4855d192e3454048827a86fb1a9ca1c433f824e002c414809128990a9636b8202848327cc95d89b484070fbc1ac901f040609048db8297041a31445158267171909061018359203e00f419982410f723144515823d048a099c1318573054a07e45c082f510f10a9615283931ee246740b78913124e21e448d891715ba069c23f92308483407c1ac820304820cce46c81f919dd090680f83590fe9080e101871f06660cf409080b106b2407c120820d052e157419f8a490c8e525443a892a867f157419f94951aed0cfe2ae837d233a3f9a14bc859052d090601e85d7007a080c19e833f02720ccc1ac901f104e1ee411f8295269e09043fb8ddf1711209e090881d0feb212c3acc1f90693227495d88a68407080c43083488e1b4aec4eb434986b2083480f80b1069229243239495125623649ea8a35012228ac62e464786b2407c3108827124d0d26106870d149e24ac46c93d501223262101c861007a0d64101801d023a14dc29d83f9269e1aa435686dd0eb233042d48c050fea1912101c0b106b2407c1018a4f292a24ac46c81f90122326439e8c6c840722ac323803d203e0d6410183490d56223a058d2931bce435c05880b304de031400c82548407099c01e904f1f26080c577903726f602fc98f48ab807a407c1ac8385209e223e152884b07260ecc685437d8aba0edc1c9816906fa51c40b7934d034a234243ec5a9075121d646c809118b921be0f1870890bf244c4938d89122d0906628831b0f721ae412042a59cf60a941db470d904e23f448d906b12410a5e50492bb13b5035614b8f2501aa0364336870c90b31574425470daa4e1c3240ec8d9103a28221fbd3a907ed212e1db919d12060e5447e482b8f6a206482b88409053240c43c90571235209e2ae919c903b415c537481380360064336866b052e11dc322480f8c82190c2f484768327064c0f481eb0e1106062d681809013542c0278dfc900b3cdc38247f79882035ca2047d98dfa22aa3e0c45d0042054a3d6c74b1c1a00c238ac71517651e7e018847517a11a5e32c8fad0c3b37e4382868710fa50f22efc5df047a00f435c85b50c3a1a5a3aecdf31dad1a5e32c86970b6a1a2c35393e32871187635392110c3a50e234bc5b51d521a5a3a6d3e328790f563a5803107aa18fc322866d052d1d169c1937a80e30804038424f8f56093a302c5dd0c091cfe32593248e2b1ab4a064711807a168c4008859191e3b146d086a9198a5182374c6d50cca178c30b86650daa1fbc76387068dc318b497d46df8a3204dca5b46d9807a196435c88650dde4a149218385067a16d435486a70a7250e431f8f5b27c64f6236bc5df007a3eb432c86b90d7e0e8c19e853b0a6e0fec354851d0bda4fdc6fc870505223cda35fc6590b6a1a9c32fd4390c7e187632c943d0d0e4f8c0178ea88bbf00f4230cfad116616b42d584608baf3ea478c40af80a602ba2dac6590cbe1c12060c6d50cca03022b9c5a324ea21ba2b7c5e316f515b6131943c88c32f74a1e43cb8bd21b543328ead0c29)) (q (ReplayFast.packedGroup 6 0x16ba3f8c7f111d5269e09a85ec8d633a348bf8a3b0d62269c86f8a2e934f269c8bf8a3b0d923f0c358d17f14760e6c4d343518d920d421bac5e329320f6c91443318a7a2eda126c1b90721089635b83f5044a13b42ec8d6b0dde484c3589525066212540dc839101ea093415a85ed06ea330ca684a03a90a40a42e849ed947a0e644f645598ab226fc2b389d0940347d4a8a4307860e23b24fac7c7070527c65e5910e93d73c1c29f8d8a800712b4001473380ca02142548732815f218429b853b0a3a02ba4f4c0590d3127865fe8577175d1fde27587f69347004c1ad49a182ba057c5e4486990d210ac2228bc08d33087c0098248895f1a642578f4e92c70f9c9374953846a254a4aaccbb0835254e009893e92a313b4964491d85ea0aa2483c0e329d9000e07482cd000522fe01b8a9a916f3d846d48da70a7a367a455cb8d189622ac5e38163172122ae6258b7d16fd223e97a85b890fb3ab490440d381a631da43ad3b11b4521a673c8439177d217e8ef853890b3344c5e281571ae1212e210841f018e311a415c7b5083d20a625c8672904f34d4462864b117d20767328e991d4a19ec73142c198920b023a2c4ed0ba254943a285b89027518c6829393092920162a78595100920362ab93f0900b144495985c50af60f648484803853e3c6a3fec4e709391fde519868687730bbc1dc47f594c204ac46a47f1922e04ac43c47d98cca2f0a3dcc5cd0b8a166478a47b59b0a2c523d5c12510f11e460b883668ebb36147614759826a4c9c29c4747826a0fe429c4745818e11ac27286ca8e2335ac19881ba8e1f0f944af470589f21fe45f2928a8dcf262431089848dbf08d448e46dd87b61d1c24d46d992fe159c4b646bd8d7a29dc4f58a3881630e1c05846d786fa00c2036c06d15011afe235946c838b192432940a5814a0712135d4c30c8a199c1e94245a292284a0ddc22529b235aa0cac6a90d5a06520bdc205040e05ea014c38900521f1c122826a82f706ec24c808d08d605ea336c249043e462a334c46f0061090e11d8243202e3122278c4f12109197e12e861681672e540594651821a4cea323d0e5263a0d9a2dec5bd134106560ca94388c6732b43018cd28c173e9c3018efc8bd30e1c14785e90c161592315c24102a5182e1b18323189108e61c3828f1bfa029c0518363010e1f1c5078239120e04cc23586428bd30e1c14791c31bfa0d8c04380a70f8e283c7cc831c8bcb0e1c147848527de1a9413545df8bba4a8a2ebc28f04d516f614a8a0e8b63143429b45738eea441204cc47119fe2e1435680988adf1464a824565851e46cc334826a8a4701547f8813a89ff0c3c96743c986420f2213cc6ad04f113562ba902c8233211408c44af84ee4ee2230c65925090fde11a82a287df177411a85f287ab0a4411543cb8a6e433ca3e8534879317ac858437d804e43521bac6ad0c810d8e2f48c2886b3146c26a40d581aa37a20b9c08102e50d2e06a860a8693004c7874347802652a21a0c38f14350cfe0278650867b10ac257433b81de16f219bc375172d06de02781b681332e4c1b18098866b1ad4a904333821e4eb218fc0e918710c7607b8a188273329c4304053851e542c0298809002e006c695831b0d5e04e4408431b99fe4fe423b4307911a02444b142dd8fbe4232152cde70e1e1a3a14bd1bf0bb109ee428933d0c9250ca13cc6dd0c7d071600b81350389093e2db8c9f098a1a2a122c295133d08fe710840f1209014ea8580531bf908f60f580da8427156c96e41c781864cca0c9cd6b1f3e17b205ec953017a22bc2ec41918ac23f9a0bfc1330c850556147837d02fd04e65b58190826719b433580da826301d42e8412d8cb2444c31f86a70329019e0828502807b13b47544013807a4d04009405b94b60f9c523401380ce00f406a831b070a1ee435c805b02622d1409980130d720354033803d0daa0c6c02d87b902622d14359812d026e148c06a831b00ce1ae41e54131a03e019c01e86d500b604e40988155236e083438f80d506361ae42f186650d6646f4286855d1ae64f24933947082ab1ff4033413181aa0c6c3dc806719f604c4928413981aa0c6c02d813900ce1ae401e86d527ba15ba09cc6b900ce03543dc8385063600f402d81390262179414a823e80b7019c01e80d527be016c62840af838a02bc99441198cca530c3f79335051221f206ac03d0dd2019e6a68066817b254c24c40b1851e08fa033c6b9232a471c033406d881e28f2033c03d1afa084c036819300ce407c12081c680db064c033914d02a601b405886df017a1f7c24681190f2d02c6036871f0426064c033914d0162054c80f820d01aa0f64a748bba81ab055406a406d84260834058901f00da14dc11e86a926c20fbc2eb42418cb24a62109c1931e3a019a101c30709fd064e35c941b203e064a058c6b9283602c20cac86901bd02c60588067203e065414b81c722164a6427782690cc24a020e3c20d236e054c2b9855d06920f940938e7d1f2a34520cacf1d03271d6431940b180ce02c48a683a3067a14ec29b886107f61aa47c986d9041a50540c9807b171902c603386b9016218ac6b540b180ce02c408fc471244902c680f8297203e054c08e86b9023e207441482f50c56019c29b8d2f068a1aa4058411fa3d6407c0a9811d024214dc1a286a9111e) (ReplayFast.packedGroup 6 0x3924000802517ad00060008eed012a392402085cf1de23bbc0258eef00023bb404a8e49000e008c03d8d21002e056405f404b88aa14f4774404180023bb481580411a42008c22a8ee900963edc777404b812a392477780011dda1f7c81b853d1de1010604a8e491dde05646c3800725f900d680f86348003000404a8e49006a45d40098eef036e34840ac8040806b000404a8e49009634841408034809702547248bd702ae010639e8d86806b504c5eb40018082361c0008ee7012a3924777941302b22f5c690803520a1010604a873d1c9100d62299510804b3bbca098165227e3482000c001087a3bca000cca5090201041ec84c70002012c01a8097011a3bac24b83c107da004c2928025002a1f5c0a081291a41025e1778bd700be120402080e5012a392404b8c3d219a1c7439190c70b761c943c187610f36137c0cc82990cea447c8a381c91dca0b249b482a2806b00045eb8ca50ed600d2025c00117ae3b8465284dd09021c9c3bc87810f3644a414e8ef51db618ec32a8eea800300040258ea70bde3bca05fd0f11b0d0006779800104ca17bc7534097894e129477a89e31de100067798013194a12041ec80e5098e3b84136867d000237ec04b84df0efe1c943b0819929ba47fc3478d351a41025e26384a3094212947748eeb1de20f3424e8a1c800319f400e848101ca02547248007012e09f489484e309be3bac77a85bb093e12943bd8ef11dca2e5410582e70332000476d409789020104072877f0e4a025c14c829d0d323b6a04ac0951b0e057477740958e3e34840b18eee806b1c8c6864007800e2f5c777941302ca3484061909c800f3bbc003843b14963bb406e80c301e603ec6528e490b8600d47738481012a06640d0819d1a4237ec5308e6b1dd615d4250857323a102560798ca514963bb401a8ee709023bbc07d8e490b8603f4770843b01ba1d843968783081a138a01ac035078a3ba201ac0f3194a01fc07d8e4901fa3b84777800714963bb406e80351dce025423c847d1dd60f1ca428a1d0aea37ec0ce81cb017e05e4083810b2202361a05fc4a300ca1d0485387830e6a0bc45f1409594963bb407d8e4901e6329477780c31d9a1dfc3928f771a42150484e8d86806b03ec72480f3194a10ec5258eed01ba12040208ecd0f021dfc3b487250a820efca1f80951b0e1494690819923b1001e0038a4b1dda3bc42e08e4901f6040413940079de2001c77480f5194a02fc72480fb006a119c775403581f62f5c01a84e114963bb4252843b219a040477080fb17ae01fc0328a4b1dda129421d80dd0186120431d8ee71db60b2c08a90bf220643f48b381d71b0e36ec6fd4115853a0b2c032827f1bb208547538a1f09ba241c0eb81db1bf604546c340bf80fe01945258eed087602fc19d871917ae03f42068ee0817f13845258eed094a1c645eb80fd1dc20b3c1658ee51db602fc3bf87770c763bac1e1847d1c9a11942a28dfb0aea361c1bc81968e3301bc0fa80c31491138677a84e11dc2040472480fd17ae030c2a28a3b1b0d138603f806514963bb4252843b01ba0b44270877d0f1e1c640ed8a6c881b19f477940f581ee03cc13940079de2001c07a8eeb081a329407b8770881b3bc400380f51dd610345eb80fd0ee33b8416882cb14ae3bd2206ca4b1dda12943b88ee10202392420681611a411dc621d80bf0f0213768638d0c881b01bc061840c81eb292c77684a5018613743c0877f218e1ddc39280f51dc203dc08080fd194a392423e8f771469103684e909681eb10ec5258eed059e0b2c7728edb01ea32942068ee71a1a0f145eb440da3a21d842ba8577033210346fd40f581e603d45eb8e4902c2425c87f8d2089bb10ec5258eed01ba137423e8ca501ee1dd4770400794963bb477884a50876001c65280f301ee03d4770877517ae017c5258eed094a03743be8719212e370c6fd40bf8876292c3ba8eec800f3bc40038d870a7e3bba003ca4b1dda3bc4252843b01ba031c06280bf000e392407d877117ae3b8401a80730e461e0c3bac7851de5119e5eb803514963bb4252843b29d5001e03f8a4b1dda3bc42528a730eea28540038a7d1dd611f42334a7d80be2f5c03c83da94e710ec5258eed01ba1df426e848108fa3b9c77583db1dde114c0b38bd68877292c77680c7084a3bbc21d842f1dce3fb47744a6d9bf6370c6c34a61833206746fd810f1861295e31d8eda949703fc0828272946b28d484b4a49a12e28ee0b08a35a13a3482517c6d1252e3cdc3834a0595861bba4ebc4e7093126161ca8a34924f08ec95f48d592123384a9347f5a41a2622386c013130a1c3446a87f52046275a386c6b70e1a2814242892691ab28bc193870d140a0e2446a9169074629849cc94c9065d28e6868822d076a3acc17782772a9d28d6a3a90691b2d191e0fa864691ab235453091e5145d235635b8485140a004c4c290250db62352518cc23051e1abc85b479f831a1e7a493c9270026261494689d6945f004c4c2476f891a40a43b78f5b07fa51bc8b28860945b407ca024a2b9dbe3ad2513c89d025626fa510d22712b921d643a9544943b1624a2a484b8296109450e884b2726107c682802d081630b250ecdcf0e7a1c7ca328e891a8e058460f4a1b8c4224f250cc55b2661285e00c94908e87407c3a186349427407c4ed4a0f8aea))) (q (q (ReplayFast.packedGroup 6 0xfec75b87c08223146c28c86ad297a3b146d0820d070e0ebc8848111242e42dc08e828d056a17b41fd849d020614ec7ae905105fe21d46a2942113d9044615683032a75035604694bd1d8a36841c385e30b0e0ebc24b863b0692040448582b7198a475c08886a90a3a09ac30d80d504be218c15583fb0ad1044608889a304e22e7482885388693125c31d83870bc602341a482510222146428d851d0bda09ac05382c08693268c136950704e5044635b86090692044429b44978bc6190430a82b1055a1aa44d1827520a203ec03d804d0a7111f631086250d61028e43182ab014511b64d1827088cf004c1b8446580260aa2216c3b70de60eec94885c88823048408e8013027a04940948411203e53342328467085a14ec1fc84691b8651ac45544699ebe1762233d01f0242004c09e8125299a11942338469038236741c4938721a22822234c121002604f40948411203e119c53b816f21f2218453744678c421c32232d01f0e1a18840908013027a04a480f949508ca1c343668013027a0c34386811d08221cf429b853b0a1a268c5c184530d3a17ec6d644658e1a18844ed443b8c5a052c971442d823a35ac208d01f29a91036316870c829b16a443794188083043c0a681ad00810fb6a7d85f4878b04a468c42cba03e23f20cdc3670336439210cc2cb043239ba0d9c9a31f1d047e35a86ef10c214640d9811e8783448427c86eb0e6209a409843bf876a4344177822d28920afa1d2c5970df50e861d0930e83a30e6c95b83b705ee074205ecec51b4207942dc847101790a06434828086fb08b41944339829633b2114c657067102961c780a4813302641144379822e102a04bc103012d001e088800683a7074ca46437580560df21b8d01f13110d963338c52819f132406743519aca23620c9c1930a6d0d2e309834a86770a84919417d82fa36aa178c399095d07461869247234e0dac83284b103a2465a13dcd0107c6176c13d42a986760d4417882a912f61994a608845051228ba1a8c2a912f624e44c082f106a209dc14794a105c10d4642b94c2860b0aa44bd86570af20bc2154c30505e20aa41a8897f0c4e22844be4351a2fe0aa649c830513020e6c154862312fe4a741b242a993020aa41709537127226041cd83050bfe0d42182c3050677407c4bf4305860a2604178833b127252f41cd83659b8a221219dc2f128d20cea1adc3870bad0cee9b7820d01e604fc6bf8d16860b45fc8d5897e85e3407c4bf917f127226041cd830505e23eac4b84305a6de43ba178d01f12fe1ad44c0893907360bc44bd916906ca0b82178c2f1203e45fc4bf42f1a03e25fc178830506731b4c9438b9e860b2604472897d26fe24e2178c64913020aa692389388363146469591271b2606c4a0441a1846a0bd4154832f03424672174d3d507750b8617489950026251c81382e111490ba680f89fe85c30dac11a946912010ace9a480f28267168c3f78132854718cc66e413382662002145caa116a610b45a6413390ca341c2d1828b0e121c2c354946103be04cc2d181030ba10a2e2d18c8f03c6341c2d1828b0ef60bb425f82b307510a2e0f1828b05460ba41d285a3252e004c1ad882d0d5251846e1858b28c609b405f8f91045a1c3409e90d10dc10a8e2d1882d0d52518468382a301b50a2e6838101051646140f188b105c220b468d820885c3078c2d184bf056747cc104428b8202168c384870b0d520b842c584bf05150a8e06c8da1030e3afa145cd070b4633143bd915128c10a1e0a5899a85033a2473f842d179109fe3ff832884fb41ac49f424992a623f210ac65706e906ce0d99408841f37047d385411f7503de009895a81eb289c49f40a39ed63d9c21b8bf2813f240c1cc892c8133026423887151e8e1c5c321879f0316197451984e7013d026623880a322d21bbc1b883730b1e164435485190a3e026424c849b09de13dc1078ebd0802013407b40998132028c8b486ef06e6163c2c885210a320e1486b8bcd01ea1b2c10780f781ee33840f788aa81ef164435691bc81eb03dc27b868e8147022c35186ed0d4a1a7c646858b014603d424c40a38d46162c646869f0d4a1bb404580a301eb13cc27392f7193d028e351939f013244443654099870e026407a8cf11afa1fb41818215058e0afc051828719c2139c345421581ea0e1c3778d7d0fda33c404c8215050e0acc4eb421586061a941c387ed05863d4c05184cb0d1103d604c83870b1211a407a86ef070e1a9418193ed22fa0e0448480a309ee085207ac09908da11a42c4808d070e00ac00b832310ba4fb41c08909060a0a1c05182c70ffa442c07a40999086026210ac38705860b1c24e828b143d076e38f93370a7105f638f933702f9075e009893c83973ad48d941b79aa21d120cecd471e02357a0cbc127024a24d20bcc04f021e06c409d4163805e006c124413da7421b9a08ac89b0c96226207ac3a3256903ce07988bd022a004c4b3820d027e0494a9a40f381ea24541c78f3101e50456079811522fe297208ac115073626e208ac9b9261e03d448a86490af2522452c41078a1a160207ac9b900264a344b340f3a03e296a05fc00128863df2055c0c505c2447204bc5cf278d025686985ae80ab005c19188110155012e2ba9028808304fc09e8055082100962a986d8800f0ce46fb4001812a) (ReplayFast.packedGroup 6 0x1f20d7c81b072a201a05dd469017618f431d82e326be0b8ca3182a2817706f4004c1e90c7607a40069469010201fc31e8009190238e405d8e310d0e2db470b867b10d6205436393c2817718f43e180b917961f72004c1e928d20b8c040807f035e00249f182db020a0064184822903520f4c05cc48f06dd002600486890f85002600480bb0172020403f8c6f190a320c63984db0bfe07da0d7c1e90c7a0034a34808100fe07c463e8e35044e1a1c1038b6d035e3852113c00d00f907c60f4863d28d2003403e81f10d0e081e2cc886a83e3134c24387bb0f9a46f42cb87bc83d302040418e0b26e20034a3486b50102020c8d18ded00fa1704704848f293e50046798161175901f60408083109e20f4170400da8d201f40408083001a4c040f481f124024a5c31b863b1c16376c3bd8ded26e2020404186590f862db47048e010b821efc17a884883e307a400694690da21ad40f8820720da020c0408e0326e237e431b91a316da37b41d98e00840f0034a3481e903e21c0c04180811c1e190404080830bc606a4a318e050bfa37c20f8d3010da21ad431d906d03e252eca3f41e9801a2e64900942503d20ea2006d4690d6a0034a05820728d2020404280831c0e0b94a3680850102020c7039469040e3c9411382e31bfe19940d486d10d6a0204042887d1c4a18047174207a8d2003436886b501020214041906d040e381c70e86391bf2468c5b68df50766384a103d469001a06f635a940a801b1b4435a808500fe020c65a8c7b037a4804836800d0c7254e20dec07f010a020c65a8daf18f506d60f8874e835f19e47194017a8d2004c12681b50e6201f47988705040e13a40d785d3002e07ac371917f0b721a9c2c490fa802f174c1c48731084e06f4a00836f002e440445544278352020403f808318e231ec171863b07a731bc64285ff190506be274807d0e0a3cc435a808100fe020c2e791a3035e22b47428c8118e231ec17282db0c7631d46398c850de61f3417a886a840f3cc41c481a90d6a020403f80830bb21744a928207234606bc6388c7b19c20b8c6428c6f0c06518c63c424d836a01f427690ad24365494103885307a606d4856820709da549490d873103521ad4040807f01063cc48b491a3035e09344a8849918e2002c25e8ce1121204a48368c851072192c41943d3836a42b410384ed2a4a486c35a808100fe020c3db8f31234606bc6388ce1090e4a643f041b580fe020c0da87d30f6e0f4c3ea842710aa1f82213c07d21850f4e398918d035106d60da8f30868b1b249e141b5871247c40da855f101506d68f887310712202c040807f03520d142078cd1036a389a1d7d1f106350a8e0d4807f01060a8c1e98ca3195218ec2fe8cae854706a41d7807f010632e431d82a287a701fc2ff860119aa18eca5f43af810a01fc6678caa8637004c3f340a58d5a147428c851b05620c6c052803086f3036435f4351957e2ae433d8ac48693008c8158538802b0054a3942ffa79e0aa2070c08b011a032c06680e0858322ec0ff8a46857715b442c42b5a03e1572158c02f0bd60ac2135c08b04d50ac6146826a84e300c43e394b484db0234334426b8c82524c322411b986a268408d41c98a7614d48c089a683672aec3774197a03e24aa024c53b009253720a6c2bb219e495c29b41398e7a33942e9411fa66e0de4359411b974e059c6bb40d5832e224c094887a80bb1e5c9c9805c81472f3c896407b8026262a030c8d70256298a010d4bd1afa368403d806122fe52f41068d7d1b4201ec03080bd014641447628d7d297a01ec010805702760e1c912811b1b0a1adc1ff84f301c20354833863e81ab20a431c86d3276902f66be94bd041a368403d8061017a0794a9281392052478205ed4bd041a35f46d0807b00c208240818387297a45fc08d811f084d028ea5e8d7d1b4201ec035806080f71ed420d4061a97a0834051814d00c23f4c27980bd0ba1018605191fd00f6028c06a94bd1d8a0e1c0a683af2932083433a8da11afa173c898868526ea0f2c0e481e10d5a191415882b5203e01844f6887480c31c3420786251fca3d547d38dcf1fae334c76884ab059e018411740d5a97a35f406a863e829b028ca5e820d0cb2488c16040a384da01ec0519137297a08347628da102a604740d98499056a22bc138814c836752f46be826b2056268c5fc81b284db01ec05182c10c9252f489b820d02660e1c6be829903ea407c30f826d05fe29bc8218ce721050bfe0a9811d10a10b06a5e820d026635f413c83ca84db2584522944f13e5028e03d94bd041a0e1c05192250235028ea5e8ec5070e0ebc03d8da11afa454c135902b014509aea6e80a7093505de80f83508223407c30f40d58d5a0f2a03dd4bd1d8a0e1c08880d5075e05dc03d80a39346028a03dd05101f6374c03d4177a97a35f41e540d582220354a5e820d1b4235f4099815302ee09ac13882bd13460ac4156826c84d752f47628da1041a0e1c135863b1d7e1c1c2e78eb70f2d05de0bb84771b0a14e2138c6a70c8250e439e89a30dfa505a135d4bd1afa1d74106808d1d8a36841c382b704e2460c35b87070c6e4ed429b411181aa0234a5e8ec51b42083435485190a3614741e9811104d609c415bc8b1189909c6046943d058222bca7c814c84d714641e986a9011a0a3431d85ed0e0e)) (q (ReplayFast.packedGroup 6 0x4c0a9895d144224c4790864925721a221a3c47d07dd0c66310873e862f4a344d542e58736403a07bd01f01ee0b943588153147a26a4004d38100110b9617281530bca218a172c9a9121e004c40f423d81e208f2141c3212a8109564d182748393004434b41818cd61afa076d34b21c500460e4818100261b44022801112c21b5438680ed20c6256c230813d206100460c080ed008a04cc36886a71fde07249e880110cb213cc31f90e108d62f742d494191162455a008c6d10daa1c3400985dd127e1f9435d8371027a418c4ad84ed0d3a46d418c8315062e0f641f583df264600444a5849d2206121c047828310aa23aa0e4c6bb184e03b20c0d1e501db011409980130da21b5435d901f0e1a4f44250896c808b011423b8bb4808b127c24786d1008a26fc4e8926913690116368804501e611dc02d9060808b127c24b86d10daa1c34354804501da20dc520918d02a60b941168235122e0c0c0e4834726ee0af412a80c303022fc2172c36b092d03b69908496808b125c18693210da2290436884770daa1c3424b94d514ca134c2ee88350d762fbc327864d1ade4d3485985f3236a3fec28b85150b36011411980ed05c9121e35386ab090d127e24f86d127a211dc25289bf24ce26d2252c6bb0da21b54386849727a248da24fc49f0da2129453b89db20d629ba252c4a50da24f4423b824102a60f9429544a5893e1b4436a870d01e62994529824120fa054a24fc6d127a2125c36a870d0d76127c250d237137d127e36893d1092e1b5438684770d761bc42ee906320c206bc1ec849f094216549079237113a50a4231857a89434d544e8449f900a4d4c49044978da2004c154896d24d22584247880512ed123e35386a9237a1bf4612448798461bfc2bf41638d4e1aac8e1828f16d64fe478540a382c6028a23bc6d1236d109e11a894a87a747e4606800a879b3fd480085771c6d049e43f812712bd0cee19d832e875f14f4aa3436f86de3bfa1d4ce3f1eb90cf660e8dcd02b63a1a0f1c1e327150b7e19e94c505bd0dbe77b860a853f03c4252829e86d30e242de43459f7e16fc73b42df867a036c4f3868905be1c1a19ec66122d6463a18dc01312dd07461858382801300240e840cf8012033a17dc00906790b96004909e85c7002439742db80124d6a158c0091e590a8e004878e853f0024873401180120042126c0090e2508f60049094845313143818d02844f169c46a421fa9861c32105cf991a05081e76083e30e1d07de13186e483e31bc40f4d17f023d06be08f81af203e07a48bf8a6e83d3047c80f815322fe3eb49ab870d0cb218ac8d888b5287a4c64814902d101e0af405f826908b9078696f8a6a8393198c17e8688835f407c08f917f03c206bc958822d039227f4187832b03d2049430f41e9a56208b40e489fd24ee27220e4c845238608e417d82b104aa21143868621047229141478841246240c41ec8a530392014a0f0c11f22fe06bc80f92d2835f004c8bf89770c5a45fc00989770d82004c8bf942112ed047e80f8a71023e004c4bc89cb03534dcc03541a38abe386a08fc01312f2295499089ca816f0a741508eb0810b021414f82a1162d021657b829d15f100f614c811f016e00f462c808481f3183c12a40bba67604fa042c4ab010a3d6424f8299017603e466b82a11daa087c0d18e8f002605846068d4a8347078450840f985ce022c07c90b91eba3a3c0b08d4b009e004c08681db028102ee14c8f33053a0a6c66b8ed500a2004c33640858c7612b425580bb00de068c1e6849f010a331a0d1c3cd053206a439c403d816e047c25584ad0962127c2c98d4f1fc602340d78ea1020607840d18f5d243e053c1e693af007a0f6a0d7c40b021a05846ae40b7896237942558dd5023e12b414c80b7035e31646cf40b7a8c6047c05b85f90c2207a401b8d8f188a01cc38d90a3175207c20f4cdb1053233b4a4f8c6903d2369414e81f18c7636620f4c2630c760a6462c8c3e823f12946ee84ad094a3f642558feb09623ffca31860d0c0e2d6c08f41bd80761d520d7c1af0c7636520d7c299053a0a6c6328d810353014405c41a3820640fa05dcfd51ea202ec668829d0c763cba05dc2990172014431d8ecf05363cba042d0451345020e0418f430cfa3e2a041c6770cf23cfa040c4b7047901fe00486010946465a03ec32f215e48ca00bc96111160244475400d84161d92004d01f001a002403f80130f6d002600b8013001201f403fc08303f2020403f81250345005e4188013002e1f3c24387e10782052c3e9855f0e6206a43128d5a810700243d3800900261e8c006928d0f41003600980170d6a1214004808100fe020c8f8800d0f45020e040807f001a1ea203ec7a316f20aa200bc0090f66020403f800d83f2069a004c009001a1f2403f8083080a0c6a006c00d17be002459f883e801b002440b83af0013005c94e8009001a0204042807f075601f440d87eb073638740de8cc880fb003400483ab0d6a0204042807f00fa201c1ca8e1d2816332203ec081010620f2004c01300fa00242c980bb0fa20d143e740bb8012164c03e91f1234e1faa03ec00d0012473c427881b0d6a020403f83ab100e0e5463a91a3040237ba004c6b500fe020c00480bb00fa502c65b407d801a01f400681af0b3202040418369103506be00681af0b32) (q (ReplayFast.packedGroup 6 0x77c0238059084a1ad412886b906e20104a7f81e7040a45b413a81b30f121e2c3af872305f2003c6868299006e0f4a102cb0304b22cca0f3c03901fb08d4a2f40598d6e018c07e843908962d3c5a490990c220ff45d8805916be11e45568b0305a242ba0efc047153a19f454f86b50d6e010a0d9c5f9031f109401a415d8c4210320abd16d1669050e80f869f0d6a1adc35c831f05421fc4a849191156d011e023804122da09d2042c041010a2a9c551829b1549042e5b280b98a7e2b5a05ac31f163902ce5868bd4808f45b402340ab82be2b42045c20503bd011e0238a93165a01640458b3901562cbc05985f90bfa517459d40b3965a01640558b2f00822c7c07486ed0d6e1ae40598bcf078e2cc445f9245036502ce0208b1f01d22cb424683171f5e2cc2055c6b708a24262045c04104e5011e02380410dda1ae458f8a9316760b4401d82731672087433c844528be0a6460681b302ca2cd2023c04707b22a4c16c845d00c5011e02086ed0d7209cc308821d008e2aa458f8a9316721d5c9c7871d0e4a2cd429481b3181a0a6416184cd0c762cc2023c21d0d7247e411d8e2c8083010402380b300c602d4055808b09863fb41258a968167022c02080ab25ce006c70c40ab816602d4045804700821a8434f86b50c360474181868501722a645a7810b015502e604580410d6a02d408e8685008e018c2188157153902ce02380b2816b011c05a408b808e022c059c25f04ba2a4a045c08b00821ad405c82690166088408e8b388167022c02080630d6a02cc58686310e1902ce05980b9808e1a8431f8aa1008e01041ed8a9900c61adc218815d07be2a72045c3472551011e02086a10d3e0adc0f38813008e197c02080630436110c59a40478082018c10d8445056e0f6c0f386dd17621254794802d0d46011ca14808b096a3c2c35282af16d6063c15c80b90d6e006c35c8143077a204c2fc86ed0c222c4c5028ae1272a2c7210dc2b700820f6c0f386dd17621254794802d0d46011ca14808b096a3c2c35282af16d6063c15c80b90d6e006c35c8143077a204c2fc834f16322af456d86110212086c5854047856e01041ed81e70dba2ec424a808f008d0d3e15b834780820f6c56f41e78d6e01041fe81e6862f2cb42498aa8856f010403182b716a610dc5b142b78082018c226843916a10a2e550824b88822a7a023c04728f6079a102c44d29ed079e02080630d6a1adc95281df969607062228b62817300ec01c8afc808f011c0208063017242e4145815d217a2a620aec42b08722a5a05ccaaf155610e4542404784be09a40ae81c11552011c05c41c18d3e1a8430d80410d6a2ce408e86850c7d05760828041225d055e1348b3282170104a00810b07b62ec424a410b84d22cbc134804100c610c459c40fd888a10f454e40ab80c61adc5a7843d08962d1c0558a98816b2a84059c269167102ae1a783fc80830104045c08b0d42023432240418d6a1adc35c8041015609a4059813f145a2acc5438167158102ce02080ab04d202d454580b31b8603f2059c0ab04d202d40208a8b292e02cc07eca8902ba2a7a05dd01f0e1902d602080b5017602cc563815f15e102ee3768ab30382055c6e18ac6816b0104376815b02c202d40e08dc3156102d6020816702b62b54059c6ed0d6e1ae46e186508157010405580b315262ba437686b70d720d1c0b081e70366043405d40b396721a8434f825f000202cc59786010c361ad43868561166902ce35a86b708aa4c3459a40ab8d6a2ce402080ab016603f412f800103be1c3408580b483bf010459c80ab01661a8485a93e7159a105423b843a8157010405980ab0d421a7c12f9365082902ce57486ed15260d1c0b0909d036501068b680b30081042e30085ff165e130c59d40b5874a036a059c69f0d46035c0f281df056e2cdc2c6824b040a0fda020c6a127ce1ad435c916d1672040434f86ed0d6e036c23b84bb08fa0c5c2308411166e2ccc0d980b5008244fc09f924515522b645668199021610ec3948b3108d602cca0f936309022cb218bc0d7018e03643508357062d11f635094fc88ef035c06387f688c31a8c81043f78d6a0fae80f8c14868f0d1c566424b8dda1ad435b86b9027e092a1efc48d07f902ae350869f01b202aa1d2c6a127cd0d1e549815b15d10c5e512863e849728b40d941f796ba2a84031950322e210fc5a640f785124f9c16140638026018c39880f680c7092c0fb8063134a0b5e18682e4849703dc398806301ee45fc51b41f781ee018c3988956838b0e642cb857b074a118c0e2415387320efa031c06302a626ac0fb801312ba092c1c78387117227bc710829f83363e12125c06302a6004c4ae830d0d9a07dc12586b1246235bc81183d90a4e143409085391445092e009895d06d608b48af927713dd018e03183170d62004c9c0893080c70c5c23e86b10c961b148ee92830dee1bd411981dd0c0a1a0403182d7053e002484d824a862f1b140fb81530af2192418b922b01ed0c5e71086f683ef054c1ef81f7062e24420fbc1f707be23c436285dd22f61ebc2a191a683ef0f7c2fc80f707de08d41a383eb0c9217f42ff868905de0fdc13b86410c861a9c2c186e503ee097475543eb81ee0dac7908bdb065e048400986b500d645a406a43df8026054c4ae88df07be1ac423e873e87bf) (ReplayFast.packedGroup 6 0x1a7c02c800500b7098430b405980020104345806302ae1ad4954811d16a610bc5ae400f80c6055c0078b2f086a2ce2007c06302ae003c5968441167100f6000803c80770004350869f283900de0c486d6800b003c00080410d161ad435b811d0b062d9c5938b5d169a125433d8a3e800345b400094e11669000600186b700022ccc0028063167210f42188b2d29be2cba002cb3900822c7c0008b330cfa007400280030dda1ad42ec9525166a174407d8ce109962cac6949529145620ba000c0030d421a7c35a803708aa2ce459a8b2f0076000430d8601105e1c3201dc003006e2ce422b8b2d04b617bc57d4037800600dc8158b2c806f1ad40028b39023a000c07f8063008210ac59786112721001635a86b700b213e4279806316720ff42018b2c8007001434f80031bf200ea001c003000a00dc04284f9008208a4344403d80821a2201dc085006e001427c8003096e00ec35286ed193e3f1c68181ef007a2cf45678541168100f635a82aa8077010401d8003098200dc00286b50d6e1a3c344912109fa00f40458a9f15122a540398a8f069a156201dc03700b60214228805f0156016c042805f008200ec0af8aca8077000c2608005006e021427e84f900821a2401d808b8e060bb40da403b810a00ec039c00500822fac344403b800a0104344803709fa000c01d8b13161200741d9808b15c900ee01d8037000a109433a92cb000a0104344865700e5022e0f28a3280e70a6401b800509de010435b86b9014609ba02fc00500821a2401b84fd00062c8c5b1801d09962d041d9905315e1016e00280410d1e00f600181ef006e0014020869f0d4613f427c82df049d00de01b8073007a018c02f84370892001402d84f3169d01cea70803c80bf018c02f828b152d017e042803d000a1ad435b83fd09e646da01eca9f000600f402f8e5b1695017e0e0806280b7018c35b83fd05b100f65a8806308722d8a001c0050d6a1adc04280fd0006018c01e82d907fa13cc8db8b5108720cd201ec003006f018c07e808b28f60212001c005010a02d402d803d010a0014277842501fa017c02086b70d722d845918b4116a203a416781dd095a0a8c38d845d16c643cc001807307662c4401b854515e24fd48a08ab080b700f4002808509fa010405c868916a62d9402d854515ad02e601e8085000a13f4020801d0d12054405c8ad516c215145a840b9800a02d4042403d81fa0214002803d017205040858b628283010434484eb09fa00743bd80b515aa056c57840b9810a001405c80b5168102e6002808508a202e405a8b4a81730014042803d0282050c05c8b6282870014042803d028201040a18acb0a7e2c8a0a1c0fd00760014042814103ba010434484ef084a19d435b86b901d20b3c68782e3053212ac32b80a328c617bc5804141816a2d8201ec0050082021434484f909fa016c01e8b2516860ecc97e8af280b73e0c0a8403d800a021407e84fd09f2010434481410d3e1c2401e92fd15d500f60028675010a03f427e84f900821a240a08147084a07740a1803b00b62c8c07482cf28be00f4171405b800a021427c84fd00b64bf457a405b81fa001402080850d1213bc27c84fd084a016c97e8ae680b700ec0ee80e9059e0b8c32b86b50d6e2804924859d00b5050e22892fd15d90506020816716462d8c00e815107662d0207ec085153e001405ac6b50d6e46dc27c92a4810b001402cc0410d1d011e33d8b5c800b1ad44d18041000a09ca01ad01f2a01003e35b83fd17621b72002c005008e01040078b21040a00d414d82bd163500d60208047000a003c5ae805904b21bb492a80fc801f003c0028035016a0af414c8085028606cc35a86b70d72104455a9093009e0504571810d02b62b220d9c6b50d7208d409e414380822c9c582829b163902d600282bd006a0104023800f29fe001437682bf01fa2c9c5828b1d016a10940fb8e5716cd02d602080050dda00d415f80fd001e2c1402394ff1a661c6c3a880b481fb1ad4075d01f2a1102d60208b27160a376458e4059806a010413a4035800a1a8415e945d0c81003e00782591525003e0028aa1203e1ad40208a91008e2a7433e86b90dda2a3492a9386800b00145508041008e02d400780050bf21bb45ae80eb16ce18445a9950300b22ce412c803481d71a8434f864901fa185205ac00f000a011c07580b50c222d745b380fd81fa2c1412c8b3881fb19ec16886b701fa109421f8b4d07fa2ec423c90af155d03f601c86b50d7219ec1b882d101f902d602380eb04a2003c00285f90d722d4c954950300b251645828039286e1c6c3b6947916b218ec05a40eb800a2a8202cd50308b6018a01ac2c7160a2d5401c943716b2449488a400f800a01045934005801e01040028259163d003e0078041000a2a440238b21089617e457c80eb0e861c82007c041000a2a440238b210896018c33b8b290c22117a002c5f9008e077c00286790cfa2d7c3088b33008e2d3c21c806308b60104a7f86ed04b2081401c8d3315361c745ab8725078e2d5455682c717d2452c23c819922c6050a002c1df0bf2011c02c842503ce0b440078259006a0104a7f85f90f0e1e2c3b6872300e634cc0028205160e1e743088afe801f079c16885f903be011c02c8425166606cc59d87870f1618443b68723165e003c002879c83cf))))) (q (q (q (ReplayFast.packedGroup 6 0x68ea078d268307107c1ed949882c7162c002415ba3ae00120abc08509f20b743fc928b2a4a06e4430853714061ab488d863e82a30f8403141478aa2018a0a1c1f9024a34da0a0c02f1026018c08e840f026f268c7bd4135901a018a068d19f000902be1c68137235a034429b80af1822490467b40a981520e2c0c181371c75047e1568084821704cc2d4822681ff04cc00240018002255207ec0010b6903de000834a81d30004a4540b980024ed205ac0010d6500be947802e80930d9c170403f8d9e0d52017c013005e00fc1fa81db009202c64d193d6810f0aa444590731295013e4c6830f141500fe6b58951009e00bc00981ba805f00fc1fa802f0a5a503c112402f87ea14ec01f8d51005e16bc1f583ab016100be1208087004e00bc1fa80b5051a090c16240b587ea13c40438027026a04bc3a581370242076c01f8d51000a300480f89a3016a36c46cd8ffd05ea064205ac2871452439413e4087826a04bc1fa808704da126a043c135025e00fc04380a90f5902c64d182ab1ed9021600086ee807f00048b48d5107ea00fc0588d6b036e14d41ac838724264c1428e8085067d02ce0098a168163354401f85af203e30544d1855d041a39b2042d40f000640f2021d36d055100fe80f80130e220fd429d80851aa200fc11c875b016100fe01f8013009e06ea01fc70d00263544002803f008641ac4908a7726a60aa2042c01307ea4d64a608845052a0a4c6b594dd009230348f6830904a9010e12491dd13b500f636e84b525f100160098085126e004c042804312ea00f40f8811f000a4dfc47140ab8bd24fe42bf80f70ce5010e0218085007a07c408f839b0d92004c7e183048087010c01e40a38c52018a042c085046a028c946832f025226da051c085046a00f437186a9268d022e2b88062810b001404288f5061a0b9447a408583d200f2041c399147101f6177912080e700048b4400580024094002405f80024092020c747048900f680f8073010617bc116805f008229bc002838f06060b1c047807d035e00f4522848b098e1a3432492471391020e02f803d148a001404183e7297a294a041c073045a017c0208a6f000a0e3c18182c7011e00f4522848b236a131c38686570d190106039807d035e004c020897680fb01f4537862f007a09ec522407d807a29141f1822d000a017c1c78303058e023c939848a80e72724009836b12ed017e00992d312ed016e11a83ec80b30f641f182dd00c5010600489c8807b004c4bb92d3008200f44fe4041802625dc0208004808f1924325821e808326144e4403d800245a4002403389a2018a007c3e500c5001680f8013000a00cc49b4005800a011c01e80410e6206bc00990270736003a002c059007a018c00281af002625d427c8937247e174202cc047204e00ce023812500664a2447a40478066004c4418873251a2252019c03d00c600140208731035e41bc02388cb11921b14325803b0066228a023c013000a00f4031906f0e6206bc023897312ea482c1cd8936808f1b8c09290e5065e408c4c9822d0fe6058a020c013119a017c4bb403d807a407c020804700b60004242805880bf409c4e4405b8db627f202cc03d203e010402381252512246a026c4f31d5d011e009803d034625da020c03d0346233201ec03d0e62232420786251096225201ec041007a109400987311056409c4e2855f081e18947f04041a182004c09f803d024a07e42af8d150e7a0ce44db403d8026157c4418937029600f48f5873112e618946f1403da1822592007d20b12e500160098005001e220c15481ff03e2047c8778936801f00140f8811f001e231c86e8894801f047c813821313850016002901f14d5001680f801312ee2334007867503c241d4167800514a604ac4b1807c800b004c80f88cd03c200144fe897724a6246c092833a800b004c00290d1001e407c466823512364edc18181ff023e06bc2ab929f1efd003e01e8041008e003c4fd88cb03fe4f4c0f44047808200f40098047110625140ff8f1f035e13640264047807a010402388a325762252023c047035e13640ff804d8aae1732023c1ff00124f4c4c94041807a004c15488c7024a0bfa01ec047008200f45348013055200240f44047807a0104021d0dd03d100f601e89c3002624dc4e381ff20ea4b841c988f518460eec18582ef04fd010601e800f0082010c1cd901f20ea29aa021d01f139101060d7811f203e29ac31784d90d060bbc17a891b108a470c9e0870c807b225400988831196002446588c7035e1364978403b80021212007d01f14dd001680f8976800717ac015829506420a0c67c926280030014001800f0002115495480410d12055c35a86b700863ed4059826116762c7c33c8b38801f001400781570dda1ad435b86b9007a04fc9c48459008e106401d930d115a46da023c00f02ae001435b803d08b21ae492286b5236e1cac2e8403d8006001400080410d6a1adc345815700860d443d291b70ba2549403c800f08b2130406d803b08222d9c0238b26801f000c002800108a64aa4020868908ae055c35a86b700863ed4059826101062ce2002c00100061adc01e8005009a0ff48e68400800b003c00080030d421a7c35a800500b60472002c00f00060014031815700021a8434f8b4d08522d4c02d8d04800b003c00080030d42) (ReplayFast.packedGroup 6 0xb0a220c37307c910fe2cc808b210d00d615f8059006910f626384f309f20afc04c9122811f0814363925b011e1bda1f5c1b702c500960f381f907d600941b843eb808a08141f583b708730e6c13f43eb83f2079a19dc64926961c2a047c20506e2192432580bb07c6194a012c087233a07a200bc1e7055207fc00b802524060484587808f0676119c022820507d6165c7cb857d0b6209f21f5c2a907c6058c24c843f253d0cee15481e7010e4b840f4402583ce0aa404381e925820afa00bc16f002e10e41f183ea802f021c0f382a903fe05bc15f8017035610e40ad82a9004a4d34932833a8873079c154855b24b90cee10280450675021e0f3820303920a24022837108760afc220843d05521b0c043843f087205bc0024439840610e41444441839201141b8843b057e079c10182890b260a0415480ff02e241da21fc1b7004910ee21f81e7055210ec2c99087004a00bc045443b887610fc0f38087000a14340db827d004a509a043c203010d10fe0e482030512079c21ec0ff02e210e221dc203051205bc21cd3fb04fd018e2278062886310c4031442f885e018a219c43300c510de21b8062886b112c031442b8872018a214c43500c5109e21e8062884b10ac0314419888a018a20ac4d900c5103e2208062881b11240314403889a018a200c55f00c50fde207806287eb15d42dc40058b1a00121f5c58f00090f962c8800487c711c400243e188e600120c5c18b00090ebe23a80048753169400243a78b5600120c6c18d0009061e0c380048663147c00242fd8a4200120abc04502ad0b7690f83a880ff03c403f40218042018a14dc84505350af60668476830303640c0400d8b9e00320e5cedf03950206044808081f30bac07c429d808a0b72067c3e9019d0a6e1c3856485231b543ec428183fe50ea101c1c9040621141c380bb008a0dc491883a30069080e0e4804506e2211405d93c10471072601d81c8838b0e6496c8693038907261018371040a0a241cc81c90c9209e693c83b4836b06d41024203840a00ec1448203039300ec14481c90409080e0238277294209fa0e4c399036a1bda0e2c1c5260d06c60e483710552080c00281b1004a09f483083d90a164c6c09e84c70d5a534c33f420386e20aa4101806309b23c0a101c0bb027a00bc8da83d904fa144415480252671072614c80c0836338ac0d880bb07b248c202cc04500b106d6364827e832b18bc03140fd846a4c9432494c304ee402205bc0fd016e32cc14d8cbc816f02dc40141758026079a0aac013040904ce32980ba825b07fc145411fa84614e2082cfbb0a823702074c105023e03a46e8411f8bfa0cc2082c3af1ba214fc7f140e993d614fc2ff8fe081bf0afc1f782c281330f8c031404581320112064c28100c502fe22c882100c5017602e8062813346c404c83a7019202fca1e86850c3a1c2c2d6811f1169026604c93790d4e2f2a04cd43d116a041451240459142037c02286a70d2d0116a1c874d0cb218fc239943901323eb405f829101d237e48ab80450b5a2f749bb92c681d350e414886590c7e026445987010b0a03a208fd0290d5214d402240dfa36204b48148195017e14d400880df2432324a08cc30f061a087a07eceb1193a0a7475d404980920aa205fc65901fa02fc870803b277e05d417e8ebe817f45fc07e81190176177400980bf0266001415f82c50a264d5207ec659017e04cc002917f002607241d18f1d057e144c162811f17c237e407e836d101d047e8bf86d50bbe02ea05fd17f08f2047c32c8479026602fc0088c930a0a080c08540bf8cb211e409983a3017e324c3838d9101f902fe23c81330cb21a9c36a94390c7e02ec15e902d134602fa08fc1330cb209e40aa86a7002250e431f8535023e4f620aac13302aa037c5f081b487bf04441d143d39e8202ea1dec2bf046a0b0a0d1d27d00a501561c38003011a029c24880310346043c02a43a5899e018a1c6c32904090e2e9778062830b0614002436785ae087c78f825886b3093c15b90dd05890d5e11a8355865e4dac1f643518b42496c9969076869f407ca714087a03e021a1a5d01f1451013e80f804e808f407c0234347a03e109a00bd01f002d0cfe80f93cc81eb407c07a42c1a03e0b02124d01f04910a1e80f828685d3407c174409fa03e027a0fdd01f03f50cee80f87f480db407c0364339a03e4e1a19ad01f0f550c7e80f920c862f407c35e4223a03e088a185d01f2a790c2680f9530860b407c67342ffa03e401217cd01f0fd10b8e80f87e485bf407c3e242d9a03e21b2168d01f14810b1680f89b48587407c48942bfa03e258215cd01f149d0ade80f8a46855f407c45d42ada03e2342146d01f11b10a2e80f88788513407c4a5427fa03e24fa13ed01f12d909ee80f89be84eb407c48b426ba03e248212fd01f1259096e80f8a7684b3407c4e84255a03e2a0a127d01f14a1092e80f8a0a8487407c53d4241a03e277a114d01f14cd089e80f89f2844b407c4814221a03e282210fd01f1335087680f89f68437407c40c4205a03e26320fbd01f114d07c680f88da83d3407c47541e7a03e222a0f0d01f1139077e80f88c283b7407c53241c18c4a018a0ddce1f1f7e15dc7d8417b89e605ea0dbc519000906d6144865d101d06ce2b78004814b146428d86ad04d602920d7cd2b0009)) (q (ReplayFast.packedGroup 6 0x22aa014c149085602da006c00d0e6200a2006c00d07f21182006c0b1005200341e3848d08920ffc852803709f606dc00e807b0ff6186472183a902b6250c31d892680f706dc1298251109a250c1d4815a806f00342468463098e0f6401b801305d100de00683c7091a04341ff400d801a03ac0ca845100520f64086819525b614dc0908013005e131c01b84c700f500de1de8249204600da086c45107e2115c014801d12b2094430c89a31f890036075819500520fc422b801d001a058c4ac400d805203ac0ca8451001a4b6c29b400d81d60654228801308ae14cc09d810f021a0f9400e89a308962eec006844d13c2057c7c640eb81d6053a0b1c251047611b2075c0eb0162004c01483710ce2095416b8a12829f03ac0b1947728de42940758a13029e40ac23a416381d6004c1b880b1005200741f98163067206242f69346831313d42728251260631644d1939082c703ac014803b226e52f40bb40b1816203ac0b1850107f612341f9830b0052131ca3d92db01161f2c0c4416388a20fe401492db02c50626122853682c703ac058802f1e7a11441f884570052071c01785871eae058c0ad894304a20622122c01d02c60f9404a810f0daa179c01841c7805e141ca638343038e17e40348ce90b0e091412185a1216a0d2c19e8ba518d64ffc6eb4245805e071c2ca90b50ab637848d788228327403412d40b1896a035c075902b03264274058819508ea284a058c3f101ae064c84e8057205600a425a84b90c32007412889590161064e8158029096a12e430c80d7003a064c1fc90b5115641541288244832703ac014850104a20fec0c940eb80520a04a3d827301d6410412e844e85d301ec24183bc85030a04075802928de3d6c4c79498850300a4246949884e71864342908a81d700a400e845707f21144075824504a218643428189934609ca075c02907f2114496d83f109f2115c00e853718fe0944018810d016101ee1f682bf006f07a489181e6805300a401b807b0176004c09e83d903124a5402f80ea8313057412d828d1e1a284a01bc013006e00a4022820501760f640c485dd297a0a0412f4189808a00dc014801300f6081405d83d903f6090494a8f8504be00ec125412f8db6092a01bc029017601ec00e83d9031204bc1fc815d04b6004c15482e906ce00dc12c4367848a0dd41b342e980260aa494a826a850308d42fa41bf85de0c0c1744189805202ec03d84c707b243740c494bd0de2156c3dc41898bba09242fa412f8052116a01bc2d7004900a603d80370052062400982d7055100a60148045006e01ec1ec812f14ea004c1549295124652f481388d2825f00a48ef8045006e004c0978cd90a6e048481181a9a5762532097c029002604bc1fc91df008a01ec2638f15048e14dc09d810f21b6056a097c029006e01ec263801303820114097898714ea4aec7868a0719b2235a097c12f0552409c467836b297a1b7a097c08b0b3204bc8f385ca825f011466c890521bd00a603d81a9115216cc014917f037e327c0974029805206a401b839b22fe493a0dfd39b1f3214220d4c07b006e00a42d9802f22fe071c8fd83b1098e327c85a8875073629e42ad8846806f00a401b807b139e131c8bf8a1913b900de03d81a907b200dc26381bf008a156c50c9177113d06fe02294bd19b206fc94a88ff11de437a0dfc0131432250201bc4c7003a0f640e084eb09de0fe41f884fd135e004c1548037112e52f494a88f6806f01146e2912307260dec01b88f6835300a403d89cd13aa01144ec81898b32131c2ad85c4805301ec33a8189032a188401783f907e247ec017917f139a26c44ec859921be0a044828029113106260ca867500f616cc26383d9005e0fe41f881c723f645fc1d88621031229d45268013130e06a44828a0721ca3e1479c89e5091604840fa816f037e235a1c0c12104e306dc29b41a98cea00a451888d7125208d4048891c831345fc33a802f038e47ec1d8839b234e164c097d15910e901ee239845709f204bc0c481a900f61b8c355806b0e3e45fc27d84e90c42004c4c3839b1b8a09c4443407b89f245fc03d84f900d61b8c355871f22fe13ec274839b002609c46e28888835313e40d48189802604f41868411065504be23983f107f2115c1ec84f9025e0574509412f89f2004c27d84e9005e1b8c355812f00d61c7c8bf84c7003a18844ee89b3070204ec44d93f31b8a448c4cc8393031223ea1c0d17f13ba09c41c9839906d22662138d25b08e2174c06983a9075624241c48187070104be035812122fe00744ea89d9127611dc097847924b64a2487288f9132e061c1384479a2fe0e4c1b4890488ef24ec09d8899021e4fcc6e281a1132e0e4c8be88f888e716cc230806b00461c7c8ef917f002611cc27983cb1eb651a460684750802070449d88f900e608d41d589051d9111ce230806b0e3e008c0e085b3080211cc0a5819513a911d6200814b08e7372c2158ba288e3173c081846b8fb6056a230c9a3089d116e0e080ba889f40ac227845b17f610aca3d8f7888b740ac2278403085251ec5fa444f889e40ac5ff8f8f086e51ec7bd444f9f12113c7bd842f1f1d11661fb80ba889f3fb40638f891f1e10344388bfe889b358c2bb8db288973e045fb816702be348c7344449896601a2222c5a10b2a090a221c2bf141a) (q (ReplayFast.packedGroup 6 0x166413540878c92192c09940478486011c12c407d85c2134c113405380260ce2001c07d010e119c07580b900fa021c18f90e50442014c00140eb80fa02e4043828d08ce050c0cb408781d6479404340eb810e03ac07a822d01fe00f411c823504e903fe07580870172077c03e8003034209d207ac08706d609ea075c087064e02e40ef821d21ca03d41ca829e810f02e40ba80130172021c78881e881cb0bdc0fe83ba81870e6432393d28173030c05c807301bf004c14440b9802609fc1ca8f3902de404413b80b9039200f40e190f703ea0ee205cc27f00fa0dc41ca8e7b03d101f60098045017208a413e807d04ea00ec10e80eb01c901f605c801304fa01f402d40b9802602e406f40f7808a081414481b501d9037e022828081730f1403ec01301be01cc03e821d04fa02e4075c045010608a203ec0df01d6003c0098073008a081414483991e3e0ed403e82a881db0e649e98f1f0df207d49be82a881d7011406f807301d60e3c07b83e701d903de1ec92ad001d03b61278153044d03ae06f80eb0ac601cc868822481d7037c91e804500e60f9c11a82c304be09ac04f92430c9244ea06fc0df01d603dc00980ed247a009207bc0eb07ce003c06f8013145a03dc19790ab077903de15f81e7221607e492540ed80260aa4156920704d503ae06f801304ea077c0a1827c81bf004c022803b010e037c114821d01cb4edc0ef40df8076004c04380df01ca09cc6c140e58026021c87280450026039404340df808a00ec009808701be4394072c0eb02560e64070c111077d037e170906f001d01a603482e08187017c03991e5017309d4840821c815705bc23183e4814b0c3c1c0832a8143029429b403d8142011400980ab06e200f4056c33921a102ae02f80a1008a004c01e8371060a4392050c0a100be004c04380a1007a021436d8110814302ac01e8013008a0282055c03d06ba004c37480bb02ba4d4c06f923121ca36241ec81210a7609d201ec0ad0156004c01e807303cd00f605c80ad007a030c14580ed26a602ea061c073015502e605680ab008a01cc14640b580260092056c0ad0026066401240ad807a409c0a182ca815700f4053c22500260a2404ec119068e0ca2034c1ff03ed014e02280e4807b00ec01e801305120e8c088812500260a24028d023043d00f61138013051200f410e851100be09cc297403d807a089c02880bb00a608740098289008a08840db821f24620f649b9853880a703fc93482e080a300f4113805101fe0b8402282210cca1b542f1913703b2118c029821d07ce1e52029c013036e02d41928117050e268c6da405181fe0b84022822102ba1b542f191370b0e52e4231879507b20f9c10e81b70a7202e407b403d81fe011400980730406211401e815d037e284c8e1830d06f900f600982031eea08b48e1805305de06fc01e9023058a3fec12c403d869e3fec0c0401b87b6125401e8500800f16848d24003a442001c00d939b00be015414780e1070e01a48e191b9045a014400183630f8e00c4408829b021e02ec4d193df040647741468a1328ae076a034c00700363e641c9805f00aa0a3c009831d04061abc3208649030e1bdc1208228800f006c02f8055051e37f488381e327162dac0f6826504c6001c684401b80be0a3c1c38b8501263d4c1bf8637097e02ac1478f5306420c8c0498b85097e0e1c1bf80e1013a030c0c5801b014e09b200dc0ad003601a2061c28f1ea60c8c0498b85097e0e1c1bf81cb290240bc1f191b8813b0a3c7a98323070e0dfc04e8b8480ab0a3c070838704a61abc191864505220dfc0d18055013b030c04e9481075e1f1a0d1c28f0d5e19049fc80ab81c20e1c6fe910704ae40bc18080ab0d5e0a3c32281cb0346062a148c28f04a61abc32093f90c8a03841c3939b06ee0cdc7fc815b00aa37f488382570156068e26a87fa80ab01540d14253851e0e1c1ad8c2316d603149c582ed2372441c321805588de0152128c0130391090609590230481061e0d8828c800b061c002421b864e0b141de836a83c308d413541b183e200240f0418185a204ac15740eb81d608a20bfc099236905ce5c58d530806355a0a0cb8b1aae10ac6a1413d84360bfc86882f88217004c129410793462dc2050c011057e0dc40f482e305ea028405d813d04a240c491891dd264a1a0c99182a904fa0f641ee83e908f608c432684d701fe14d40b9810681430d74374401186ba0284008802f299e060420d8291028202ea050c37103d23d14102401183d20d740d8801101fe144c0f4835d036203fc18585930af6118c08591db0142079a085c5a905f2042c0bf430b86e20cec99287ef0279011ea5083a104ee011a140c205087206d41d6415182a214aa139c1f702560872129d36d06e1094617a815d1ff5023604683e4848b174c14b83f484770e6c16541938712061c0db87590712061c0c9828320324c4a0e3c6490c96118c099419386620ebc1f24189871239d40c381b707ca0a0c3ac83af133d058e12a84d30485057e0879480829f178c12d819308c618fc89b864925da09520a4d337000904360f08791043d03968118a1281c703940718d2c81d7081409581f0816f0dc401982be816330dc2238bb880f701ec7418e9908562f1203dc07b086610c45e4407b978210d474440378a7617642e9902b2906) (ReplayFast.packedGroup 6 0x4c001803d008600ec00d81b7013a4db412f409d8006010c01d801b036e0084017804d013a02a60459264813b000c0088021036e010c01d801b009a4db4096404d80064db413540438022000c0db83e301fe47541f24021808601340104043813a010a026c03d009a0044021803b000600bc0bb8195006d021e155810c806f00f401d8299006e01440728513015215ec8ed84630496021c97540a983ba00f47ba82330b3e168416c824b2a660e5c6304037807a00ec028806524b6092a010c00301fe0044021803b0006475401081b707c60f92010c03d004209140f780030042176427a8043007a0134008803b005e05dc01b81952846046a010c04300060e8c0178020809b19bc021c0130086006c008828b204e0b2a021c01b0022000c017823500860134506832f032a0c12021c235000600bc22d8f7480370094008c03d00e6006c08e80430152004c10282890d8e0044042817b26a24a6a054c01b013b00f41284043807a006c04e80730006010c084409d800602a40e44043807a006c0398013040a0a240e282a8803701cc001802f007a027402194cf020e0424076841f00360d947f6410981fe045c2628378820f010c04e8073007a000c08381170cb60de2083c003005e01cc02194cf03060274076c017007a283c22294151fbd027602f809d01da03f604790d081db027487a82ef0d8e0e64076905d21c103b604e805f21021b1c1cc819721a21bdc04383e31f56092204ec07300be0c9c04e8224808752f40014017802e01cc076838f007a010c078c2ab0756088c4d1817c8087010c00b8073007a488415586f88087000c02185a1036d010e00180f1008651d429b40f1807a005c03980ed071e0aac1d589a3050e05f2076c04301da0d5c00140ef8d8e1be42c985a102b503b600b8073008600f4001809f044a097c052d25b0149010e01e8043002607240f440438026005c039803d0006081417c82890732496c0db80430082033e10282890732521c1d5810704fd010e02182bf013200f4102801700e60a241cc83ab04fe268c7b2814b28de102c6d540438532005c021803d040a1b1c0398289002213cc0764043807a081400b807305120e64021800280db07dc10982e0802f00f400b803b0026072402886db04960b5c10f406583360eda028c03b03e204440a981f6802f005c0288059802600f402c828d0362079a02cc1f9233a050c1b84051807a04dc036401780da014407e8017073a0e7c009828b058619d403281e9024603bc11980590f620b0c03280cf09160ba4254822e819f0194251823c80b3000c02c80b904d604b406785c881df000c1f6811900b248d4135847b025a091a00bc0fd00da01440018017055e004c0f3823502320ca402d92350b420c4c188847f268a1cdc202401780a2005c0778013026503be02880fd00da0e7c1ce80ef03ea0b043fc8013084a110a077c00307760bcc0098443057e0ef417d92eb0231005e07e8003012203bc1ec8059002e0ad40d58121246a06ba00bc0fd000603bc02c83d9012201b401e847b056a069c0d581d5024206bc507903502e20b841ce83bb05e64bac1a882fb141a005a077c0fd0cea01b403280f1039e448c25180ef0766051413b82d505920a8c3c4877d021246d41e94109894610c40c791390bfa4bb2078c06d01220194891927f09460f0c0d381ab03aa04240ae8237046209341dd82cf01e21cca0aed123054e456c2fa80f10bc23e1a07ec06d00a200f412781f104be023c07e810b807a07c412f824f0122023c1c9800300b2090c1538277161e05bc1b08013049607441c6406d80a200f4001806d016a093c0f8825f011e03f402c90750485023e01e808f04bd03f60608f4d01750306a4c846324fd02d606080031b8a496c00981b726da079a036c0b500da03066e2828a80db000c73d925b00d902d601e82551cf6097a047c23502a901b60db810a80a3014405a80c102c600f4001802f02ba01b412a819501fa004c047415d82ba000a0b1c03d0006097c0aec6c724b606cc37c4043a4b6437c0db80428183000c0178459007a5264026846302ba0f8a05ac0c100a200f405a8a0d026f08ec12f411d802608141cc828881830144001802f080e065421584250182004c233833907d90306001802f08b6013401e8003005e116c06080030cae31fc0b192d504ba283c2228bfc8183000c017845b007a195c0b18c7f0d1a283c222800d182609847b94051800600bc01e803b00a210a421882ab000600bc0ca803d01820954181921703f6173412140c18076000c01781950182437c08e866f08ce4edc146411d807a0ab400993b703910306001802f0612437c181921705c1014601e803b00a20aac01e803b0496496c00180ff007a2fb41254051807a00ec15580c10222000c01780510042219a060c03d00260efc0e44051807a00ec1d5403d808a000c01e802f00a20474409813701750146028805f03020302028c013030200f40c3843b010a044409290e500a1061e009839101090606001803d005e2094009803d00e6000c0178045017604744158003007a00bc09bc3f7026d05d60db83eb294e02520b1c365022d0576222900a82670afc1de83ec8257093c1c582b6823306dc9a34117836e0f8c04a80ff87c60faa07ac45b236903ae12781fb0486058c2ad85cc8173)))) (q (q (ReplayFast.packedGroup 6 0x3c3418d4033800645fc01980639382004c4b7830d118a0caa019c003002600cc398841700c601b449a938112d101b60098033082e018c0fc902727a626440d0803b11e501a60018731018e13ec90a4033802604fc034806d204e0494019807d1e0226ec1fb81c11a8d01f610a8002806715e492188f3006626b2036c01300d901a6009806900db405449a40698026018c8138125002604fc03289bb07ee192c051819c80cb1cc4001406392d6409c4de405b81f21a2202cc30f061a2672029c2d3031d014651283ea809f0e1c1c48070809b04a40b640479316437449e4043835a083201ec55b0aaa03ca01bc0351cc219e46bc8ea10a823a2a012c02514f100d67448ea30a7a3a7a012c55b0b2a3a72010c6eb0005006e00186e30da6017200bc1b707ca1dbc29a4011a3be0f2a004c0890119000e01080030b42144c3638013001200440398017007a496c8e2809f0512151c00d854c8023004c010800900220e6c16580030042168428986c7002e15342a380250037056494440118006496c0104009807a094402f802105ae00f401d80870007006c004800320de0084001803b002201b415a93d28023017c001c0090006008400d8011006a055c01b819104d602e49954037800606dc00d803500e600249b6803703ea08043fc8013009900de01093d301bd00d6004801b006a1fe40fa83bb05de006c945859300421b1c37a86492a9100d601080b5073e00d413582df017204b497685c905b60eea01ac003036e4db40098003036e00840f38213009900260108035006e01640cb801303d200241654037806a000c0db801b006e01cc3a3853500260fc409e8959000606dc29b8121007a4394067403780e6029a01ac037006a00f4021804704b5010e010803d00860e3c00980c30391010e00181b70a6a0f6429b8021073200ec021800d066603ba01bc021007a00ec10f801305ae072201ac03b004200442dd803504420cfc03e85c900be01a201acf1f0043004401e8021006a03ac01e8035048600840f88003006e097c01d824b20e606dc29a8003007a00dc12f803b049600840f88035048641cc0fd804f07020692027c011007a093c01081f1006a090c01b825f0076092c0019073036e0f6402781fb076e067c1af832b02a9013e58780ab091100de14c808f007a008401a81fb048607c4008824f05b20edc08592c1224613240ae4035807a00840f88011049e006c00180370ff20a740fa803504960edc027825f011e02441538361034d013e00d906f006f00f401081f1006e097c01d801304961b6c10240378042016201ac03d0076023c1ec8085070a0fb4102402180e600f400180110026013c102824b0656434409080a1011d006e008803d0036008401a824f0486022c04c83a5002608142e681fb00e6019412540358042437c01a8037003601cc02882e1002643441544051826a006c008803d06b100de00d8011000600dc15b808b0b32004c8438062806f006c01b81350026017c0f082a8806f04d401ac0210036000c15686c724b6004c37c81b705524edc19f803b0099008601b8021006a01cc00d8011056e0b04054403780420e6c00d813504b1008601b803500e6008422d8195002200f4127825f04aa07c404c80c0806b00dc01e809f023a00d40098235009e0e3201bc03d00760aaa01ac03500360e6409a82e0806b004401e824f0732089a010c03d00a200ec00d80130042014c0e48003236a352405d8121006a053c1a0803680a7014401e803b0042004404c824f238a089a028c0130022006c01e8021088a110c04c85f7011e469c12440218036004400181b7004200ec0098443013217dc0478135009b013415440218026008400181b700a20a249b6822480a3008400181b70a6a0f64008801b236a17c42fb80bb0d22023c01a83990df20c5c02990130171010e17885f08043017c01e8013039200440108035017605fc12782af276e089a01ac017007a526415583ab07b63e9a010c01b002200f40018317025602640bf84830176118c0ba401b804200f41558013008600f400d8021039244cc00d80130086004401a80f50175010e0288043007a004402d824f013201961f68a39011d018e1ef83bc80b7000c05280518006010c0108013007a092c144805f24b608940db936c80870084009801b00a2010c6e281f680a300f40f381c903d210f407b4043807a010c03281f080874edc07080b48043004c0398025004200ec008821b0067026402d4021807a00ec12f82d70595006e00d803b00e6004c02c81e9066a00440cb82c3032a02646a4401b8026006c0218021006603f2021c01103d202dc1b88195202500ce00d8011004200cc1618f45057100ce0568099002e0654019840100c500860088225044e0c2404c87988037004400b803d0392006c0108043044e0c241108401013200cc0314043807a020c0e44021871e00f4078401b807a01440978011276e089c1848221013200cc33f81c70905004604e80110042006c1454021813a000c010803d005e006c12f843f04d5006e009801b0006008401e8043088a00bc00b8235141a0fb4194840f0d290276008803d0076027407281f1073207da072c03d007602740018021008600bc072824320e6092a072c399087e0b8204ec03d007600440218021076e07ec8e280688087) (ReplayFast.packedGroup 6 0x29c35480a50a6a14dc00b800d1f4e1c7c082402b806600ac03285d1017201ac05f8057003500ae01983ab00ca044c0298057002e21d4015912b10e1014e0328535036e38fc50780b710e900ce2ec84650bb20eac19393b300a6020c289803301de274c03286cf1ade29d2019c5d90065020e2ec815b006705bc019405385c2164ca5292bb13a50136069855b012e038c072845300a501260879260806739c4024401f8402013200ec2010ace171a002c0050c961b142fc86f10c92007400f81d7006626f42ee83ef11f602442f983d9045a021c97284ff0d3900ce002864b003e037c019401f803a007c00980050bf219242bc85dd010617cc4488649040210b2049d39d014d020e27c928b01d601d200ec01f0026192400e80830d0e4a142638a190551020e0028649003e00742bc85f9057a1a1c344928505de038c02083bb0026080444882b2808302dc06e401d800a192c0eb801d23ca26f200ec649000a192c04181d903ae007400f85f90de20d54116808713320e6436d925b022a06dc0204083800a192c0eb88fb046a00cc1aa89bc8067001432581d70ac623ea00fc0050c96007c324803311f6017c44d81f927e626648b0809280670014325801f03ae4a24090812900d626f200fc6490bf2007c343868901560bbc06c92ab1e110016002839b029610041fb8352800b0b5c00980330532192c3248005250a4374154400587361f8c05386a9000a25ac008802f05ca0c5492d81931291001637880470552052c1cd90c10aaa22248d385930b4204e400283ab1b7900ce1cd82d70c961924009827911d2017c04180110065020e02f90c11111003e0078082815712d42c1841d07a218fa043d1c3012615fc147938b0d5e2daa029cefb1f663eec7648f491f461804a7a867d00a5015e03583f100ca015c21185b30e56174471f40578a660fe402b8457012e039403680fb0fb602ac04381b9010902ae0ad83e503ca2e5410480ab014e243435583d48043411c01040eba3ee0082072c2610041038e134802081b30974010409784ce008202bc01b005e0fc402b91630206414c235405780360fc401780570892117a02bc01b005e0fc402b83d922c6040c0069053014e1f6c35390c5002603646d0809681b301b403281b900be256414183ab0376241405d929511dd025e0368065041a105c87d401b80ca414400d805c810f083404385d08037006c82885330206123400690530fb602c41f2401ba0a2004c29992c5079606b41f2801b012e0034058c3cd016210dc06c401ba0a2006a005c00b01c610c421a8b8681c72e3c2198d46805300a465040e1a3ca0aa2021c2710086056a06fc03b00be26649f9889a81bb003422e40d99fae3f942bb8e28819f0e1c42d40c3937604a449d40c193b24c844c340a18142231205ecf99084100460088888804f0eac013402b817a00ac206842f180502f66038fa1086e3eca05dc92f27d500ae60484331f45009e43a890501d23c2200cc019004e00ac3a58295216d02362ca85a1011902e626080b78846462428d853480070f04001401f803e000a05ad1df000502ae8338002814f1b8c00140a58da6000a005cd570006029c05a8d43014a002c229885f007a354a052c0b51a86029c5c580a5083202aa052c003014e0294696806522fe4a0471f8f991a260ecc69c40b5816a354a053cd53014e350c05ac5410a7a33ac6728d54814f000c05387310042099c68e8d572a5a17bc69f400b8042098469282671a3a085c0528d2d059a355c8ba800b01c60a8479a8d59015a53d460c85f91e02350a056d0c90ebe06543b940a7814e000a052c003004209a405280a782e61cc409840a5804209a45c580a50042097469282631a3a029c38d90a3042e09a46758c4f1a720aec0808762814f029c01082691716098c68e80391aae51440de8141015734fc7f680d71c7e42d415d40a7800600846ab801d04ba34941318d1d04d22e2c06e80e71a26029c108820d1c7e487c3b18cc522fe33ac0f281991a7233f46aa834d18861d2439d840903a502966a9873d014900ce01988c0815300cc44940a782020b72052c16702ca344a050c39b01a9027e6e18ce5029102761d58f990712223a04cc033110102468da89d4805b00b40c682fd129e27d41f0844080a3035c06380d9096e0142047c00d003502360468013055210044e9928d0296248c34d94bd11a50236079800f01e6020e0a3906080fb003c1e24017a7260f3a008c01700da01944c38011131618842ee80030be21b8c1ec939c80db45fc0014011802e004415481ff00ca01144c38011041a250495d894d007601b401783f7038220ac744406d808a0044154855b041a0c1c1528c96802342ac20b8010802f020c04690ab002e075c0479246802f023c046807d25d606dc138806d029a07e400b83e5233a491c2ec8085017a2372047c083011e164c2d080fe811f000c8d3893d0c961cc449d408d80fa10fc15440879b4207941fa408380fa0046008800280fb01f4009802f1266020c15481ff0b324bb4a1d8649085a24f2041c0030d8e1cc449d80830ba2164c37a922f0c921a1c49e408380061cc449d84c709f224f450d928280fb4af400982a9234e164c03585a100d901ae035800280db174423885d2806700cc03680f30b3200f4843406d800645fc4e0803301e6)) (q (ReplayFast.packedGroup 6 0x4094806d0022270446292bb00e627e2008c007000200240948011137a001c00480010252491c002806514bd004600880010012019416b80072416030a008c00700020024094806d014200360398bd88003001c000806d0012028403980ba800341a40038015001201b400082a90022003486e88c48023001c01e400d8242080486e92bb247603444a64001801204840368065001a000409c88aa801b001c46288272616478a000c00100ee039404b80a70d4e1aac856806900ca01b400481210ba61764234829728d642840f5808108aa02241fa83d7013a0614018822b050a0b9c1b7801113050006003801500da00240908019001a052c0108d351316006c83d80a50b2616842ea809f01a20002010c00700da002401088c51cf6017c4764021802a0064006930b20f500061d580011ada37046dc8161084a2e6c8158db6801b005439e806500da006c00689870146052c1fb8dc1017a373a006c00700da0054032801b0012491c413805f0019006e4c58983000a3c8200cc2a90402001c6bd82a900da011c15484150b99005600a88dd1cf624f200ac0070012017c06a4009802a004c004805f000e400c04c4017800e081a00ac007002a0024009896b002e252486080731111005e00480152576075a00ac013001201b4801800712de238418c801180ca261c49d800da56e0bd49c088e68013400c8118007015201cc00390e51321001e032801b000e01ac38f85d9016a14d4006902b0235001e0038009002a038c0084015816a0d22008c009000e025c8ba801108420054011801723ce07041fb8ed119a63d541508071009e0b1a00bc009000e025c8ba80110842006c00c80211c8239747418c9501ca005a010c009000e025c8ba80110842006c011835d0862324471e8e591f4a0a8433e80e51c961e4c16682170432372479a8e551d0218ec74540198012001c04b91750022108400d8e891cc6391c64c80e51ca60fdc9ed40179c9e0b3410b80ad0ecd00460038009016a031c438811e800f0054004801b016a008c029806d0a6a433c29b952d01c61c7c04b80170032033400980e524ae04ec0e6802d141e00448f38007116e00d47228e971d0e01fc7284011801202d429b80e300a614d486780170046005400992570d1e029c355917d07b248c40084019802601b401180a7002a002400c8055218a02d429b8097002e008438f80e30a6a0f6435590cf00a6006c92b807907060a4c06d81f30b260094008881d245e3c52008c011252a21dc47d8f0d123d009600a80b50012025c00b80190042038c029801b23ce2074492936d0021008605a853507e214dc867806d004619cc86c80cb05d60f244fa87530091006607180530d1d005e00480e300a61a3c05a853500da3e641058537219e0054004801324ae056c07283930e3e038ca96801b1ff2005c78491e7006e496c012401780da3e647fc8015041602d429b90cf001214d4009925702b6039438f952d01d2001a00accd9004500260098009016a008c03690cf0a6e283c00a8cd924ad005600a8017002a002405a853500ba023c02080b0802b002405a802300da14d4867853707e20054940845f019a035c7cc878d06d2057c3438018802b02d429a83f10a6e433c03680090046005406680d709d63e641b4815f003301b40538f9901ae1aac05a85350046033c1c1943513d23a4200ac01b016a14dc053871f0a6a0024025806d141e1a9c01180190042336400a81f30c8a0db404240158046029c355806d10b60e14011803b014e02d429b8a170a4600545ee805b04dd008605a85350096029c353806d005e141c953863e803302d4867853507e214dc08780890062029c004804b0d4e008c14a8644801302d401180090056056c1f5818d0316518c010802f08ba0fe4036894308be1d2c4f891fb0031008601583eb28c6008c0ad818d004e00cc02e806b00420f8c0358013008205e400d80c90046019c404808500e20dcc0144041891a4b12019c02b07c20faa015c027003600ac2608051074e131403a807b1e2a479c1fb80051fd23f7421a8c208057006c036912b0b6e07bc08b802b00ea010408d402b8a060172013c189004701b40138033004e008c2dd8e3f22ba1cf401580650756108443a402b8126008c2ad802700ca16ec71f918922ba015c021823f011a3f7a013c0230b76009c017802b16ee283c0db82710a6a0fc402680af011640f2026c023005616ec507804d00ca2414041827102420162041c00525d9013601380230b7600ac50782710e3e0eac04181b7009a14d2015c023075600ac0438027005e008c2dd8595107616640db827102b60fac0908943011602bc02cc0bb00b20caa045c0b304e1021e011855b04023a72015ce71014e00ac354800d0a69014e22b80928003004c0004027804616ec05386a9014a14dc00b871f00a6017407180e528460314063912b0d1e19cc0134053814e029400b86a90a6a008c2dd83ab00a60034015823f01163f82015c3451f75008e015837b00361764043806b00461c7c05386a90a6a003408d408780560dec00d85d9014e01ac354871f0a6a003422b811a803700cc0328017014e01ac354801b0a6900ce02b809280570eac015803323d6020e05386a90a6a1144006820e806700ac1d58032800312d40004053896e327c61d80948067) (q (ReplayFast.packedGroup 4 0x32003c0150026002400c806d0016006c003926c80370024036805f125208d48688073140d00660368001002e0194005854f14e9005e008806509f204c200ac013000900460098065002201b4002800b00120b5c006401180fa0022003c00700c1003e00380f2801b001c4dd400b800e298a002c009000a0034007800700020114005928d0022017c48c400d802a15540064015800a002400a800d80020024002830d008a002c008900f000e0114006401582521b34186850f029605ac0b4900f007e15242a580e708260ac4863945100720cb2002c001002a001c02289c1000a1b1405486f700e6290a00ad1e50011002e00292468013002c0398001008a00240d489408013002400a400b800e00241548201003215ac04c820d027e002c68b8531084e1732005c00700120aa41008001008a02841db4009800e006420080210132002c00b801b0012049a00dc0070a620262005c007004204fc00d8001008a006492184f3242e52c432480e307b6002c462924701a9008600090ab00e6001c0008019002e0ff4200804501760eac7cd401b80be001c000866f0132006400b809a8033001c0008045000600544b7894121824aec44680731299005600382a9040200f4932400380060002008c00700c50026287814702a1000600980070012) (ReplayFast.packedGroup 2 0x19400a80130022000c000806d0032002c00980c08003004c00380090002159c00f40018002004c00440018b760c9c0028001008a0194006800a800f01bc0328007002e0002003c015000e0034007801300330384006400f8b320072006c00f21ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32343 : (runProg 6 (evenMask 217) (s32343,get4 s32343 0) p32343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h32 h43 h46 h50 h54 h61 h64 h76 h84 h91 h96 h107 h108 h110 h116 h117 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u114 := (R u50 Z2560 50)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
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
  have u140 := (R Z3433 u208 208)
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
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32343 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4362 u91 91),(R (R Z7849 u108 108) u116 116),(R u1 Z5 1)⟩,⟨(R u32 (R u12 Z777 12) 32),Z5571,(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,⟨(R Z1762 u114 114),Z6848,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2623,Z7332,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4942,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1047 u53 53),Z5868,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1937,Z6929,Z1937,Z1937⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7468,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z368 71),Z5228,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),Z6378,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2077,Z7067,Z2077,Z2077⟩,⟨Z3256,Z7606,Z3256,Z3256⟩⟩,⟨⟨Z629,Z5402,Z629,Z629⟩,⟨(R Z1498 u125 125),Z6737,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7208,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3691,(R (R Z7755 u28 28) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4482,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z5670,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),Z6868,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u50 Z2667 50),Z7371,(R u50 Z2667 50),(R u50 Z2667 50)⟩⟩,⟨⟨Z288,Z4967,Z288,Z288⟩,⟨Z1088,(R Z6022 u116 116),Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R Z6957 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),(R Z7485 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,Z5296,Z440,Z440⟩,⟨(R u121 Z1279 121),Z6514,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z7097 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,(R Z7646 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z663,(R Z5444 u91 91),Z663,Z663⟩,⟨Z1566,Z6759,Z1566,Z1566⟩,⟨(R u43 Z2413 43),Z7242,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z4055,Z7777,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),Z5715,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1832,Z6888,Z1832,Z1832⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7406,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z5018,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),(R Z6154 u108 108),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),(R Z6990 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7522 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z5326 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1331,(R Z6586 u108 108),Z1331,Z1331⟩,⟨(R u43 Z2198 43),Z7152,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3449,(R (R Z7693 u28 28) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R Z701 u110 110),(R Z5472 u91 91),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1666 1),Z6786,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z7263 u116 116),Z2463,Z2463⟩,⟨Z4234,(R Z7796 u116 116),Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4707,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),Z5781,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6905,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2859,Z7441,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z336 7),Z5198,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z6286 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,Z7038,Z2055,Z2055⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7578 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z557 12),Z5371,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1461,(R Z6690 u108 108),Z1461,Z1461⟩,⟨(R u43 (R u12 Z2252 12) 43),Z7173,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3550,(R Z7727 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z736 71),Z5521,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,Z6818,Z1723,Z1723⟩,⟨(R u57 (R u50 Z2516 50) 57),(R Z7287 u108 108),(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,⟨Z4303,(R (R Z7828 u108 108) u116 116),Z4303,Z4303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4368 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z805 u76 76) u96 96),Z5584,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1766,(R Z6852 u108 108),Z1766,Z1766⟩,⟨Z2652,Z7338,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4949,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1053 117),Z5962,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6933,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7472 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z5250,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u96 96),Z6414,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2081,(R Z7072 u28 28),Z2081,Z2081⟩,⟨(R (R Z3260 u125 125) u128 128),Z7615,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z637,Z5415,Z637,Z637⟩,⟨(R u126 Z1536 126),Z6742,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2336,Z7218,Z2336,Z2336⟩,⟨Z3795,(R (R Z7761 u28 28) u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z5684,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R Z6872 u116 116),Z1820,Z1820⟩,⟨Z2672,(R Z7381 u116 116),Z2672,Z2672⟩⟩,⟨⟨Z293,Z4978,Z293,Z293⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6062 u28 28),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),Z6964,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7492,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z456 12),Z5306,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6530,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2151,Z7112,Z2151,Z2151⟩,⟨Z3376,Z7661,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5452 u91 91),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6764,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2437,(R Z7246 u116 116),Z2437,Z2437⟩,⟨Z4067,Z7781,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4663,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u114 114),Z5744,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1836,Z6892,Z1836,Z1836⟩,⟨Z2825,(R Z7413 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),Z5031,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,Z6178,Z1129,Z1129⟩,⟨Z2032,Z7003,Z2032,Z2032⟩,⟨(R u57 Z3031 57),(R Z7535 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z496 12),Z5337,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1339,Z6610,Z1339,Z1339⟩,⟨(R (R u43 Z2212 43) u171 171),Z7158,(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,⟨Z3500,(R Z7701 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z705,(R Z5486 u91 91),Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z6791 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7272,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z4247,(R Z7806 u116 116),Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4726,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1013 84),Z5820,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1899,(R Z6913 u108 108),Z1899,Z1899⟩,⟨(R u117 Z2864 117),(R Z7447 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z340 7),Z5205,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z6310 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2061,Z7047,Z2061,Z2061⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7590 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z5377,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6713,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2256,Z7191,Z2256,Z2256⟩,⟨Z3635,(R Z7735 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z745 71),Z5527,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u50 Z1731 50),(R Z6825 u108 108),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7293,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z4308,(R Z7832 u116 116),Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4403,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z809 u76 76) u96 96),Z5656,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u43 Z1776 43),(R Z6859 u108 108),(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨Z2658,Z7344,Z2658,Z2658⟩⟩,⟨⟨Z267,(R Z4954 u91 91),Z267,Z267⟩,⟨(R u117 Z1062 117),Z5986,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,Z6939,Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z7476,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),Z5257,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),(R Z6434 u108 108),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),Z7076,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R Z7621 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z647,(R Z5421 u91 91),Z647,Z647⟩,⟨(R Z1547 u96 96),Z6749,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7225 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3821,(R (R Z7766 u28 28) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4571,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u50 Z871 50),Z5691,(R u50 Z871 50),(R u50 Z871 50)⟩,⟨Z1824,(R Z6878 u108 108),Z1824,Z1824⟩,⟨(R u50 Z2680 50),Z7389,(R u50 Z2680 50),(R u50 Z2680 50)⟩⟩,⟨⟨Z297,Z4995,Z297,Z297⟩,⟨Z1107,Z6102,Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z6973,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z7505,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,(R Z5315 u91 91),Z476,Z476⟩,⟨Z1315,(R Z6546 u28 28),Z1315,Z1315⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7128 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3384,Z7673,Z3384,Z3384⟩⟩,⟨⟨Z683,(R Z5459 u91 91),Z683,Z683⟩,⟨(R (R Z1604 u91 91) u96 96),Z6770,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2449 u107 107),(R (R Z7253 u28 28) u108 108),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z4114,(R Z7785 u116 116),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z947 84),Z5752,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1845,Z6896,Z1845,Z1845⟩,⟨Z2834,Z7420,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z328 71),Z5040,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z6202,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2042,(R Z7018 u108 108),Z2042,Z2042⟩,⟨(R u121 Z3045 121),(R Z7550 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5353,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6638 u108 108),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u43 Z2244 43),Z7162,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3517,(R Z7714 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),(R Z5492 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z6800,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7277,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z4259,(R Z7815 u116 116),Z4259,Z4259⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4732,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5837,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u117 Z1905 117),Z6920,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2869,Z7456,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z344 7),(R Z5210 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1191 32),(R Z6334 u108 108),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2069,Z7055,Z2069,Z2069⟩,⟨Z3211,(R Z7594 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z609,Z5390,Z609,Z609⟩,⟨Z1478,Z6719,Z1478,Z1478⟩,⟨(R u12 Z2260 12),Z7197,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3649,(R Z7742 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z751 71),Z5532,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,(R Z6837 u116 116),Z1740,Z1740⟩,⟨(R (R (R (R u50 Z2581 50) u54 54) u58 58) u178 178),Z7299,(R (R (R (R u50 Z2581 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2581 50) u54 54) u58 58) u178 178)⟩,⟨(R Z4328 u91 91),Z7836,(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4416,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z5664,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,Z6864,Z1797,Z1797⟩,⟨(R Z2662 u116 116),(R Z7356 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z271,(R Z4961 u91 91),Z271,Z271⟩,⟨Z1076,Z6002,Z1076,Z1076⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6944 u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2946 57),(R Z7481 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),Z5276,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1251 57),Z6462,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2115 121),Z7081,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,Z7634,Z3328,Z3328⟩⟩,⟨⟨Z652,(R Z5428 u91 91),Z652,Z652⟩,⟨(R u32 Z1557 32),(R Z6754 u28 28),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u43 Z2407 43),(R Z7234 u108 108),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3854,Z7771,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4587,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z5705,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1828,Z6884,Z1828,Z1828⟩,⟨(R u117 Z2758 117),Z7396,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z309 7),Z5001,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,Z6126,Z1114,Z1114⟩,⟨(R u71 Z2013 71),(R Z6980 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7513,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z486,(R Z5320 u91 91),Z486,Z486⟩,⟨Z1322,(R (R Z6562 u28 28) u116 116),Z1322,Z1322⟩,⟨(R Z2187 u110 110),Z7140,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3390,Z7677,Z3390,Z3390⟩⟩,⟨⟨Z690,(R Z5466 u91 91),Z690,Z690⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R Z6777 u116 116),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,⟨(R Z2453 u107 107),Z7258,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨(R Z4196 u91 91),(R Z7791 u108 108),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4702,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z998 84),Z5771,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6900,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u117 Z2853 117),Z7437,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z332 71),Z5054,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z6254 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2047,(R Z7025 u116 116),Z2047,Z2047⟩,⟨Z3071,(R (R Z7562 u108 108) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z550 12),Z5360,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u84 Z1435 84),(R Z6666 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u43 Z2248 43),Z7166,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3524,(R Z7719 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),(R Z5502 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z6809,Z1712,Z1712⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7281 u116 116),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z4276,(R Z7823 u108 108),Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4935,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1025,Z5851,Z1025,Z1025⟩,⟨Z1924,Z6925,Z1924,Z1924⟩,⟨Z2885,Z7461,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z364 71),(R Z5217 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),Z6358,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2073,Z7061,Z2073,Z2073⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7599,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z621,Z5396,Z621,Z621⟩,⟨Z1487,Z6725,Z1487,Z1487⟩,⟨Z2313,Z7201,Z2313,Z2313⟩,⟨Z3665,(R (R Z7750 u28 28) u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u32 (R u12 Z770 12) 32),Z5550,(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨Z1753,(R Z6843 u28 28),Z1753,Z1753⟩,⟨Z2613,Z7314,Z2613,Z2613⟩,⟨(R Z4351 u91 91),(R Z7840 u116 116),(R Z4351 u91 91),(R Z4351 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4364 u91 91),(R (R Z7851 u108 108) u116 116),(R u1 Z6 1)⟩,⟨(R u32 Z778 32),Z5578,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1763 u114 114),Z6849,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2632,Z7334,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4944,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),Z5872,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6930 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7469,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z369 71),Z5233,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1221 84),Z6382,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2078,Z7068,Z2078,Z2078⟩,⟨Z3257,(R Z7608 u108 108),Z3257,Z3257⟩⟩,⟨⟨Z631,Z5409,Z631,Z631⟩,⟨(R Z1499 u125 125),(R Z6738 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2321 u61 61) u173 173),Z7209,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3696,(R Z7756 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4486,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z5671,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),Z6869,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u50 Z2668 50),(R Z7375 u116 116),(R u50 Z2668 50),(R u50 Z2668 50)⟩⟩,⟨⟨Z289,Z4971,Z289,Z289⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6046,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1984 7),Z6959,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),(R Z7486 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z446,Z5297,Z446,Z446⟩,⟨(R u121 Z1280 121),(R Z6518 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u107 107),Z7101,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3359,(R (R Z7648 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5447 u91 91),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1579,(R Z6760 u108 108),Z1579,Z1579⟩,⟨Z2430,Z7243,Z2430,Z2430⟩,⟨Z4059,(R Z7778 u108 108),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4648,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z5716,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,Z6889,Z1833,Z1833⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7407 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z5019,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u118 118),(R Z6162 u116 116),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2022 71),(R Z6992 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R Z7524 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z491,Z5328,Z491,Z491⟩,⟨Z1336,Z6590,Z1336,Z1336⟩,⟨(R u43 Z2202 43),Z7153,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3489,(R Z7696 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z702 u110 110),(R Z5481 u91 91),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1672 1),Z6787,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z7266,Z2472,Z2472⟩,⟨Z4235,Z7798,Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4708,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1007 84),Z5782,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,Z6906,Z1871,Z1871⟩,⟨Z2860,(R Z7442 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z337 7),Z5200,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z6294,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2056,Z7039,Z2056,Z2056⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z7582,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z559 12),Z5372,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1464,(R (R Z6694 u108 108) u116 116),Z1464,Z1464⟩,⟨Z2253,(R Z7178 u28 28),Z2253,Z2253⟩,⟨Z3608,(R (R Z7728 u108 108) u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z739 71),Z5522,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u50 Z1724 50),Z6820,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7288 u108 108) u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z4304,(R Z7829 u108 108),Z4304,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4375,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z806 u76 76),Z5586,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1768,(R Z6854 u116 116),Z1768,Z1768⟩,⟨Z2655,Z7340,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4950,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,Z5970,Z1054,Z1054⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6934,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7473,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z5251,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z6418,Z1235,Z1235⟩,⟨Z2082,Z7073,Z2082,Z2082⟩,⟨(R (R Z3261 u125 125) u128 128),Z7618,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z641,Z5416,Z641,Z641⟩,⟨(R u126 Z1544 126),Z6743,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7220,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3799,(R Z7762 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,Z5685,Z859,Z859⟩,⟨Z1821,Z6873,Z1821,Z1821⟩,⟨Z2674,Z7383,Z2674,Z2674⟩⟩,⟨⟨Z294,Z4991,Z294,Z294⟩,⟨Z1103,Z6074,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z6965,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7494,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,Z5310,Z459,Z459⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6534 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7122,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3378,(R Z7665 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5453 u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6766,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2441,(R Z7248 u28 28),Z2441,Z2441⟩,⟨Z4084,Z7782,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),Z5745,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1837,Z6893,Z1837,Z1837⟩,⟨Z2830,Z7416,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z325 71),Z5033,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z6190,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2033,(R Z7005 u108 108),Z2033,Z2033⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7537 u116 116),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5338,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1340,(R Z6614 u108 108),Z1340,Z1340⟩,⟨(R (R u43 Z2213 43) u171 171),(R Z7159 u108 108),(R (R u43 Z2213 43) u171 171),(R (R u43 Z2213 43) u171 171)⟩,⟨Z3501,(R Z7703 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),(R Z5487 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z6794,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2479 u64 64) u176 176),(R Z7274 u108 108),(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩,⟨Z4248,(R Z7808 u108 108),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4727,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),Z5821,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u117 Z1900 117),Z6914,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2865 117),(R (R Z7449 u28 28) u108 108),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z341 7),Z5206,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z6314,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2062,Z7048,Z2062,Z2062⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7591 u28 28),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u140 140),Z5379,(R (R (R u12 Z570 12) u28 28) u140 140),(R (R (R u12 Z570 12) u28 28) u140 140)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6715,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2257 12),(R Z7192 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3641,(R (R Z7737 u28 28) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z746 71),Z5529,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u50 Z1732 50),Z6832,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7294,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z4315 u91 91),(R Z7833 u108 108),(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4404,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z5658,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u43 Z1782 43),Z6860,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2659,Z7347,Z2659,Z2659⟩⟩,⟨⟨Z268,(R Z4956 u91 91),Z268,Z268⟩,⟨(R u117 Z1064 117),(R Z5990 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,Z6940,Z1963,Z1963⟩,⟨(R u57 Z2940 57),(R Z7477 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),Z5266,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),(R Z6442 u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7077,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3321,(R (R Z7628 u108 108) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z649,(R Z5423 u91 91),Z649,Z649⟩,⟨Z1553,Z6751,Z1553,Z1553⟩,⟨Z2401,Z7227,Z2401,Z2401⟩,⟨Z3823,(R (R Z7768 u28 28) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,Z4579,Z35,Z35⟩,⟨(R u50 Z873 50),Z5699,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨Z1825,(R (R Z6879 u108 108) u116 116),Z1825,Z1825⟩,⟨Z2683,(R Z7390 u116 116),Z2683,Z2683⟩⟩,⟨⟨Z298,Z4997,Z298,Z298⟩,⟨Z1108,Z6110,Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6975,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7506,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z483,(R Z5316 u91 91),Z483,Z483⟩,⟨Z1317,(R Z6550 u28 28),Z1317,Z1317⟩,⟨Z2171,(R Z7131 u28 28),Z2171,Z2171⟩,⟨Z3385,(R Z7674 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z684,(R Z5461 u91 91),Z684,Z684⟩,⟨(R u32 Z1614 32),Z6772,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2450 u107 107),(R Z7254 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z4115,(R Z7787 u108 108),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4698,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),Z5766,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1848,(R Z6897 u108 108),Z1848,Z1848⟩,⟨(R Z2848 u53 53),(R Z7421 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z329 71),Z5041,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z6210,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,(R Z7020 u116 116),Z2044,Z2044⟩,⟨(R u121 Z3046 121),Z7552,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5355,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6646 u116 116),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u43 Z2245 43),(R Z7163 u108 108),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3519,Z7715,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R Z5493 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z6802 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7278,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z4267,Z7818,Z4267,Z4267⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4929,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5845,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u117 Z1911 117),Z6921,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2876,(R Z7457 u108 108),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z361 71),(R Z5212 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1196 32),Z6338,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2070,Z7056,Z2070,Z2070⟩,⟨Z3231,(R (R Z7595 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z615,Z5392,Z615,Z615⟩,⟨Z1481,Z6720,Z1481,Z1481⟩,⟨(R u12 Z2261 12),(R Z7198 u108 108),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3651,(R Z7745 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z754,Z5540,Z754,Z754⟩,⟨Z1743,(R Z6839 u28 28),Z1743,Z1743⟩,⟨(R (R (R (R u50 Z2582 50) u54 54) u58 58) u178 178),Z7300,(R (R (R (R u50 Z2582 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2582 50) u54 54) u58 58) u178 178)⟩,⟨(R Z4340 u91 91),(R Z7837 u108 108),(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4419,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z5665,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),(R Z6865 u108 108),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2663 u116 116),Z7363,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z272,(R Z4963 u91 91),Z272,Z272⟩,⟨Z1077,Z6006,Z1077,Z1077⟩,⟨(R (R Z1975 u110 110) u118 118),Z6950,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),Z7482,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z5290,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z6474,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),Z7089,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,Z7636,Z3351,Z3351⟩⟩,⟨⟨Z653,(R Z5429 u91 91),Z653,Z653⟩,⟨(R u32 Z1560 32),Z6755,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u43 Z2408 43),(R Z7238 u28 28),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3866,(R Z7772 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4624,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),Z5706,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1829,Z6885,Z1829,Z1829⟩,⟨(R u117 Z2761 117),Z7403,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z310 7),Z5010,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1116,(R Z6130 u28 28),Z1116,Z1116⟩,⟨(R u71 Z2016 71),Z6983,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z7515,Z3018,Z3018⟩⟩,⟨⟨(R Z487 u76 76),(R Z5322 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1325,(R Z6566 u28 28),Z1325,Z1325⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7141 u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3443,(R Z7688 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z692,(R Z5468 u91 91),Z692,Z692⟩,⟨(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R Z6783 u28 28),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160)⟩,⟨Z2454,Z7259,Z2454,Z2454⟩,⟨Z4211,(R (R Z7792 u108 108) u116 116),Z4211,Z4211⟩⟩⟩,⟨⟨⟨Z87,Z4703,Z87,Z87⟩,⟨(R u84 Z999 84),Z5772,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1867 u116 116),Z6901,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u117 Z2854 117),Z7438,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z333 71),Z5056,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z6262,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2051,(R (R Z7032 u108 108) u116 116),Z2051,Z2051⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7568 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z551 12),Z5361,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z6674 u108 108),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7168 u108 108) u116 116),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3545,Z7720,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),(R Z5506 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1713,Z6811,Z1713,Z1713⟩,⟨Z2507,Z7282,Z2507,Z2507⟩,⟨Z4286,(R Z7825 u116 116),Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4937 u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1028,Z5852,Z1028,Z1028⟩,⟨Z1925,Z6926,Z1925,Z1925⟩,⟨Z2888,Z7462,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z365 71),(R Z5219 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),(R Z6362 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2074,Z7062,Z2074,Z2074⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7601 u108 108),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z625,Z5398,Z625,Z625⟩,⟨(R Z1495 u125 125),(R Z6727 u108 108),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7203,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3670,(R (R Z7752 u28 28) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u12 Z771 12),Z5563,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1756,(R (R Z6844 u28 28) u108 108),Z1756,Z1756⟩,⟨Z2616,(R Z7322 u28 28),Z2616,Z2616⟩,⟨(R Z4352 u91 91),(R Z7842 u116 116),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4366 u91 91),(R Z7852 u116 116),(R u1 Z7 1)⟩,⟨Z788,Z5579,Z788,Z788⟩,⟨(R Z1764 u114 114),Z6850,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2635 u179 179),Z7336,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4945,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1050,Z5954,Z1050,Z1050⟩,⟨(R (R Z1946 u46 46) u166 166),Z6931,(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨Z2914,(R Z7470 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z370 71),Z5234,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1224,(R Z6394 u116 116),Z1224,Z1224⟩,⟨Z2079,Z7069,Z2079,Z2079⟩,⟨(R (R Z3258 u125 125) u128 128),Z7612,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z632,Z5410,Z632,Z632⟩,⟨(R u126 Z1533 126),Z6739,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2332,(R Z7211 u108 108),Z2332,Z2332⟩,⟨Z3756,(R (R Z7757 u28 28) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4494,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z5680,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z6870 u108 108),Z1818,Z1818⟩,⟨(R u50 Z2669 50),Z7377,(R u50 Z2669 50),(R u50 Z2669 50)⟩⟩,⟨⟨Z290,Z4972,Z290,Z290⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6054,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1986 7),(R Z6961 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),(R Z7488 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z452 12),Z5304,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1282 u91 91),Z6522,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2136,Z7102,Z2136,Z2136⟩,⟨Z3373,Z7654,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5449 u91 91),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1594,Z6761,Z1594,Z1594⟩,⟨Z2431,(R Z7244 u108 108),Z2431,Z2431⟩,⟨Z4060,Z7779,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4654,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z5730,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1834,Z6890,Z1834,Z1834⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7408,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z5020,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u118 118),Z6166,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2023 71),(R Z6995 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),(R Z7525 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z492 u76 76),Z5332,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1337,(R Z6594 u116 116),Z1337,Z1337⟩,⟨(R u43 Z2207 43),(R Z7154 u108 108),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3491,Z7698,Z3491,Z3491⟩⟩,⟨⟨(R Z703 u110 110),(R Z5483 u91 91),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1689 65),Z6788,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7268 u108 108),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z4245,(R Z7799 u108 108),Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4722,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),Z5786,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1893,Z6910,Z1893,Z1893⟩,⟨(R u117 Z2862 117),Z7443,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z338 7),Z5201,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z6298,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,Z7042,Z2058,Z2058⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7588 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z561 12),Z5374,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6702 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2254,Z7179,Z2254,Z2254⟩,⟨Z3610,(R Z7733 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z740 71),Z5524,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u50 Z1726 50),Z6822,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u121 Z2547 121),(R Z7289 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4305,(R Z7830 u116 116),Z4305,Z4305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4392,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z807 u76 76) u96 96),Z5653,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u43 Z1770 43),Z6856,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2656,(R Z7341 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4951,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1056 117),Z5974,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,Z6937,Z1951,Z1951⟩,⟨(R (R Z2929 u116 116) u128 128),Z7474,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z5253,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z6422,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z7074,Z2083,Z2083⟩,⟨(R Z3263 u125 125),(R Z7619 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z644,Z5417,Z644,Z644⟩,⟨(R u126 Z1545 126),(R Z6744 u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7221,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3800,(R (R Z7763 u28 28) u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5688,Z864,Z864⟩,⟨Z1822,(R Z6874 u108 108),Z1822,Z1822⟩,⟨(R u50 Z2677 50),(R Z7384 u108 108),(R u50 Z2677 50),(R u50 Z2677 50)⟩⟩,⟨⟨Z295,Z4992,Z295,Z295⟩,⟨Z1104,Z6082,Z1104,Z1104⟩,⟨(R u7 Z1995 7),(R Z6969 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z7495,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z472,Z5312,Z472,Z472⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6538 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7123,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3380,Z7667,Z3380,Z3380⟩⟩,⟨⟨Z679,(R Z5454 u91 91),Z679,Z679⟩,⟨(R (R Z1602 u91 91) u96 96),Z6767,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2443,(R Z7250 u28 28),Z2443,Z2443⟩,⟨Z4102,(R Z7783 u108 108),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),Z5746,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1838,Z6894,Z1838,Z1838⟩,⟨Z2831,Z7417,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z326 71),Z5034,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z6194 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2036,(R Z7007 u116 116),Z2036,Z2036⟩,⟨(R u57 Z3033 57),Z7546,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5339,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1358,(R Z6622 u116 116),Z1358,Z1358⟩,⟨(R (R u43 Z2215 43) u171 171),Z7160,(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,⟨Z3505,Z7706,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),(R Z5489 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z6795,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7275,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z4251,(R Z7810 u116 116),Z4251,Z4251⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4729,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5830,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1902,(R Z6915 u116 116),Z1902,Z1902⟩,⟨(R u117 Z2866 117),(R Z7450 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z342 7),Z5207,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z6318,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2067,(R Z7049 u108 108),Z2067,Z2067⟩,⟨(R u126 Z3206 126),(R Z7592 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),Z5380,(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨Z1475,Z6716,Z1475,Z1475⟩,⟨(R u12 Z2258 12),Z7193,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3642,(R Z7738 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z748 71),Z5530,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,Z6833,Z1734,Z1734⟩,⟨(R u50 Z2563 50),Z7295,(R u50 Z2563 50),(R u50 Z2563 50)⟩,⟨(R Z4316 u91 91),Z7834,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4411,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,Z5660,Z811,Z811⟩,⟨Z1788,(R Z6861 u116 116),Z1788,Z1788⟩,⟨(R Z2660 u116 116),Z7348,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z269,(R Z4958 u91 91),Z269,Z269⟩,⟨(R u117 Z1067 117),Z5994,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6941,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2941 57),(R Z7479 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),Z5270,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z6446,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z7078 u108 108),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3325,(R Z7630 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z650,(R Z5424 u91 91),Z650,Z650⟩,⟨(R u32 Z1554 32),Z6752,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u43 Z2402 43),Z7231,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3824,Z7769,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4581,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u50 Z882 50),Z5700,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1826,(R Z6880 u108 108),Z1826,Z1826⟩,⟨(R Z2691 u20 20),Z7391,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z304 7),Z4999,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1110,Z6114,Z1110,Z1110⟩,⟨(R u71 Z2010 71),Z6976,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7510 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z484,(R Z5317 u91 91),Z484,Z484⟩,⟨Z1319,(R (R Z6554 u28 28) u108 108),Z1319,Z1319⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z7133 u28 28) u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3386,Z7675,Z3386,Z3386⟩⟩,⟨⟨Z686,(R Z5462 u91 91),Z686,Z686⟩,⟨(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z6773,(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160)⟩,⟨Z2451,(R (R Z7255 u28 28) u116 116),Z2451,Z2451⟩,⟨Z4116,Z7788,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4699,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z969 u91 91),Z5767,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1851,Z6898,Z1851,Z1851⟩,⟨Z2850,Z7427,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z330 71),Z5049,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R Z6218 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2045,Z7021,Z2045,Z2045⟩,⟨(R u121 Z3055 121),(R Z7553 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z547 12),Z5356,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1365 u28 28) u155 155),Z6650,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7164,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3521,(R Z7716 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),(R Z5500 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z6806,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7279 u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z4271,(R Z7819 u108 108),Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4930,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5846,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u117 Z1914 117),Z6923,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2878,Z7458,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z362 71),(R Z5214 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1197 32),(R Z6342 u116 116),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2071,Z7059,Z2071,Z2071⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7596 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z618,Z5394,Z618,Z618⟩,⟨Z1484,Z6722,Z1484,Z1484⟩,⟨Z2295,Z7199,Z2295,Z2295⟩,⟨Z3661,(R Z7748 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z758,Z5548,Z758,Z758⟩,⟨Z1749,(R Z6841 u28 28),Z1749,Z1749⟩,⟨(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),Z7301,(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178)⟩,⟨(R Z4342 u91 91),(R (R Z7838 u108 108) u116 116),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4420,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),Z5667,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z6866,Z1814,Z1814⟩,⟨(R Z2664 u116 116),Z7364,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z285,(R Z4964 u91 91),Z285,Z285⟩,⟨Z1079,Z6010,Z1079,Z1079⟩,⟨(R (R Z1976 u110 110) u118 118),Z6952,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7483 u108 108),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z431 65),Z5293,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z6486 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),Z7090,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,Z7637,Z3352,Z3352⟩⟩,⟨⟨Z654,(R Z5430 u91 91),Z654,Z654⟩,⟨(R u32 Z1562 32),Z6757,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2409,Z7239,Z2409,Z2409⟩,⟨Z3868,(R Z7774 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4631,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),Z5707,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1830,Z6886,Z1830,Z1830⟩,⟨(R u117 Z2764 117),Z7404,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z317 7),Z5014,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,Z6138,Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z6985,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z7516,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5324 u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1326,Z6574,Z1326,Z1326⟩,⟨(R u43 Z2194 43),(R Z7143 u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3446,(R Z7691 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z695,(R Z5470 u91 91),Z695,Z695⟩,⟨Z1659,Z6784,Z1659,Z1659⟩,⟨Z2459,(R Z7261 u108 108),Z2459,Z2459⟩,⟨Z4223,(R Z7793 u108 108),Z4223,Z4223⟩⟩⟩,⟨⟨⟨Z88,Z4704,Z88,Z88⟩,⟨(R u84 Z1001 84),Z5773,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6902,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u117 Z2855 117),Z7439,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z334,(R Z5193 u91 91),Z334,Z334⟩,⟨(R u71 Z1161 71),Z6270,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,(R Z7036 u116 116),Z2052,Z2052⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7569,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z553 12),Z5362,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1447,(R Z6682 u116 116),Z1447,Z1447⟩,⟨(R u43 Z2250 43),(R Z7169 u108 108),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3546,(R Z7721 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),(R Z5507 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u50 Z1718 50),Z6812,(R u50 Z1718 50),(R u50 Z1718 50)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z7283 u108 108),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z4294,Z7826,Z4294,Z4294⟩⟩⟩,⟨⟨⟨Z194,Z4940,Z194,Z194⟩,⟨Z1044,Z5866,Z1044,Z1044⟩,⟨Z1928,Z6927,Z1928,Z1928⟩,⟨Z2897,(R Z7464 u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z366 71),(R Z5220 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,Z6370,Z1212,Z1212⟩,⟨Z2075,Z7063,Z2075,Z2075⟩,⟨Z3254,(R Z7603 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z626,Z5400,Z626,Z626⟩,⟨(R Z1496 u125 125),Z6731,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7204,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3689,(R Z7753 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u32 Z772 32),Z5564,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1759 u114 114),(R Z6845 u28 28),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2619,Z7323,Z2619,Z2619⟩,⟨(R Z4358 u91 91),(R (R Z7844 u108 108) u116 116),(R Z4358 u91 91),(R Z4358 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4367 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z799,Z5580,Z799,Z799⟩,⟨Z1765,Z6851,Z1765,Z1765⟩,⟨Z2651,Z7337,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4947,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,Z5958,Z1051,Z1051⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6932,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7471,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z387,Z5248,Z387,Z387⟩,⟨(R u84 Z1227 84),Z6398,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2080,Z7070,Z2080,Z2080⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7614 u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z635,Z5411,Z635,Z635⟩,⟨(R u126 Z1535 126),Z6741,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2334,(R Z7217 u28 28),Z2334,Z2334⟩,⟨Z3793,(R (R Z7759 u28 28) u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z5682,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z6871,Z1819,Z1819⟩,⟨Z2671,(R Z7379 u108 108),Z2671,Z2671⟩⟩,⟨⟨Z292,Z4977,Z292,Z292⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6058,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),Z6962,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R Z7491 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z453 12),Z5305,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1288,(R Z6526 u116 116),Z1288,Z1288⟩,⟨Z2145,(R Z7103 u108 108),Z2145,Z2145⟩,⟨Z3375,(R Z7658 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5451 u91 91),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1595,(R Z6762 u116 116),Z1595,Z1595⟩,⟨Z2435,Z7245,Z2435,Z2435⟩,⟨(R Z4063 u91 91),(R Z7780 u116 116),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4655,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z5736,Z907,Z907⟩,⟨Z1835,(R Z6891 u28 28),Z1835,Z1835⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7409 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z5029,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u118 118),Z6174,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2030,(R (R Z6997 u28 28) u108 108),Z2030,Z2030⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7533,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z493,Z5333,Z493,Z493⟩,⟨Z1338,Z6602,Z1338,Z1338⟩,⟨(R (R u43 Z2210 43) u171 171),(R Z7156 u116 116),(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,⟨Z3498,Z7699,Z3498,Z3498⟩⟩,⟨⟨(R Z704 u110 110),(R Z5485 u91 91),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1692 65),(R Z6789 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7270 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4246,(R Z7801 u116 116),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4724,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1010 84),Z5788,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1894 u53 53),Z6911,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2863 117),(R Z7444 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z339 7),Z5203,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z6306,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2059,(R Z7043 u28 28),Z2059,Z2059⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7589 u28 28),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u12 Z564 12),Z5375,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6710 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2255 12),Z7182,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3613,(R Z7734 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),Z5525,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u50 Z1729 50),Z6823,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u121 Z2548 121),(R Z7292 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4307,Z7831,Z4307,Z4307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4396,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z808 u96 96),Z5655,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u43 Z1773 43),Z6858,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2657,Z7342,Z2657,Z2657⟩⟩,⟨⟨Z247,(R Z4952 u91 91),Z247,Z247⟩,⟨(R u117 Z1058 117),Z5978,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,Z6938,Z1954,Z1954⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7475 u108 108),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z5256,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z6426,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7075,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3318,Z7620,Z3318,Z3318⟩⟩,⟨⟨Z646,(R Z5419 u91 91),Z646,Z646⟩,⟨(R u126 Z1546 126),(R Z6746 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7223 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3818,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4535,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,Z5690,Z869,Z869⟩,⟨Z1823,(R Z6876 u116 116),Z1823,Z1823⟩,⟨(R u50 Z2678 50),(R Z7386 u116 116),(R u50 Z2678 50),(R u50 Z2678 50)⟩⟩,⟨⟨Z296,Z4994,Z296,Z296⟩,⟨Z1105,(R Z6094 u116 116),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6970,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z7503,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,(R Z5313 u91 91),Z473,Z473⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6542 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7126 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3382,(R Z7669 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z681,(R Z5457 u91 91),Z681,Z681⟩,⟨(R Z1603 u96 96),(R Z6769 u28 28),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2448 u107 107),(R Z7251 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z4103,Z7784,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4671,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z944 84),Z5750,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1839 u164 164),Z6895,(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨Z2832,Z7418,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z327 71),Z5037,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z6198,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,Z7016,Z2041,Z2041⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7548 u108 108),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5352,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1362 u28 28) u155 155),Z6634,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u43 Z2243 43),(R Z7161 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3506,Z7712,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z713 7),(R Z5491 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z6799,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,(R Z7276 u116 116),Z2489,Z2489⟩,⟨(R Z4255 u91 91),(R (R Z7813 u108 108) u116 116),(R Z4255 u91 91),(R Z4255 u91 91)⟩⟩⟩,⟨⟨⟨Z141,Z4730,Z141,Z141⟩,⟨(R (R u84 Z1019 84) u116 116),Z5835,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u117 Z1903 117),Z6919,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2868,Z7455,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z343 7),(R Z5208 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z6326,Z1182,Z1182⟩,⟨Z2068,(R Z7051 u116 116),Z2068,Z2068⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R Z7593 u28 28) u108 108),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z599,Z5381,Z599,Z599⟩,⟨Z1476,Z6717,Z1476,Z1476⟩,⟨Z2259,Z7196,Z2259,Z2259⟩,⟨Z3645,(R (R Z7739 u28 28) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z749 71),Z5531,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1739,(R Z6835 u108 108),Z1739,Z1739⟩,⟨(R u50 Z2576 50),Z7298,(R u50 Z2576 50),(R u50 Z2576 50)⟩,⟨(R Z4322 u91 91),(R Z7835 u116 116),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4415,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z5661,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,Z6863,Z1794,Z1794⟩,⟨(R Z2661 u116 116),Z7350,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z270,(R Z4959 u91 91),Z270,Z270⟩,⟨Z1070,Z5998,Z1070,Z1070⟩,⟨(R Z1972 u110 110),(R Z6942 u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2945 57),Z7480,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),Z5275,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1250 57),Z6450,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z7080 u116 116),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3326,Z7631,Z3326,Z3326⟩⟩,⟨⟨Z651,(R Z5426 u91 91),Z651,Z651⟩,⟨(R u32 Z1555 32),Z6753,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2404,Z7232,Z2404,Z2404⟩,⟨Z3825,Z7770,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4584,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u50 Z883 50),Z5701,(R u50 Z883 50),(R u50 Z883 50)⟩,⟨Z1827,(R Z6881 u116 116),Z1827,Z1827⟩,⟨(R u117 Z2757 117),(R (R Z7393 u108 108) u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z306 7),Z5000,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1113,Z6122,Z1113,Z1113⟩,⟨(R u71 Z2012 71),Z6979,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7512 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z485,(R Z5319 u91 91),Z485,Z485⟩,⟨Z1320,(R Z6558 u28 28),Z1320,Z1320⟩,⟨(R (R Z2185 u108 108) u110 110),Z7139,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3388,(R Z7676 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z689,(R Z5465 u91 91),Z689,Z689⟩,⟨(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R Z6775 u108 108),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160)⟩,⟨(R Z2452 u107 107),Z7257,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z4191,(R Z7789 u116 116),Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4700,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z997 84),Z5769,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1857,(R Z6899 u116 116),Z1857,Z1857⟩,⟨(R u117 Z2852 117),Z7428,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z331 71),Z5050,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z6226 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2046,(R Z7023 u108 108),Z2046,Z2046⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7555 u116 116),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u12 Z548 12),Z5358,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1366 u28 28) u155 155),Z6654,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u43 Z2247 43),(R Z7165 u116 116),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3522,Z7718,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z720 7),(R Z5501 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z6808 u28 28),Z1706,Z1706⟩,⟨(R (R Z2505 u108 108) u128 128),Z7280,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z4272,(R Z7821 u116 116),Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4934,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1023,Z5850,Z1023,Z1023⟩,⟨Z1919,Z6924,Z1919,Z1919⟩,⟨Z2884,(R Z7459 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z363 71),(R Z5215 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1202 32),Z6354,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2072,Z7060,Z2072,Z2072⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7598,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z620,Z5395,Z620,Z620⟩,⟨Z1485,Z6724,Z1485,Z1485⟩,⟨Z2310,(R Z7200 u116 116),Z2310,Z2310⟩,⟨Z3663,(R Z7749 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u32 Z768 32),Z5549,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1751,(R Z6842 u28 28),Z1751,Z1751⟩,⟨(R (R (R (R u50 Z2586 50) u54 54) u58 58) u178 178),(R Z7303 u108 108),(R (R (R (R u50 Z2586 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2586 50) u54 54) u58 58) u178 178)⟩,⟨(R Z4350 u91 91),(R Z7839 u108 108),(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4476,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z5669,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1815 u107 107),(R Z6867 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2665,(R Z7368 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z286,(R Z4965 u91 91),Z286,Z286⟩,⟨Z1082,(R Z6014 u108 108),Z1082,Z1082⟩,⟨Z1977,Z6953,Z1977,Z1977⟩,⟨(R u121 Z2949 121),(R (R Z7484 u108 108) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,Z5295,Z436,Z436⟩,⟨(R u121 Z1271 121),(R Z6494 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z7091 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,(R Z7641 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z657,(R Z5443 u91 91),Z657,Z657⟩,⟨(R u32 Z1563 32),Z6758,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u43 Z2412 43),Z7241,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3955,Z7776,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4643,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z895,Z5714,Z895,Z895⟩,⟨Z1831,Z6887,Z1831,Z1831⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7405,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z5016,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1124 u118 118),Z6150,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2019 71),Z6986,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z7520 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z489 u76 76),(R Z5325 u91 91),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1328,Z6578,Z1328,Z1328⟩,⟨(R u43 Z2196 43),Z7147,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3447,(R Z7692 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z700 u110 110),(R Z5471 u91 91),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1663 1),Z6785,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z7262,Z2461,Z2461⟩,⟨Z4227,(R Z7794 u116 116),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4706,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),Z5780,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6903,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2856,(R Z7440 u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z335 7),Z5196,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z6278 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,Z7037,Z2053,Z2053⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7572,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z555 12),Z5363,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1459,Z6686,Z1459,Z1459⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7172 u116 116),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3547,Z7722,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),(R Z5508 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u50 Z1720 50),(R Z6814 u108 108),(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R u57 (R u50 Z2515 50) 57),(R Z7285 u116 116),(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,⟨Z4295,(R Z7827 u108 108),Z4295,Z4295⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4941,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),Z5867,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1931,(R Z6928 u108 108),Z1931,Z1931⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7466 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5221 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1215 84),Z6374,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2076,(R Z7064 u108 108),Z2076,Z2076⟩,⟨Z3255,Z7604,Z3255,Z3255⟩⟩,⟨⟨Z628,Z5401,Z628,Z628⟩,⟨(R Z1497 u125 125),Z6733,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7205 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3690,(R Z7754 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u32 Z774 32),Z5570,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1761 u114 114),(R (R Z6846 u28 28) u116 116),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2620,Z7326,Z2620,Z2620⟩,⟨(R Z4360 u91 91),(R Z7845 u108 108),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32343 ok32343)
