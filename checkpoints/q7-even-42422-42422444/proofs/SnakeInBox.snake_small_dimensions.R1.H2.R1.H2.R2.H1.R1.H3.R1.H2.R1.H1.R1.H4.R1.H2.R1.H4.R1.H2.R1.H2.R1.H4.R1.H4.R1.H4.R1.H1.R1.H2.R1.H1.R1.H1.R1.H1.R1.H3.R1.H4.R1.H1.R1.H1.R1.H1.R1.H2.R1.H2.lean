import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s23266 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8043591149838238384156) (lf 155653) (lf 155653)) (node (lf 11342766245) (lf 9150539925943575281722) (lf 11342766245) (lf 11342766245)) (node (lf 972894631594852500) (lf 891789696731185164) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227941) (lf 1044949475510583358) (lf 3227941) (lf 3227941))) (node (node (lf 1663115) (lf 11275108392) (lf 1663115) (lf 1663115)) (node (lf 16174817453) (lf 9150639019429028773972) (lf 16174817453) (lf 16174817453)) (node (lf 53332690018385) (lf 7453340371076686266388) (lf 53332690018385) (lf 53332690018385)) (lf 3440987)) (node (node (lf 10182981046450943836164) (lf 9150566939844758159404) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1597507) (lf 5534653800828964536328) (lf 1597507) (lf 1597507)) (node (lf 62129856929895) (lf 8191210137324945391642) (lf 62129856929895) (lf 62129856929895)) (lf 837755296490422283)) (node (node (lf 6375596055) (lf 12482953274) (lf 6375596055) (lf 6375596055)) (node (lf 1053962173263995018) (lf 7453250292487068925960) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 3113076) (lf 8191264186018032074788) (lf 3113076) (lf 3113076)) (lf 105559827677195))) (node (node (node (lf 1204363) (lf 864776897073512476) (lf 1204363) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 9150666030031676768320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8120901717) (lf 1044926382410612748) (lf 8120901717) (lf 8120901717)) (node (lf 3457325) (lf 1044953873959813188) (lf 3457325) (lf 3457325))) (node (node (lf 139275) (lf 954855486690852904) (lf 139275) (lf 139275)) (node (lf 12550824083) (lf 1053968763756265558) (lf 12550824083) (lf 12550824083)) (node (lf 15772475619) (lf 7453178242589612261398) (lf 15772475619) (lf 15772475619)) (lf 3539301)) (node (node (lf 1252047977422446598) (lf 126455917625396) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 46734412128323) (lf 6272568599774962565128) (lf 46734412128323) (lf 46734412128323)) (node (lf 131957436235950) (lf 909818389160312864) (lf 131957436235950) (lf 131957436235950)) (lf 92368037249064)) (node (node (lf 2617548835) (lf 13690912844) (lf 2617548835) (lf 2617548835)) (node (lf 14027432133) (lf 8191237149027105013768) (lf 14027432133) (lf 14027432133)) (node (lf 3416479) (lf 7453376409769309945894) (lf 3416479) (lf 3416479)) (lf 1117009263874179083))) (node (node (node (lf 4630814725) (lf 9150566931048665137180) (lf 4630814725) (lf 4630814725)) (node (lf 164929764409356) (lf 1008918473428697164) (lf 164929764409356) (lf 164929764409356)) (node (lf 14967070875) (lf 7453367388276404027404) (lf 14967070875) (lf 14967070875)) (node (lf 3277119) (lf 8191291228506517274698) (lf 3277119) (lf 3277119))) (node (node (lf 1433735) (lf 1116985074618499112) (lf 1433735) (lf 1433735)) (node (lf 171531867521064) (lf 1053965465221365856) (lf 171531867521064) (lf 171531867521064)) (node (lf 131407143526599) (lf 7453367393773962166294) (lf 131407143526599) (lf 131407143526599)) (lf 3506545)) (node (node (lf 85232590831888008332066826) (lf 8265096207105371308084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630151012419) (lf 1044919785072312328) (lf 56630151012419) (lf 56630151012419)) (node (lf 974899) (lf 127556502716448) (lf 974899) (lf 974899)) (lf 1116991671687872523)) (node (node (lf 55528894341157) (lf 14630469718) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465229) (lf 8781587002582412951560) (lf 5436465229) (lf 5436465229)) (node (lf 3260687) (lf 7674701312056231444522) (lf 3260687) (lf 3260687)) (lf 1053965465221333003))) (node (node (node (lf 1237127) (lf 8633850937998068514856) (lf 1237127) (lf 1237127)) (node (lf 1958063) (lf 1053958868151484500) (lf 1958063) (lf 1958063)) (node (lf 1008926177527169180) (lf 7453160227091591118868) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3457357)) (node (node (lf 1543675923) (lf 918828888695078956) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 909801899371872264) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 6125057707475405668378) (lf 1925227) (lf 1925227)) (lf 3391869)) (node (node (lf 1279039888305635340) (lf 8634058110177997701172) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5973352457) (lf 7674584199774221926408) (lf 5973352457) (lf 5973352457)) (node (lf 2023543) (lf 1044926384021225508) (lf 2023543) (lf 2023543)) (lf 15436144742)) (node (node (lf 810742502000967812) (lf 131956428636256) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5839167571) (lf 8781325796003048243212) (lf 5839167571) (lf 5839167571)) (node (lf 3277083) (lf 7305793463174249873470) (lf 3277083) (lf 3277083)) (lf 8043537106642709839900)))) (node (node (node (node (lf 155659) (lf 8633886960198017777692) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 8043699256020504772672) (lf 15637749927) (lf 15637749927)) (node (lf 52232641372183) (lf 6125057699778824273932) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 8781623061066245931070) (lf 3211559) (lf 3211559))) (node (node (lf 80999653353768227677749252) (lf 136350717116456) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174620817) (lf 1053962166686400598) (lf 16174620817) (lf 16174620817)) (node (lf 1585320401457315920) (lf 8781532965983954173972) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3318163)) (node (node (lf 99516339626131) (lf 1035922479141126188) (lf 99516339626131) (lf 99516339626131)) (node (lf 97322144410151951708749891) (lf 6124949611188743929864) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7584210991) (lf 7453376403172240179226) (lf 7584210991) (lf 7584210991)) (lf 85767678558219)) (node (node (lf 14966579355) (lf 126456320278586) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921869) (lf 8781415865796572561416) (lf 44535388921869) (lf 44535388921869)) (node (lf 210014640652350) (lf 1044953871812329508) (lf 210014640652350) (lf 210014640652350)) (lf 954875276826345483))) (node (node (node (lf 1597587) (lf 954848889621086236) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 8486457149184428113996) (lf 102815948431523) (lf 102815948431523)) (node (lf 16711885013) (lf 7453250294686092181516) (lf 16711885013) (lf 16711885013)) (node (lf 3424565) (lf 8191264204709729747014) (lf 3424565) (lf 3424565))) (node (node (lf 253963) (lf 1008898681950879784) (lf 253963) (lf 253963)) (node (lf 11363716796102272647188) (lf 1008926170010091610) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15772442787) (lf 909809593067241494) (lf 15772442787) (lf 15772442787)) (lf 3359083)) (node (node (lf 14563860629) (lf 864790091213045812) (lf 14563860629) (lf 14563860629)) (node (lf 6778691653) (lf 7674521149379438624776) (lf 6778691653) (lf 6778691653)) (node (lf 24696987758) (lf 855777391849848864) (lf 24696987758) (lf 24696987758)) (lf 11543085063)) (node (node (lf 11476967587) (lf 126457528238156) (lf 11476967587) (lf 11476967587)) (node (lf 936861435992506508) (lf 7674737322161552801800) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3211529) (lf 7674755353052736733222) (lf 3211529) (lf 3211529)) (lf 126450683002891))) (node (node (node (lf 13221568645) (lf 9150593952646429409308) (lf 13221568645) (lf 13221568645)) (node (lf 11611234445) (lf 1035940071327170636) (lf 11611234445) (lf 11611234445)) (node (lf 120410684874907) (lf 8781532961585907662860) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 1044957173300052048) (lf 3547567) (lf 3547567))) (node (node (lf 1140957193) (lf 8633886968994110799916) (lf 1140957193) (lf 1140957193)) (node (lf 32439015923739) (lf 8855491120846208843872) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076870068535266394278) (lf 7674755344256643710998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424627)) (node (node (lf 120409073885339) (lf 8855392017465150701620) (lf 120409073885339) (lf 120409073885339)) (node (lf 126457193447558) (lf 882780298318970888) (lf 126457193447558) (lf 126457193447558)) (node (lf 13651122103079349665842) (lf 936859778536783904) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 13690830859)) (node (node (lf 88255274414891845003001860) (lf 15704342614) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7583965261) (lf 8781650052977196253192) (lf 7583965261) (lf 7583965261)) (node (lf 3195157) (lf 8781505956480817807402) (lf 3195157) (lf 3195157)) (lf 128649974808587))) (node (node (node (lf 2751602697) (lf 7822230227550390878248) (lf 2751602697) (lf 2751602697)) (node (lf 12819226791) (lf 9150566961834990714964) (lf 12819226791) (lf 12819226791)) (node (lf 6510338139) (lf 747678904554356756) (lf 6510338139) (lf 6510338139)) (lf 3391829)) (node (node (lf 10134659219) (lf 954857684774584364) (lf 10134659219) (lf 10134659219)) (node (lf 106115691405487) (lf 114357061681184) (lf 106115691405487) (lf 106115691405487)) (node (lf 1630363545429098538) (lf 7231871359099246788634) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506557)) (node (node (lf 10537361549) (lf 8634085131775761973300) (lf 10537361549) (lf 10537361549)) (node (lf 1663051) (lf 8781388844198808289288) (lf 1663051) (lf 1663051)) (node (lf 974935) (lf 7453340379872779288612) (lf 974935) (lf 974935)) (lf 16644104312)) (node (node (lf 10847144907794593103878) (lf 16107044964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916739) (lf 7010456379322219577356) (lf 14295916739) (lf 14295916739)) (node (lf 3391773) (lf 1044942878440718398) (lf 3391773) (lf 3391773)) (lf 9150341751067296202780)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116558702215196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749897) (lf 8634031095177303195712) (lf 15637749897) (lf 15637749897)) (node (lf 53332287348821) (lf 7453223273088327909388) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326247) (lf 7674737355146901635140) (lf 3326247) (lf 3326247))) (node (node (lf 95117487743109) (lf 7822338313941447966760) (lf 95117487743109) (lf 95117487743109)) (node (lf 1080969475363537040) (lf 1035951066443415638) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 15101321433) (lf 8781559987581718446100) (lf 15101321433) (lf 15101321433)) (lf 3440993)) (node (node (lf 14295408773) (lf 9150620983040286703660) (lf 14295408773) (lf 14295408773)) (node (lf 15235326147) (lf 7674476113383164837896) (lf 15235326147) (lf 15235326147)) (node (lf 7449927727) (lf 8191264180520473935898) (lf 7449927727) (lf 7449927727)) (lf 1053928081825431563)) (node (node (lf 999903581552459926) (lf 12885606464) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12248998395249496195084) (lf 7674701293364533772296) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3187075) (lf 7231979452087373643814) (lf 3187075) (lf 3187075)) (lf 112156897542155))) (node (node (node (lf 872488965) (lf 981870486714236956) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1008918473160179788) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232909905947) (lf 7231979437793722482700) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227961) (lf 8191291226307494019142) (lf 3227961) (lf 3227961))) (node (node (lf 81605370723245044590002182) (lf 1116985074618384424) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 99517749035156) (lf 9150593986731289870426) (lf 99517749035156) (lf 99517749035156)) (node (lf 1603345245796859940) (lf 7674593214670058078230) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3506539)) (node (node (lf 14496743572) (lf 8265060178308352278580) (lf 14496743572) (lf 14496743572)) (node (lf 112163408068740) (lf 6051225685288554807304) (lf 112163408068740) (lf 112163408068740)) (node (lf 16175194345) (lf 972881979022753824) (lf 16175194345) (lf 16175194345)) (lf 1008900880973791243)) (node (node (lf 12013854883) (lf 14227783764) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 8781541966586139164680) (lf 7449747535) (lf 7449747535)) (node (lf 3178765) (lf 8781559997477323096102) (lf 3178765) (lf 3178765)) (lf 1008926169741606923))) (node (node (node (lf 11074183301) (lf 1116978477548732444) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 8634112166567665778764) (lf 4228243499) (lf 4228243499)) (node (lf 1794253) (lf 8781541968785162420236) (lf 1794253) (lf 1794253)) (lf 3342663)) (node (node (lf 5435957257) (lf 11543429164) (lf 5435957257) (lf 5435957257)) (node (lf 1414162721943142426) (lf 1080990361923141732) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076870067985174806694) (lf 8191291199919214952470) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481)) (node (node (lf 8043618171440365453450) (lf 98962758090804) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5973270597) (lf 972852292208558088) (lf 5973270597) (lf 5973270597)) (node (lf 1859795) (lf 127557308121120) (lf 1859795) (lf 1859795)) (lf 1106006)) (node (node (lf 99517413531813) (lf 14630551642) (lf 99517413531813) (lf 99517413531813)) (node (lf 7583965201) (lf 7453151215494289850380) (lf 7583965201) (lf 7583965201)) (node (lf 3211543) (lf 1044943976610185258) (lf 3211543) (lf 3211543)) (lf 1080992560946429963))) (node (node (node (lf 1138699) (lf 9150395800859894513704) (lf 1138699) (lf 1138699)) (node (lf 16174669997) (lf 9150593983432754987092) (lf 16174669997) (lf 16174669997)) (node (lf 6376087639) (lf 909808493555613716) (lf 6376087639) (lf 6376087639)) (lf 3539285)) (node (node (lf 10403111059) (lf 8634031084182186917932) (lf 10403111059) (lf 10403111059)) (node (lf 105565935583390) (lf 882809988421550142) (lf 105565935583390) (lf 105565935583390)) (node (lf 131407411765419) (lf 7969741122048971030554) (lf 131407411765419) (lf 131407411765419)) (lf 3408255)) (node (node (lf 2214846491) (lf 1080962874132430900) (lf 2214846491) (lf 2214846491)) (node (lf 99740291233317385855918090) (lf 7453232278088559411208) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2039929) (lf 7453367401470543560740) (lf 2039929) (lf 2039929)) (lf 102260353220619)) (node (node (lf 1035920284480454790) (lf 136354877866086) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 46734814781461) (lf 8191048000041778364428) (lf 46734814781461) (lf 46734814781461)) (node (lf 3522845) (lf 7969885257028256448574) (lf 3522845) (lf 3522845)) (lf 8043555121041219354652)))) (node (node (node (node (lf 1335429) (lf 10469802012) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 8634058116775067467840) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526963769431) (lf 7231871351402665394188) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260715) (lf 7969930296323065118788) (lf 3260715) (lf 3260715))) (node (node (lf 6346382602072256233604) (lf 9150503887250951602216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550840499) (lf 126450683117654) (lf 12550840499) (lf 12550840499)) (node (lf 6913040483) (lf 1071984264596013076) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 7822230220957683957892) (lf 12080300084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 14161633475) (lf 5682272789415183171592) (lf 14161633475) (lf 14161633475)) (node (lf 132507192058031) (lf 8781650062872800903194) (lf 132507192058031) (lf 132507192058031)) (lf 11274616843)) (node (node (lf 10625612834976808796176) (lf 126456722931776) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14027432139) (lf 7305793433487435923464) (lf 14027432139) (lf 14027432139)) (node (lf 3252619) (lf 8191210143922015158310) (lf 3252619) (lf 3252619)) (lf 981901273039798283))) (node (node (node (lf 1409392645) (lf 1116978477548617756) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 8265123241897275113548) (lf 1417261) (lf 1417261)) (node (lf 1558297154224275482) (lf 7969849200743446724620) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473723) (lf 1044953874094030918) (lf 3473723) (lf 3473723))) (node (node (lf 1433745) (lf 1008898682219397160) (lf 1433745) (lf 1433745)) (node (lf 8120606761) (lf 1117012562409193562) (lf 8120606761) (lf 8120606761)) (node (lf 13208400242012121219110) (lf 7453340372176197894166) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408241)) (node (node (lf 32437539397651) (lf 8855355988668131672116) (lf 32437539397651) (lf 32437539397651)) (node (lf 1630279) (lf 7453178234893030866952) (lf 1630279) (lf 1630279)) (node (lf 958563) (lf 909834881834975264) (lf 958563) (lf 958563)) (lf 954862082686615563)) (node (node (lf 1351717) (lf 126458065109076) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 8781559980984648679432) (lf 6375989319) (lf 6375989319)) (node (lf 3293453) (lf 1044957170481479718) (lf 3293453) (lf 3293453)) (lf 1117012562409111563))) (node (node (node (lf 188423) (lf 8855491083462813499420) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 981901273039814740) (lf 7449600047) (lf 7449600047)) (node (lf 1843357) (lf 8781559983183671934988) (lf 1843357) (lf 1843357)) (lf 3162443)) (node (node (lf 14026940557) (lf 126455380754476) (lf 14026940557) (lf 14026940557)) (node (lf 104466155454634) (lf 9150639029324633423974) (lf 104466155454634) (lf 104466155454634)) (node (lf 136905372803241) (lf 855768595756744730) (lf 136905372803241) (lf 136905372803241)) (lf 3506553)) (node (node (lf 18143888236557) (lf 1116991671688151092) (lf 18143888236557) (lf 18143888236557)) (node (lf 5973270537) (lf 6272631650169745866760) (lf 5973270537) (lf 5973270537)) (node (lf 991349) (lf 7453232293481722200100) (lf 991349) (lf 991349)) (lf 15033171979)) (node (node (lf 6641602578041397330052) (lf 136354072559706) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 131955422757008) (lf 7010438364923710062604) (lf 131955422757008) (lf 131955422757008)) (node (lf 3326231) (lf 8191264189316566958122) (lf 3326231) (lf 3326231)) (lf 92369446043676))) (node (node (node (lf 614411) (lf 116559507521576) (lf 614411) (lf 614411)) (node (lf 12953428137) (lf 1117009263874310228) (lf 12953428137) (lf 12953428137)) (node (lf 123160269373598) (lf 7305649324896429572116) (lf 123160269373598) (lf 123160269373598)) (lf 3473751)) (node (node (lf 14161240211) (lf 1053936877918928940) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 999903578733396030) (lf 1581121) (lf 1581121)) (node (lf 130857655943338) (lf 8191120065332397817882) (lf 130857655943338) (lf 130857655943338)) (lf 3539327)) (node (node (lf 2080595991) (lf 8855491096656953032756) (lf 2080595991) (lf 2080595991)) (node (lf 129207314784459) (lf 1044926382142177288) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712122600) (lf 7674737337554715590692) (lf 16712122600) (lf 16712122600)) (lf 954868679756480523)) (node (node (lf 2751782949) (lf 7822338323837052616762) (lf 2751782949) (lf 2751782949)) (node (lf 12544308434414017740820) (lf 747674506507845644) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3277089) (lf 7674755366246876266558) (lf 3277089) (lf 3277089)) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 286725) (lf 8264952078723155656732) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 1035930175722520634) (lf 92919941079177) (lf 92919941079177)) (node (lf 52232775721031) (lf 909804095509102604) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260709) (lf 8781587032269226901566) (lf 3260709) (lf 3260709))) (node (node (lf 1155085) (lf 126455112319016) (lf 1155085) (lf 1155085)) (node (lf 16174653585) (lf 9150666041026793046100) (lf 16174653585) (lf 16174653585)) (node (lf 53332690018337) (lf 8191210134026410508308) (lf 53332690018337) (lf 53332690018337)) (lf 3473755)) (node (node (lf 10182981059645083369476) (lf 8486511174787770613804) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4765294659) (lf 5682227753418909384712) (lf 4765294659) (lf 4765294659)) (node (lf 7584211051) (lf 1044939577489866778) (lf 7584211051) (lf 7584211051)) (lf 864776894657298443)) (node (node (lf 6375858207) (lf 119859250413626) (lf 6375858207) (lf 6375858207)) (node (lf 1053962173196812426) (lf 7674611221371986198536) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986864223) (lf 1044946175230820388) (lf 7986864223) (lf 7986864223)) (lf 1053947873035026443))) (node (node (node (lf 1335435) (lf 8633941003393546321948) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 8043735291414593568844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8120967257) (lf 7010528436916257636364) (lf 8120967257) (lf 8120967257)) (node (lf 3506477) (lf 1044957172494745668) (lf 3506477) (lf 3506477))) (node (node (lf 253969) (lf 8855392010868080934952) (lf 253969) (lf 253969)) (node (lf 1482805) (lf 1080992560946430038) (lf 1482805) (lf 1482805)) (node (lf 15504007363) (lf 8191048005539336503318) (lf 15504007363) (lf 15504007363)) (lf 3408231)) (node (node (lf 10256777031044682629126) (lf 128654940913716) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55531042021443) (lf 7231799291609604079624) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407344877742) (lf 936839987327189024) (lf 131407344877742) (lf 131407344877742)) (lf 1035920282332479528)) (node (node (lf 2885984291) (lf 119860458373196) (lf 2885984291) (lf 2885984291)) (node (lf 114912724033677) (lf 1044942874816839688) (lf 114912724033677) (lf 114912724033677)) (node (lf 3482023) (lf 7674737338654227218470) (lf 3482023) (lf 3482023)) (lf 1117009265149542484))) (node (node (node (lf 9463472261) (lf 1008892085149630492) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 8486511192379956658252) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569883) (lf 7674728317161321299980) (lf 14698569883) (lf 14698569883)) (node (lf 3309887) (lf 8781587038866296668234) (lf 3309887) (lf 3309887))) (node (node (lf 1433759) (lf 8634112146776456478760) (lf 1433759) (lf 1433759)) (node (lf 1405189058732654632) (lf 1080987063388242016) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 135805726941383) (lf 7674728322658879438870) (lf 135805726941383) (lf 135805726941383)) (lf 3539313)) (node (node (lf 85232590957989897477251082) (lf 954862083760619572) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 56630687948871) (lf 8781343808202534502408) (lf 56630687948871) (lf 56630687948871)) (node (lf 811091) (lf 909835981346619424) (lf 811091) (lf 811091)) (lf 12482723851)) (node (node (lf 55528894275589) (lf 15033172054) (lf 55528894275589) (lf 55528894275589)) (node (lf 53331750412365) (lf 8191327221019652587528) (lf 53331750412365) (lf 53331750412365)) (node (lf 3293455) (lf 7969849217236121141290) (lf 3293455) (lf 3293455)) (lf 1117015860944044043))) (node (node (node (lf 1368199) (lf 9150359772062875484200) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 1117009263874195540) (lf 11745452199) (lf 11745452199)) (node (lf 1826911) (lf 7010456383720266088468) (lf 1826911) (lf 1826911)) (lf 3490125)) (node (node (lf 1812111379) (lf 8486421102795223040044) (lf 1812111379) (lf 1812111379)) (node (lf 4362592315) (lf 936831193717538838) (lf 4362592315) (lf 4362592315)) (node (lf 61030076801099) (lf 7453223280784909303834) (lf 61030076801099) (lf 61030076801099)) (lf 3416479)) (node (node (lf 1279038238836817932) (lf 8855419039062914973748) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1477229061658427460) (lf 7969732104954111623176) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 991351) (lf 8781397866791225835556) (lf 991351) (lf 991351)) (lf 15704342539)) (node (node (lf 810742502202318980) (lf 136354475212896) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6107603027) (lf 693631310576697356) (lf 6107603027) (lf 6107603027)) (node (lf 3293467) (lf 7453367415764194721854) (lf 3293467) (lf 3293467)) (lf 8264898035527627112476)))) (node (node (node (node (lf 286731) (lf 102265050841116) (lf 286731) (lf 286731)) (node (lf 11342749833) (lf 8265060184905422045248) (lf 11342749833) (lf 11342749833)) (node (lf 103367511432038939215151174) (lf 6272631652368769122316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227943) (lf 1044957172092092478) (lf 3227943) (lf 3227943))) (node (node (lf 81000833945388945089052676) (lf 8633913988392851816488) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174817425) (lf 1080983764853276758) (lf 16174817425) (lf 16174817425)) (node (lf 1585320401457315872) (lf 7453376399873705295892) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342687)) (node (node (lf 10537312389) (lf 1053936877919043628) (lf 10537312389) (lf 10537312389)) (node (lf 13356277955) (lf 7231754255613330292744) (lf 13356277955) (lf 13356277955)) (node (lf 7449960551) (lf 8191246166121964421146) (lf 7449960551) (lf 7449960551)) (lf 981870486713761799)) (node (node (lf 12819095703) (lf 136351925076026) (lf 12819095703) (lf 12819095703)) (node (lf 42336231399437) (lf 7231979435594699227144) (lf 42336231399437) (lf 42336231399437)) (node (lf 210014640521278) (lf 1044957170347261988) (lf 210014640521278) (lf 210014640521278)) (lf 112155958018059))) (node (node (node (lf 1597603) (lf 8634031075386093895708) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 8634031101774372962380) (lf 129205167038635) (lf 129205167038635)) (node (lf 16711950553) (lf 7674611223571009454092) (lf 16711950553) (lf 16711950553)) (node (lf 3522869) (lf 1044946177512521798) (lf 3522869) (lf 3522869))) (node (node (lf 385035) (lf 92365688324136) (lf 385035) (lf 385035)) (node (lf 99517816152213) (lf 8486511200076538052698) (lf 99517816152213) (lf 99517816152213)) (node (lf 1603345245797105732) (lf 7453223278585886048278) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3391851)) (node (node (lf 14563860617) (lf 8633941016587685855284) (lf 14563860617) (lf 14563860617)) (node (lf 55531042086981) (lf 8191029983444245594120) (lf 55531042086981) (lf 55531042086981)) (node (lf 202317723713616) (lf 909820588183601184) (lf 202317723713616) (lf 202317723713616)) (lf 11543085067)) (node (node (lf 12013838499) (lf 128656551526476) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 7969885227341442498568) (lf 5436465227) (lf 5436465227)) (node (lf 3227913) (lf 7969903258232626429990) (lf 3227913) (lf 3227913)) (lf 128649974693899))) (node (node (node (lf 10000375941) (lf 1035913683048103964) (lf 10000375941) (lf 10000375941)) (node (lf 11611185293) (lf 1053954470105088076) (lf 11611185293) (lf 11611185293)) (node (lf 999919527894007962) (lf 7453376395475658784780) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457347) (lf 8781650092559614853200) (lf 3457347) (lf 3457347))) (node (node (lf 2214731789) (lf 9150395803058917769260) (lf 2214731789) (lf 2214731789)) (node (lf 1414164371814629418) (lf 9150639026026098540640) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8781695141208057757862) (lf 8191264178321450680342) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473779)) (node (node (lf 120409073901723) (lf 9150539922645040398388) (lf 120409073901723) (lf 120409073901723)) (node (lf 15436669062) (lf 891787497707929608) (lf 15436669062) (lf 15436669062)) (node (lf 2023651) (lf 127556905418784) (lf 2023651) (lf 2023651)) (lf 14228185172)) (node (node (lf 95119098552483) (lf 16107044950) (lf 95119098552483) (lf 95119098552483)) (node (lf 62128917192781) (lf 1071984263790706696) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227925) (lf 7453367404769078444074) (lf 3227925) (lf 3227925)) (lf 131948912345099))) (node (node (node (lf 9740061023700435124228) (lf 810740297675210792) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040583343) (lf 1008922871475208276) (lf 16040583343) (lf 16040583343)) (node (lf 53332690001999) (lf 855765297221861396) (lf 53332690001999) (lf 53332690001999)) (lf 3424597)) (node (node (lf 10403094675) (lf 8265096202707324796972) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405471) (lf 909818392046288934) (lf 106115691405471) (lf 106115691405471)) (node (lf 1630363545428901930) (lf 7305658335394219212826) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539325)) (node (node (lf 10537312397) (lf 9150593965840568942644) (lf 10537312397) (lf 10537312397)) (node (lf 58829979623499) (lf 6272640657369000624136) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798679) (lf 7674701308757696561188) (lf 7986798679) (lf 7986798679)) (lf 16643981323)) (node (node (lf 127005338443943) (lf 16643981412) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698569923) (lf 7231817308207136849932) (lf 14698569923) (lf 14698569923)) (node (lf 3440925) (lf 8781532989073698357310) (lf 3440925) (lf 3440925)) (lf 6641602571436743295004)))) (node (node (node (node (lf 1106053) (lf 10469687324) (lf 1106053) (lf 1106053)) (node (lf 1044928033423917192) (lf 105559827857472) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5973401685) (lf 7674584201973245181964) (lf 5973401685) (lf 5973401685)) (node (lf 3162411) (lf 7969885260326791331908) (lf 3162411) (lf 3162411))) (node (node (lf 95118293049477) (lf 8265060171711282511912) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080969475363504272) (lf 1053965465221333078) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 15101272273) (lf 8191291198819703324692) (lf 15101272273) (lf 15101272273)) (lf 3490145)) (node (node (lf 14295670933) (lf 105565196386356) (lf 14295670933) (lf 14295670933)) (node (lf 13624729795) (lf 8190984947447971807240) (lf 13624729795) (lf 13624729795)) (node (lf 110620845065368920025317422) (lf 1044946174559731738) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080949679992307723)) (node (node (lf 35736342732817) (lf 119859653066816) (lf 35736342732817) (lf 35736342732817)) (node (lf 1495239061920104460) (lf 7969849198544423469064) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3195139) (lf 7305766428382346068006) (lf 3195139) (lf 3195139)) (lf 1035940071326973963))) (node (node (node (lf 1409359877) (lf 85768618557468) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695816810634) (lf 1035940071327055948) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 52232909840411) (lf 7305766414088694906892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277113) (lf 1044949476047454278) (lf 3277113) (lf 3277113))) (node (node (lf 1187979) (lf 8265123222106065813544) (lf 1187979) (lf 1187979)) (node (lf 12148048020) (lf 1035947767908565082) (lf 12148048020) (lf 12148048020)) (node (lf 1892455) (lf 1044926383081701398) (lf 1892455) (lf 1892455)) (lf 3162479)) (node (node (lf 14496743560) (lf 918833286741590068) (lf 14496743560) (lf 14496743560)) (node (lf 116561454579844) (lf 6125012661583527231496) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175194321) (lf 999903577189629984) (lf 16175194321) (lf 16175194321)) (lf 12080021515)) (node (node (lf 15235080355) (lf 119860995244116) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 7674755336560062316552) (lf 5302214727) (lf 5302214727)) (node (lf 3195149) (lf 7969930279830390702118) (lf 3195149) (lf 3195149)) (lf 119853479051275))) (node (node (node (lf 13221666949) (lf 8634112140179386712092) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 9150621000632472748108) (lf 7449468971) (lf 7449468971)) (node (lf 1794205) (lf 7674755338759085572108) (lf 1794205) (lf 1794205)) (lf 3408201)) (node (node (lf 5436088337) (lf 119858310889516) (lf 5436088337) (lf 5436088337)) (node (lf 105015911276715) (lf 1080992560946430052) (lf 105015911276715) (lf 105015911276715)) (node (lf 136905372803303) (lf 1044949472826228758) (lf 136905372803303) (lf 136905372803303)) (lf 3408249)) (node (node (lf 8043618172539877081226) (lf 1035926877187522612) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294601) (lf 127552475889672) (lf 4765294601) (lf 4765294601)) (node (lf 1859763) (lf 127557845057568) (lf 1859763) (lf 1859763)) (lf 704523)) (node (node (lf 95119098552453) (lf 126458467762266) (lf 95119098552453) (lf 95119098552453)) (node (lf 101553901350691461298487312) (lf 8191020978444014092300) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227927) (lf 8781541985277836836906) (lf 3227927) (lf 3227927)) (lf 1117021359777448042))) (node (node (node (lf 106507) (lf 102265856147496) (lf 106507) (lf 106507)) (node (lf 12953444521) (lf 1035944469373681748) (lf 12953444521) (lf 12953444521)) (node (lf 105784551419033653416149022) (lf 936830091722489876) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359063)) (node (node (lf 12013723795) (lf 8855392013067104190508) (lf 12013723795) (lf 12013723795)) (node (lf 864796144299262110) (lf 909831586185822270) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 129207851638955) (lf 8191102050933888303130) (lf 129207851638955) (lf 129207851638955)) (lf 3441023)) (node (node (lf 2214846487) (lf 1116991671688265780) (lf 2214846487) (lf 2214846487)) (node (lf 99740291233317385788735498) (lf 7674593206973476683784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1693419988264583256) (lf 7674728330355460833316) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 981886979388424203)) (node (node (lf 1035923583082487942) (lf 131957099724906) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933972254741) (lf 1044919785340747788) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178785) (lf 8191246185913173721150) (lf 3178785) (lf 3178785)) (lf 774704904525938716)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 1008911876358930496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8120901719) (lf 7453232280287582666764) (lf 8120901719) (lf 8120901719)) (node (lf 3309867) (lf 8191291225207982391364) (lf 3309867) (lf 3309867))) (node (node (lf 7526974222789667537028) (lf 954855485751328808) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170915) (lf 128649974808662) (lf 12148170915) (lf 12148170915)) (node (lf 7181475939) (lf 693636808134836246) (lf 7181475939) (lf 7181475939)) (lf 3424613)) (node (node (lf 1237015) (lf 119858847760436) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 675614713043927048) (lf 15235375299) (lf 15235375299)) (node (lf 131407411994799) (lf 909817289648668704) (lf 131407411994799) (lf 131407411994799)) (lf 954855489039663144)) (node (node (lf 10625756950164884652048) (lf 131954281152576) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912724082829) (lf 7453367386077380771848) (lf 114912724082829) (lf 114912724082829)) (node (lf 3260675) (lf 7305793449980110340134) (lf 3260675) (lf 3260675)) (lf 116554944118795))) (node (node (node (lf 2483134469) (lf 981870487385358364) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 981896875664425036) (lf 24741897609229) (lf 24741897609229)) (node (lf 1558297154224209946) (lf 8191210129628363997196) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506491) (lf 1044957172628963398) (lf 3506491) (lf 3506491))) (node (node (lf 1302667) (lf 8634085125178692206632) (lf 1302667) (lf 1302667)) (node (lf 8120705065) (lf 8855491117547673960538) (lf 8120705065) (lf 8120705065)) (node (lf 13208400238163494748198) (lf 7969849206241004863510) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3441009)) (node (node (lf 50031738724379) (lf 9150503893848021368884) (lf 50031738724379) (lf 50031738724379)) (node (lf 6912794691) (lf 7674539163777948139528) (lf 6912794691) (lf 6912794691)) (node (lf 958547) (lf 936856480001851424) (lf 958547) (lf 958547)) (lf 98961818288139)) (node (node (lf 29140078370853) (lf 128657088397396) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 7969930263337716285448) (lf 7449731143) (lf 7449731143)) (node (lf 3162383) (lf 1071984265803972646) (lf 3162383) (lf 3162383)) (lf 1117012563684425818))) (node (node (node (lf 319495) (lf 9150638988642703196188) (lf 319495) (lf 319495)) (node (lf 1433771) (lf 1008922871206690900) (lf 1433771) (lf 1433771)) (node (lf 1745101) (lf 8191291194421656813580) (lf 1745101) (lf 1745101)) (lf 3195211)) (node (node (lf 1187977) (lf 136350985551916) (lf 1187977) (lf 1187977)) (node (lf 104466155454618) (lf 9150666050922397696102) (lf 104466155454618) (lf 104466155454618)) (node (lf 136355549880550) (lf 882790193923620890) (lf 136355549880550) (lf 136355549880550)) (lf 3187075)) (node (node (lf 15944730714125) (lf 8265123228703135580212) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973352517) (lf 7231862342004387381256) (lf 5973352517) (lf 5973352517)) (node (lf 958565) (lf 7674593222366639472676) (lf 958565) (lf 958565)) (lf 819207)) (node (node (lf 810742502202319010) (lf 15033204832) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1080987069898653840) (lf 7453160222693544607756) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3162395) (lf 1044946175633473578) (lf 3162395) (lf 3162395)) (lf 7084306414808068325404))) (node (node (node (lf 1155211) (lf 11274993704) (lf 1155211) (lf 1155211)) (node (lf 11611218065) (lf 8634112170965712289876) (lf 11611218065) (lf 11611218065)) (node (lf 15034212510) (lf 7453223277486374420500) (lf 15034212510) (lf 15034212510)) (lf 3490135)) (node (node (lf 1220629) (lf 1116987273641639980) (lf 1220629) (lf 1220629)) (node (lf 4362592289) (lf 999910175803162698) (lf 4362592289) (lf 4362592289)) (node (lf 129207784521898) (lf 7305766421785276301338) (lf 129207784521898) (lf 129207784521898)) (lf 756690508633669660)) (node (node (lf 4228112411) (lf 9150639001836842729524) (lf 4228112411) (lf 4228112411)) (node (lf 129207314768067) (lf 8781397851398063046664) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712122584) (lf 7969885242734605287460) (lf 16712122584) (lf 16712122584)) (lf 105558888153099)) (node (node (lf 22542605918217) (lf 918836584336949306) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544308436063486509076) (lf 765688905285763084) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326241) (lf 7969903271426765963326) (lf 3326241) (lf 3326241)) (lf 98966515908636))))) (node (node (node (node (node (lf 548869) (lf 810733701544968220) (lf 548869) (lf 548869)) (node (lf 128104447402149) (lf 1116994970223149114) (lf 128104447402149) (lf 128104447402149)) (node (lf 52232775720983) (lf 936825693675978764) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309861) (lf 8191327250706466537534) (lf 3309861) (lf 3309861))) (node (node (lf 24740957921293) (lf 128654135607336) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953395345) (lf 119853479051350) (lf 12953395345) (lf 12953395345)) (node (lf 53332689952801) (lf 7305793440084505690132) (lf 53332689952801) (lf 53332689952801)) (lf 3490139)) (node (node (lf 10537312403) (lf 8634085127377715462188) (lf 10537312403) (lf 10537312403)) (node (lf 5033746499) (lf 630578716770140168) (lf 5033746499) (lf 5033746499)) (node (lf 7584211047) (lf 8781505947684724785178) (lf 7584211047) (lf 7584211047)) (lf 918820090991050763)) (node (node (lf 10671579287) (lf 123157785346106) (lf 10671579287) (lf 10671579287)) (node (lf 1679437) (lf 7969759126551875895304) (lf 1679437) (lf 1679437)) (node (lf 7449862207) (lf 8781559996377811468324) (lf 7449862207) (lf 7449862207)) (lf 1116998268757737479))) (node (node (node (lf 1597579) (lf 9150449837458353291292) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 8265096220299510841420) (lf 102816082665643) (lf 102816082665643)) (node (lf 136904298930389) (lf 7231889365801174908940) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522861) (lf 1071984267817238596) (lf 3522861) (lf 3522861))) (node (node (lf 385041) (lf 9150539916047970631720) (lf 385041) (lf 385041)) (node (lf 3557187605) (lf 1117021358502264918) (lf 3557187605) (lf 3557187605)) (node (lf 15504007331) (lf 747680004065984534) (lf 15504007331) (lf 15504007331)) (lf 3424615)) (node (node (lf 86871553228934) (lf 131953475846196) (lf 86871553228934) (lf 86871553228934)) (node (lf 5704884293) (lf 7305586267904576503816) (lf 5704884293) (lf 5704884293)) (node (lf 1974385) (lf 972868784883023904) (lf 1974385) (lf 1974385)) (lf 1080956278606266408)) (node (node (lf 2886000675) (lf 123158993305676) (lf 2886000675) (lf 2886000675)) (node (lf 14027432077) (lf 8781532959386884407304) (lf 14027432077) (lf 14027432077)) (node (lf 3383707) (lf 7969885243834116915238) (lf 3383707) (lf 3383707)) (lf 119852807929867))) (node (node (node (lf 10000343173) (lf 8486511165991677591580) (lf 10000343173) (lf 10000343173)) (node (lf 164929764360204) (lf 8634085144969901506636) (lf 164929764360204) (lf 164929764360204)) (node (lf 14698504347) (lf 8191237151226128269324) (lf 14698504347) (lf 14698504347)) (node (lf 3350935) (lf 8191327260602071187536) (lf 3350935) (lf 3350935))) (node (node (lf 783713206245867654) (lf 98967589650476) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1531963) (lf 1117015860944076896) (lf 1531963) (lf 1531963)) (node (lf 131407143297191) (lf 7674737329858134196246) (lf 131407143297191) (lf 131407143297191)) (lf 3359091)) (node (node (lf 102815008792731) (lf 8486457135990288580660) (lf 102815008792731) (lf 102815008792731)) (node (lf 98531217821735768159698950) (lf 738665108095631368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811059) (lf 972886377069330464) (lf 811059) (lf 811059)) (lf 12885426183)) (node (node (lf 88253503491431971867082756) (lf 819286) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6510223439) (lf 1044953869933281288) (lf 6510223439) (lf 6510223439)) (node (lf 3326223) (lf 8191210146121038413866) (lf 3326223) (lf 3326223)) (lf 1117015862219309152))) (node (node (node (lf 1630343) (lf 98967321215016) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 8265123246295321624660) (lf 12819226795) (lf 12819226795)) (node (lf 53332690034775) (lf 7453178241490100633620) (lf 53332690034775) (lf 53332690034775)) (lf 3342673)) (node (node (lf 1812127763) (lf 8633995055385167888428) (lf 1812127763) (lf 1812127763)) (node (lf 4362592303) (lf 909811794976522266) (lf 4362592303) (lf 4362592303)) (node (lf 61030076604459) (lf 6272640667264605274138) (lf 61030076604459) (lf 61030076604459)) (lf 3441021)) (node (node (lf 1279039888305586188) (lf 9150566944242804670516) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1477229060987322376) (lf 8191093033839028895752) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 8121147479) (lf 7453250307880231714852) (lf 8121147479) (lf 8121147479)) (lf 16107233392)) (node (node (lf 10846892702916925472774) (lf 15435874404) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5704933443) (lf 6125012663782550487052) (lf 5704933443) (lf 5704933443)) (node (lf 3326235) (lf 7674728344649111994430) (lf 3326235) (lf 3326235)) (lf 756690506016423964)))) (node (node (node (node (lf 286739) (lf 105563585773596) (lf 286739) (lf 286739)) (node (lf 15637749925) (lf 918839883811356736) (lf 15637749925) (lf 15637749925)) (node (lf 103367511432038939215151126) (lf 7231862344203410636812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260711) (lf 8781650082664010203198) (lf 3260711) (lf 3260711))) (node (node (lf 81000834017446539126980612) (lf 9150422822457658785832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864786797510852752) (lf 1117012562409111638) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 1585320401457250336) (lf 7969885233938512265236) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375457)) (node (node (lf 12147990677) (lf 1116987273641754668) (lf 12147990677) (lf 12147990677)) (node (lf 13624713411) (lf 7305541231908302716936) (lf 13624713411) (lf 13624713411)) (node (lf 7449960495) (lf 7674755346455666966554) (lf 7449960495) (lf 7449960495)) (lf 1008892084880637963)) (node (node (lf 14966579351) (lf 112163071557696) (lf 14966579351) (lf 14966579351)) (node (lf 44535388872717) (lf 7305766411889671651336) (lf 44535388872717) (lf 44535388872717)) (node (lf 210014103650366) (lf 7453250308979743342630) (lf 210014103650366) (lf 210014103650366)) (lf 981896874993221643))) (node (node (node (lf 7158066364012550996100) (lf 8855392004271011168284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167022243) (lf 8855392030659290234956) (lf 129205167022243) (lf 129205167022243)) (node (lf 136354476007636) (lf 8191120057635816423436) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178809) (lf 8781560015069509140550) (lf 3178809) (lf 3178809))) (node (node (lf 385055) (lf 1053934678895673384) (lf 385055) (lf 385055)) (node (lf 12148162724) (lf 8634085152666482901082) (lf 12148162724) (lf 12148162724)) (node (lf 1603345245797105700) (lf 6272640665065582018582) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3441003)) (node (node (lf 14563844233) (lf 7822338320538517733428) (lf 14563844233) (lf 14563844233)) (node (lf 116561924366530) (lf 8781325793804024987656) (lf 116561924366530) (lf 116561924366530)) (node (lf 24696987728) (lf 882809985133166624) (lf 24696987728) (lf 24696987728)) (lf 918828887084204043)) (node (node (lf 15235063971) (lf 131955086458956) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 8191246156226359771144) (lf 5436465223) (lf 5436465223)) (node (lf 3260681) (lf 8191264187117543702566) (lf 3260681) (lf 3260681)) (lf 131948912230411))) (node (node (node (lf 11074117765) (lf 1053928081826021404) (lf 11074117765) (lf 11074117765)) (node (lf 95119165653132) (lf 1080976068271964236) (lf 95119165653132) (lf 95119165653132)) (node (lf 1843419) (lf 7674737324360576057356) (lf 1843419) (lf 1843419)) (node (lf 3162439) (lf 1044957173836922968) (lf 3162439) (lf 3162439))) (node (node (lf 5435957261) (lf 112161729380396) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629402) (lf 9150666047623862812768) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076843046387410583718) (lf 1044946174291296278) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506547)) (node (node (lf 6862900449933387776138) (lf 981883680853770292) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 126457193447558) (lf 909801896485847048) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023635) (lf 1071967769371164704) (lf 2023635) (lf 2023635)) (lf 14227767307)) (node (node (lf 99517145063587) (lf 16643981398) (lf 99517145063587) (lf 99517145063587)) (node (lf 7584096337) (lf 666609712812425228) (lf 7584096337) (lf 7584096337)) (node (lf 3293461) (lf 1044942877098541098) (lf 3293461) (lf 3293461)) (lf 136347495727115))) (node (node (node (lf 11342585993) (lf 810740298614734888) (lf 11342585993) (lf 11342585993)) (node (lf 11745468585) (lf 8634085149367948017748) (lf 11745468585) (lf 11745468585)) (node (lf 6510338135) (lf 882786895388737556) (lf 6510338135) (lf 6510338135)) (lf 3473749)) (node (node (lf 12013707411) (lf 954857685714108460) (lf 12013707411) (lf 12013707411)) (node (lf 864796144299262110) (lf 855777395541000234) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1630361895557480490) (lf 7453232287984164061210) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359103)) (node (node (lf 86321998758028) (lf 1035926877187637300) (lf 86321998758028) (lf 86321998758028)) (node (lf 99739700883462732043010058) (lf 7231871349203642138632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130791) (lf 7969849213937586257956) (lf 16712130791) (lf 16712130791)) (lf 16644137080)) (node (node (lf 783718705347707014) (lf 128658296356966) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698569875) (lf 7453178237092054122508) (lf 14698569875) (lf 14698569875)) (node (lf 3473693) (lf 7453376422963449479230) (lf 3473693) (lf 3473693)) (lf 94568469331996)))) (node (node (node (node (lf 1138821) (lf 119857237147676) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1053947873035206720) (lf 1400875) (lf 1400875)) (node (lf 66526426882133) (lf 8191093036038052151308) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195179) (lf 1044943978355015748) (lf 3195179) (lf 3195179))) (node (node (lf 112711552835717) (lf 918826689671823400) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 1080987063388209238) (lf 1466419) (lf 1466419)) (node (lf 123709958062288) (lf 8781587009179482718228) (lf 123709958062288) (lf 123709958062288)) (lf 3514795)) (node (node (lf 99516339626117) (lf 112162266251316) (lf 99516339626117) (lf 99516339626117)) (node (lf 14161600707) (lf 8781280757807751200776) (lf 14161600707) (lf 14161600707)) (node (lf 132507192090855) (lf 8781559990880253329434) (lf 132507192090855) (lf 132507192090855)) (lf 1116978477548142603)) (node (node (lf 53328528777233) (lf 123158187999296) (lf 53328528777233) (lf 53328528777233)) (node (lf 1495237412451287052) (lf 8191210127429340741640) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3219847) (lf 7453340380972290916390) (lf 3219847) (lf 3219847)) (lf 1117004867103031372))) (node (node (node (lf 2483101701) (lf 1053928081825906716) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 1053954470104973388) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033349713947) (lf 7453340366678639755276) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359035) (lf 8781587036667273412678) (lf 3359035) (lf 3359035))) (node (node (lf 1187975) (lf 981877084455125032) (lf 1187975) (lf 1187975)) (node (lf 4362510377) (lf 1053962166686482522) (lf 4362510377) (lf 4362510377)) (node (lf 61029808136231) (lf 8781397859094644441110) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 14496727176) (lf 8486421107193269551156) (lf 14496727176) (lf 14496727176)) (node (lf 954875284410613892) (lf 6272586614173472079880) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175145169) (lf 127556100014112) (lf 16175145169) (lf 16175145169)) (lf 864790088797028363)) (node (node (lf 12013887651) (lf 123159530176596) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 8191264170624869285896) (lf 6375989323) (lf 6375989323)) (node (lf 3244301) (lf 8191291208715307974694) (lf 3244301) (lf 3244301)) (lf 1035947767908483083))) (node (node (node (lf 13221798021) (lf 8855473069064303984668) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 9150639015030982262860) (lf 4228243495) (lf 4228243495)) (node (lf 1843413) (lf 8191264172823892541452) (lf 1843413) (lf 1843413)) (lf 3457353)) (node (node (lf 9731940489) (lf 123156845821996) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 1117021358502264932) (lf 105015911276699) (lf 105015911276699)) (node (lf 132506789404841) (lf 747682203089240090) (lf 132506789404841) (lf 132506789404841)) (lf 3424633)) (node (node (lf 1286173) (lf 1053941275965440052) (lf 1286173) (lf 1286173)) (node (lf 5973352519) (lf 1071931485487104008) (lf 5973352519) (lf 5973352519)) (node (lf 1728691) (lf 6272640672762163413028) (lf 1728691) (lf 1728691)) (lf 14630469643)) (node (node (lf 99517145063557) (lf 128657491050586) (lf 99517145063557) (lf 99517145063557)) (node (lf 131956429430988) (lf 6051207673089068548108) (lf 131956429430988) (lf 131956429430988)) (node (lf 3277079) (lf 7674755355251759988778) (lf 3277079) (lf 3277079)) (lf 6346436651858344083484))) (node (node (node (lf 221195) (lf 105564391079976) (lf 221195) (lf 221195)) (node (lf 16174669993) (lf 1053958868151599188) (lf 16174669993) (lf 16174669993)) (node (lf 15034212570) (lf 999880487445200916) (lf 15034212570) (lf 15034212570)) (lf 3408215)) (node (node (lf 14161207443) (lf 9150539918246993887276) (lf 14161207443) (lf 14161207443)) (node (lf 105565935485086) (lf 936853183950094398) (lf 105565935485086) (lf 105565935485086)) (node (lf 130857656139978) (lf 7453250302382673575962) (lf 130857656139978) (lf 130857656139978)) (lf 3473791)) (node (node (lf 4228128799) (lf 8634112153373526245428) (lf 4228128799) (lf 4228128799)) (node (lf 120410282221763) (lf 7969741112153366380552) (lf 120410282221763) (lf 120410282221763)) (node (lf 136905775456473) (lf 8781532974780047196196) (lf 136905775456473) (lf 136905775456473)) (lf 102261292744715)) (node (node (lf 1035923583015338118) (lf 136355146301546) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12544308436063486623812) (lf 8781343810401557757964) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211553) (lf 1044943977952362558) (lf 3211553) (lf 3211553)) (lf 8486276978811053899804)))) (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 8634085138372831739968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510288981) (lf 7674593209172499939340) (lf 6510288981) (lf 6510288981)) (node (lf 3375405) (lf 1044949475913236548) (lf 3375405) (lf 3375405))) (node (node (lf 7527046280383705464964) (lf 8043735271623384268840) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 131948912345174) (lf 12148170899) (lf 12148170899)) (node (lf 7181492323) (lf 6125012669280108625942) (lf 7181492323) (lf 7181492323)) (lf 3457381)) (node (node (lf 1252017190627065862) (lf 123157382692916) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 8338874188302428700867) (lf 6051207670890045292552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131957436268774) (lf 936838887815544864) (lf 131957436268774) (lf 131957436268774)) (lf 92368037134376)) (node (node (lf 10625756967207516225552) (lf 136352327729216) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13758980293) (lf 7674728314962298044424) (lf 13758980293) (lf 13758980293)) (node (lf 3318163) (lf 7453367402570055188518) (lf 3318163) (lf 3318163)) (lf 1035944469373550603))) (node (node (node (lf 4630618117) (lf 8486484144393913319452) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 8634058123372137234508) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1558295504352788506) (lf 1044939576550342668) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522875) (lf 8781650087062056714310) (lf 3522875) (lf 3522875))) (node (node (lf 1433739) (lf 9150593959243499175976) (lf 1433739) (lf 1433739)) (node (lf 171528109326376) (lf 9150639022727563657306) (lf 171528109326376) (lf 171528109326376)) (node (lf 131407277777095) (lf 8191210135125922136086) (lf 131407277777095) (lf 131407277777095)) (lf 3457393)) (node (node (lf 50031738740763) (lf 954862082821095476) (lf 50031738740763) (lf 50031738740763)) (node (lf 6912860231) (lf 7969687068957837836296) (lf 6912860231) (lf 6912860231)) (node (lf 974947) (lf 972885277557686304) (lf 974947) (lf 974947)) (lf 98962757812235)) (node (node (lf 55528357437477) (lf 131955623329876) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 8191291192222633558024) (lf 7449862223) (lf 7449862223)) (node (lf 3211535) (lf 7231979454286396899370) (lf 3211535) (lf 3211535)) (lf 123152013983755))) (node (node (node (lf 581639) (lf 9150666010240467468316) (lf 581639) (lf 581639)) (node (lf 1433767) (lf 116554944135252) (lf 1433767) (lf 1433767)) (node (lf 1745053) (lf 1044949472155140108) (lf 1745053) (lf 1745053)) (lf 3342667)) (node (node (lf 14026940553) (lf 7822338316140471222316) (lf 14026940553) (lf 14026940553)) (node (lf 104466155389082) (lf 9150666053121420951658) (lf 104466155389082) (lf 104466155389082)) (node (lf 131957033582760) (lf 909811792090497050) (lf 131957033582760) (lf 131957033582760)) (lf 3219847)) (node (node (lf 18143888187405) (lf 981883681524891700) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436383241) (lf 7305649318299359805448) (lf 5436383241) (lf 5436383241)) (node (lf 958549) (lf 7969741127546529169444) (lf 958549) (lf 958549)) (lf 1106020)) (node (node (lf 774711505958748292) (lf 126458870415456) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 131956429430928) (lf 7674521151578461880332) (lf 131956429430928) (lf 131956429430928)) (node (lf 3195163) (lf 8781559999676346351658) (lf 3195163) (lf 3195163)) (lf 7822176177757792567324))) (node (node (node (lf 1269899) (lf 119858042454056) (lf 1269899) (lf 1269899)) (node (lf 16174653609) (lf 8855473099850629562452) (lf 16174653609) (lf 16174653609)) (node (lf 14967062686) (lf 7453232284685629177876) (lf 14967062686) (lf 14967062686)) (lf 3359067)) (node (node (lf 46732801187861) (lf 8265123224305089069100) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926223028256) (lf 999913474338046032) (lf 175926223028256) (lf 175926223028256)) (node (lf 1071985919098699946) (lf 7453340374375221149722) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 810733698323546123)) (node (node (lf 6375596059) (lf 105565599039546) (lf 6375596059) (lf 6375596059)) (node (lf 981896882577490058) (lf 7231889363602151653384) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136905708339416) (lf 8781541981979301953572) (lf 136905708339416) (lf 136905708339416)) (lf 981890277923356683)) (node (node (lf 2751782921) (lf 954865382295502906) (lf 2751782921) (lf 2751782921)) (node (lf 119311307415701) (lf 855760899175350284) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178789) (lf 1044946176975650878) (lf 3178789) (lf 3178789)) (lf 7527082315773431414812))))) (node (node (node (node (node (lf 548871) (lf 8486313007608072929308) (lf 548871) (lf 548871)) (node (lf 11342766217) (lf 7822338327135587500096) (lf 11342766217) (lf 11342766217)) (node (lf 48934106488855) (lf 127552744325132) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162407) (lf 1044953873557159998) (lf 3162407) (lf 3162407))) (node (node (lf 42334217805837) (lf 131952670539816) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174817449) (lf 1035947767908483158) (lf 16174817449) (lf 16174817449)) (node (lf 53332287299617) (lf 8191237155624174780436) (lf 53332287299617) (lf 53332287299617)) (lf 3539291)) (node (node (lf 12147925139) (lf 9150593961442522431532) (lf 12147925139) (lf 12147925139)) (node (lf 6644359235) (lf 6051162634893771505672) (lf 6644359235) (lf 6644359235)) (node (lf 7584211023) (lf 1044942876024799258) (lf 7584211023) (lf 7584211023)) (lf 954848888546885643)) (node (node (lf 12819095707) (lf 12483067962) (lf 12819095707) (lf 12819095707)) (node (lf 44535388921925) (lf 1044928581165465608) (lf 44535388921925) (lf 44535388921925)) (node (lf 210014640652382) (lf 8781587017975575740452) (lf 210014640652382) (lf 210014640652382)) (lf 1116998268757737483))) (node (node (node (lf 1335443) (lf 8633995046589074866204) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 954875277900152908) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101272277) (lf 7305676342096147333132) (lf 15101272277) (lf 15101272277)) (node (lf 3391797) (lf 7674755370644922777670) (lf 3391797) (lf 3391797))) (node (node (lf 647185) (lf 981877083784003624) (lf 647185) (lf 647185)) (node (lf 3557072917) (lf 1117024657037197398) (lf 3557072917) (lf 3557072917)) (node (lf 15772442819) (lf 855766396733489174) (lf 15772442819) (lf 15772442819)) (lf 3457383)) (node (node (lf 10134659209) (lf 136351522422836) (lf 10134659209) (lf 10134659209)) (node (lf 6778626117) (lf 7453160220494521352200) (lf 6778626117) (lf 6778626117)) (node (lf 202317723713616) (lf 1071947978161569824) (lf 202317723713616) (lf 202317723713616)) (lf 1116985074618007563)) (node (node (lf 11208532131) (lf 13691027532) (lf 11208532131) (lf 11208532131)) (node (lf 13758931085) (lf 7453376393276635529224) (lf 13758931085) (lf 13758931085)) (node (lf 3178761) (lf 1044943976341749798) (lf 3178761) (lf 3178761)) (lf 123151745466379))) (node (node (node (lf 11074084997) (lf 8634085118581622439964) (lf 11074084997) (lf 11074084997)) (node (lf 11611234469) (lf 9150593979034708475980) (lf 11611234469) (lf 11611234469)) (node (lf 122610245066907) (lf 1044942875085275148) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522881) (lf 1044953874765119568) (lf 3522881) (lf 3522881))) (node (node (lf 1187857) (lf 7822230229749414133804) (lf 1187857) (lf 1187857)) (node (lf 34638576050203) (lf 8634112177562782056544) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076870068535266394310) (lf 1044943975268007958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391859)) (node (node (lf 102814874558611) (lf 8634031088580233429044) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356253318) (lf 747672307484590088) (lf 13356253318) (lf 13356253318)) (node (lf 679987) (lf 127556636950560) (lf 679987) (lf 679987)) (lf 12885426187)) (node (node (lf 88255274378863047984037892) (lf 15435874390) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6510223437) (lf 1044957168468213768) (lf 6510223437) (lf 6510223437)) (node (lf 3178773) (lf 1044939578563608618) (lf 3178773) (lf 3178773)) (lf 126450683117579))) (node (node (node (lf 1122313) (lf 7527082322370501181480) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 981901273710936148) (lf 16040452267) (lf 16040452267)) (node (lf 53332690034767) (lf 738671705165398036) (lf 53332690034767) (lf 53332690034767)) (lf 3375445)) (node (node (lf 5570256915) (lf 9150503889449974857772) (lf 5570256915) (lf 5570256915)) (node (lf 11732417495893935505438) (lf 936833392740794394) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1630363545429098570) (lf 7010510430214329516058) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473789)) (node (node (lf 10537361557) (lf 1008905279289163828) (lf 10537361557) (lf 10537361557)) (node (lf 1477229061658411016) (lf 1044925282630533128) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 974951) (lf 7231979450987862016036) (lf 974951) (lf 974951)) (lf 16107044875)) (node (node (lf 88859811084653856798556166) (lf 15704342628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107619411) (lf 6272586616372495335436) (lf 6107619411) (lf 6107619411)) (node (lf 3375389) (lf 7969876249829001691198) (lf 3375389) (lf 3375389)) (lf 8633832917002489233436)))) (node (node (node (node (lf 548899) (lf 112160655638556) (lf 548899) (lf 548899)) (node (lf 128104447385737) (lf 954868680830386240) (lf 128104447385737) (lf 128104447385737)) (node (lf 1777753) (lf 7305649320498383061004) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 1071984267414585406) (lf 3309863) (lf 3309863))) (node (node (lf 81000834017453136398098442) (lf 9150449844055423057960) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1080959579624636560) (lf 123152013983830) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1585320401054597152) (lf 7674755343157132083220) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408225)) (node (node (lf 12147925125) (lf 8855473077860397006892) (lf 12147925125) (lf 12147925125)) (node (lf 14161584323) (lf 7453115184498247565320) (lf 14161584323) (lf 14161584323)) (node (lf 7449927759) (lf 7969903251635556663322) (lf 7449927759) (lf 7449927759)) (lf 85768618082315)) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (node (lf 1495239061920104516) (lf 7453340364479616499720) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3162371) (lf 1044928583178731558) (lf 3162371) (lf 3162371)) (lf 1008918473160097803))) (node (node (node (lf 1089541) (lf 9150539909450900865052) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 9150539935839179931724) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1794139) (lf 8781415867995595816972) (lf 1794139) (lf 1794139)) (node (lf 3211577) (lf 7969930297422576746566) (lf 3211577) (lf 3211577))) (node (node (lf 647215) (lf 1080956277062549544) (lf 647215) (lf 647215)) (node (lf 12148162708) (lf 8855446081551400173658) (lf 12148162708) (lf 12148162708)) (node (lf 13134604253569890156580) (lf 7453232285785140805654) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457387)) (node (node (lf 10067542152) (lf 8043699249423435006004) (lf 10067542152) (lf 10067542152)) (node (lf 954875284410613892) (lf 693629111553441800) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192074449) (lf 909831583300042784) (lf 132507192074449) (lf 132507192074449)) (lf 981879282806915083)) (node (node (lf 11476983971) (lf 136353133035596) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 1044943974328483848) (lf 6376005711) (lf 6376005711)) (node (lf 3293449) (lf 1044946175365038118) (lf 3293449) (lf 3293449)) (lf 136347495612427))) (node (node (node (lf 13221601413) (lf 1080949679992897564) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 1117004865827799116) (lf 3154468903) (lf 3154468903)) (node (lf 1794261) (lf 8191246158425383026700) (lf 1794261) (lf 1794261)) (lf 3211591)) (node (node (lf 2214731785) (lf 116559775957036) (lf 2214731785) (lf 2214731785)) (node (lf 1414164371814563866) (lf 1053968763756265572) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9076870068535266164902) (lf 8781559988681230073878) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619)) (node (node (lf 8043492070650799079562) (lf 1008905279020646452) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5436399685) (lf 936823494652723208) (lf 5436399685) (lf 5436399685)) (node (lf 2023603) (lf 999913472794427424) (lf 2023603) (lf 2023603)) (lf 14228217940)) (node (node (lf 99517413499043) (lf 123159932829786) (lf 99517413499043) (lf 99517413499043)) (node (lf 6510223377) (lf 7010429357724455305228) (lf 6510223377) (lf 6510223377)) (node (lf 3162391) (lf 7453376411968333201450) (lf 3162391) (lf 3162391)) (lf 136348770959460))) (node (node (node (lf 756683911430455428) (lf 8486313014205142695976) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12953444525) (lf 8855446078252865290324) (lf 12953444525) (lf 12953444525)) (node (lf 53332690001951) (lf 891794094777696276) (lf 53332690001951) (lf 53332690001951)) (lf 3490133)) (node (node (lf 14161191059) (lf 8486457131592242069548) (lf 14161191059) (lf 14161191059)) (node (lf 105565935583406) (lf 909820591069544490) (lf 105565935583406) (lf 105565935583406)) (node (lf 131407411962059) (lf 7674593216869081333786) (lf 131407411962059) (lf 131407411962059)) (lf 3383707)) (node (node (lf 1302559) (lf 1053941275965554740) (lf 1302559) (lf 1302559)) (node (lf 99740291179273090748661770) (lf 7305658325498614562824) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16645021926) (lf 1044939578160955428) (lf 16645021926) (lf 16645021926)) (lf 918836583665713163)) (node (node (lf 8486285992611741450374) (lf 131956831289446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1744981) (lf 7674539165976971395084) (lf 1744981) (lf 1744981)) (node (lf 3490077) (lf 7674737351848366751806) (lf 3490077) (lf 3490077)) (lf 7822194192156302082076)))) (node (node (node (node (lf 1204357) (lf 123155772080156) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 981890278594658368) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510288983) (lf 6272640659568023879692) (lf 6510288983) (lf 6510288983)) (node (lf 3244331) (lf 1044946177378304068) (lf 3244331) (lf 3244331))) (node (node (lf 112711552966797) (lf 8486421100596199784488) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 1117015860944044118) (lf 3959857203) (lf 3959857203)) (node (lf 1859683) (lf 8781650059574266019860) (lf 1859683) (lf 1859683)) (lf 3375461)) (node (node (lf 117110136348821) (lf 116560312827956) (lf 117110136348821) (lf 117110136348821)) (node (lf 15235342531) (lf 7453151213295266594824) (lf 15235342531) (lf 15235342531)) (node (lf 132507192090799) (lf 1044949473094664218) (lf 132507192090799) (lf 132507192090799)) (lf 11275395112)) (node (node (lf 53330676293661) (lf 12885721152) (lf 53330676293661) (lf 53330676293661)) (node (lf 1495239061920055308) (lf 1044939576281907208) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3227907) (lf 7969849215037097885734) (lf 3227907) (lf 3227907)) (lf 116554004594699))) (node (node (node (lf 4630585349) (lf 1080949679992782876) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 1117004865827684428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1558297154224275530) (lf 7674701295563557027852) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391803) (lf 8191327255104513048646) (lf 3391803) (lf 3391803))) (node (node (lf 1302673) (lf 8634058103580927934504) (lf 1302673) (lf 1302673)) (node (lf 8120705077) (lf 1080983764853358682) (lf 8120705077) (lf 8120705077)) (node (lf 13208400242012121219142) (lf 7453250300183650320406) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375473)) (node (node (lf 1269787) (lf 8633995059783214399540) (lf 1269787) (lf 1269787)) (node (lf 116561924366468) (lf 7305604282303086018568) (lf 116561924366468) (lf 116561924366468)) (node (lf 132507124957392) (lf 891820483057057824) (lf 132507124957392) (lf 132507124957392)) (lf 918833285130780683)) (node (node (lf 15235113123) (lf 14227898452) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 1044946173351772168) (lf 7449731147) (lf 7449731147)) (node (lf 3260685) (lf 1044953871946547238) (lf 3260685) (lf 3260685)) (lf 1053962166686400523))) (node (node (node (lf 73735) (lf 9150620974244193681436) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 9150666036628746534988) (lf 7449468967) (lf 7449468967)) (node (lf 1843405) (lf 1044946173620207628) (lf 1843405) (lf 1843405)) (lf 3490121)) (node (node (lf 1187981) (lf 11543543852) (lf 1187981) (lf 1187981)) (node (lf 105015911211163) (lf 1117024657037197412) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904835915945) (lf 765696601867157530) (lf 136904835915945) (lf 136904835915945)) (lf 3449251)) (node (node (lf 18143888236565) (lf 1080962874132316212) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436399625) (lf 6125057697579801018376) (lf 5436399625) (lf 5436399625)) (node (lf 135255098540210) (lf 7305658340891777351716) (lf 135255098540210) (lf 135255098540210)) (lf 15033491552)) (node (node (lf 99517413499013) (lf 131956025983066) (lf 99517413499013) (lf 99517413499013)) (node (lf 123159329734800) (lf 6272568601973985820684) (lf 123159329734800) (lf 123159329734800)) (node (lf 3293463) (lf 7969903260431649685546) (lf 3293463) (lf 3293463)) (lf 6641584557038233780252))) (node (node (node (lf 352267) (lf 112161460944936) (lf 352267) (lf 352267)) (node (lf 16174817455) (lf 1080980466318475348) (lf 16174817455) (lf 16174817455)) (node (lf 123160269373598) (lf 7231862348601457147924) (lf 123160269373598) (lf 123160269373598)) (lf 3424599)) (node (node (lf 12013756563) (lf 1035922479141011500) (lf 12013756563) (lf 12013756563)) (node (lf 105015844126878) (lf 972881980969123902) (lf 105015844126878) (lf 105015844126878)) (node (lf 130857656139946) (lf 7674611231267590848538) (lf 130857656139946) (lf 130857656139946)) (lf 3506559)) (node (node (lf 6375612447) (lf 8855473082258443518004) (lf 6375612447) (lf 6375612447)) (node (lf 129206375243971) (lf 8191102041038283653128) (lf 129206375243971) (lf 129206375243971)) (node (lf 136905708339416) (lf 7453376408669798318116) (lf 136905708339416) (lf 136905708339416)) (lf 918839882200645643)) (node (node (lf 1384489) (lf 136355548954736) (lf 1384489) (lf 1384489)) (node (lf 12544308436063486623764) (lf 738667307118886924) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3244321) (lf 8781541996272953114686) (lf 3244321) (lf 3244321)) (lf 8633850931400998748188)))) (node (node (node (node (lf 1597575) (lf 136349911810076) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 1053947873035321408) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 66526963769429) (lf 7969741114352389636108) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391789) (lf 8191327254005001420868) (lf 3391789) (lf 3391789))) (node (node (lf 7527046286980775231620) (lf 8265096200508301541416) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824099) (lf 136347495727190) (lf 12550824099) (lf 12550824099)) (node (lf 6913024067) (lf 7010456384819777716246) (lf 6913024067) (lf 6913024067)) (lf 3506533)) (node (node (lf 10256777031044682629126) (lf 12080414772) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1613893) (lf 6124994647185017716744) (lf 1613893) (lf 1613893)) (node (lf 131957436268718) (lf 882796790993436704) (lf 131957436268718) (lf 131957436268718)) (lf 1008898684568207400)) (node (node (lf 1335331) (lf 116561923440716) (lf 1335331) (lf 1335331)) (node (lf 13758980237) (lf 7969876220142187741192) (lf 13758980237) (lf 13758980237)) (node (lf 3350935) (lf 7674728331454972461094) (lf 3350935) (lf 3350935)) (lf 1053958868151468043))) (node (node (node (lf 2483200005) (lf 8634058096983858167836) (lf 2483200005) (lf 2483200005)) (node (lf 164929764409380) (lf 9150566957436944203852) (lf 164929764409380) (lf 164929764409380)) (node (lf 12765570287405265141786) (lf 7305793435686459179020) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211583) (lf 1071984267951456326) (lf 3211583) (lf 3211583))) (node (node (lf 1302663) (lf 1080956277062664232) (lf 1302663) (lf 1302663)) (node (lf 171531867422760) (lf 1035951066443448416) (lf 171531867422760) (lf 171531867422760)) (node (lf 135805324288199) (lf 7305793441184017317910) (lf 135805324288199) (lf 135805324288199)) (lf 3482023)) (node (node (lf 85231410240267290920763402) (lf 8043735278220454035508) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6912925767) (lf 8191047997842755108872) (lf 6912925767) (lf 6912925767)) (node (lf 974931) (lf 999906875724562464) (lf 974931) (lf 974931)) (lf 1080962874132037643)) (node (node (lf 55528894308389) (lf 136353669906516) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712209) (lf 1044949471886704648) (lf 1712209) (lf 1712209)) (node (lf 3244303) (lf 7453340383171314171946) (lf 3244303) (lf 3244303)) (lf 1035951066443415563))) (node (node (node (lf 1122439) (lf 94569274638376) (lf 1122439) (lf 1122439)) (node (lf 1564847) (lf 1035944469373567060) (lf 1564847) (lf 1564847)) (node (lf 1679517) (lf 8781587004781436207116) (lf 1679517) (lf 1679517)) (lf 3440973)) (node (node (lf 1712273) (lf 918828887755554860) (lf 1712273) (lf 1712273)) (node (lf 102816283967642) (lf 855758703843328008) (lf 102816283967642) (lf 102816283967642)) (node (lf 136355549880488) (lf 936833390257373210) (lf 136355549880488) (lf 136355549880488)) (lf 3375485)) (node (node (lf 1279039888305635348) (lf 8486484157588052852788) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5973254153) (lf 7453223270889304653832) (lf 5973254153) (lf 5973254153)) (node (lf 958517) (lf 8191102056431446442020) (lf 958517) (lf 958517)) (lf 819211)) (node (node (lf 810740302977712260) (lf 128657893703776) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1728595) (lf 8191029985643268849676) (lf 1728595) (lf 1728595)) (node (lf 3244315) (lf 1044953872214982698) (lf 3244315) (lf 3244315)) (lf 756690505076899868))) (node (node (node (lf 1400971) (lf 123156577386536) (lf 1400971) (lf 1400971)) (node (lf 12953428113) (lf 8855491114249139077204) (lf 12953428113) (lf 12953428113)) (node (lf 1843297) (lf 7453250299084138692628) (lf 1843297) (lf 1843297)) (lf 3391835)) (node (node (lf 10182836931262867980292) (lf 8634058105779951190060) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1581246) (lf 127557308424272) (lf 1581246) (lf 1581246)) (node (lf 1957999) (lf 7969849208440028119066) (lf 1957999) (lf 1957999)) (lf 10469212171)) (node (node (lf 4228112407) (lf 116560715481146) (lf 4228112407) (lf 4228112407)) (node (lf 1053954476615417994) (lf 7305676339897124077576) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16712007896) (lf 7674755351953225105444) (lf 16712007896) (lf 16712007896)) (lf 1008911876090232843)) (node (node (lf 2751766537) (lf 8486457139288823463994) (lf 2751766537) (lf 2751766537)) (node (lf 14295802005) (lf 882782497342226444) (lf 14295802005) (lf 14295802005)) (node (lf 3195173) (lf 7969930293024530235454) (lf 3195173) (lf 3195173)) (lf 7822230220953321111580))))))
set_option maxRecDepth 524288 in
private def p23266 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c603f8230846701fc1194e6180fe398211ac07f046904960308124813701ec04d409980f6026207cc07d01f1053e03e814e829b01f40a6415180fa05421a5c065069515de2b685769ec30c4c1a34f0181ba3c022e9c6cf0ba53d7e13580c48ba705e402c85d28b7f16fc0354f5d80ea038c0ab813e8c7f129c01646218d7e188230ac6150dba18fc1734f5b824e05b27accf5902b2055c5e84f599806056c6384f2b80ee05ec1638f2b027d3d060cc85dd80ee17e42fa86b50dba18642ee8f409eaf05ec7888f559e5a0662798c1591a411fd603b80d50bee185c0cc821d02aa08e43fa4f1182f6016c798421f80ee01ec111821f034608e47888d58869b01941a64f2b8446178679585e08c1f05e43074f5380863b3a32ec6450cb9176e36d85da823b038408e4f518052005c199406f80be01ba73cc0471cf10cd601583349e9f069c0ee447d816e11f2731c0db040e018c7a78f228b8301fc7314435886a1b12058c5c101613d3e00c806e9e77016c79d480b90160b8c4064f4d81be0312783cf0701193d2e108806e9e93084429a84dc955b3cb40ce4a89955a11b45444edb849e3b6a327c64f0cb71b7432d4f4780fe096c062438181020e027a2c28301893d0e06b806304ba0312091c0e502453d06111800d027d138e27186c48ba7174c7984f3f80ae047a2ddc5bb01613b7676e81e68d8f1b8c363854890e70b8c4394f0380ae07ec01a806a9dd70be4149460f80ae3c0c344860f03ca00340018eea9e07015c2d785d71e05190635a86409e7b092c29a828e8b2b02c42ca819c9e7703940bc8077058e04fc79886519df6177a30dc6890c35178e0bd80750bc5190e32286508bc70b9c09f86430d12178a783cf07016116f62de80b09e73098429b4f3781ae0a322dfc5bf03313cd605b828c9e6716ac2da4f3181ca0472797c3e708ca10e2768c0631da1086e03b821a8c6f1bc437186369e5b3bec2fb4f2b8d6a1862794c18704d20bca766c05f008a3b322dcc61b0d1216e2793c0d704960a32792c07b01ae092c788459f8b3e1992791c25d03d93c8617082fe9da309747684f1f88721bc433fc6e30cfd3c7677d86168dab1b5c36a45c38b8602c278dc67b0d2a1bda334c6e30cd13c660c582f68c6b15a4236858a8b4b169431a4f1781aa1fd276bc0b701763b5a287c05b0b821834058850f03d1184e36d86128c171b3c30545bf8bee16ae36785aa8247016405885bf0245399637786348b671b742d946c58a92160473286c49e2b1bb42c546e18ab21b82789ce8109591b9637285809e23013404c4f0580ee016c0d28f05043a1824787c6dd0c293c3602d8f049e170c9c74146e18dc21bb62d286ec9e1305c40ac80b101163c1e2dd86db0b611fd603d8043013117163fa88070382212a2cfc0b10b3e1712782c1a503cd3be602c8ef89e0701ac000811c9e03011c73b4eff81ca3be277ec08101893be677c80b09df71b3c2e945bf8ba61b3c2df4ef98b823a1c08e45cf8db6173a2c8c0590b213b6603580b11db2169a77bc6b50bc13bd617c82ee9de705e408e46078db6181a778c6dd0bb9193636d864c9ddf17cc0cd4eed8332166605885959db217ca2c8c0e5016216ec2de85bf0b2216542cc85f30bba174c0cd814108ca047a2eac5d50d6a1832775c11d00d6173c36d85a68b931b742e441e380fe078a774c5671d290e0e04083829dcf016408e459d8b3a183a772c49b09ce3b8e2d286a89dc31bc4355c6e30d553b7e12f82f69dbb183c058859d0b85078e132823283b7076c00c81e282a701f40a94edb834a07920a9c0f102a53b6636d85ba9daf012c04c4ed5816e02e417b4ed380c609a4768c1a703d93b3e02f8ecc8d7b14a42d1c5a30d793b3606d806e9d97012473842f180fa054a177c2f101860bba0d9c1b10366155a736c4290af51b862b1858a8b4316843708e6c9d9315cc2ac8ebf0da5189e37186268b4b169436fc6df0b013b1e76084889d8b15ac19f840a9d5f063c23d448d8b02123475786e09d87122c760c68f1d7f168437085809d7b3ac42454ebb8ac615ca75cce7f00593ade0868eb585320aba759c4891d6319a4757c6e30d1d3ab61df85369d570a64754c113055d38d6282833f1c691b2636485489d4f17ac335c6d70cd53a962698ea38ada15e2750c6850d2a18ea74fc6670cfb1bbc33e46d18cfa1bbc368457789a615da74ec40b1d37199c339c6ef0ce518a636b86289d330a2c13b80c49d2f098c1184e958b0e149c37686ef0d6d3a4e2ae841307c20fd20d5c1ab03520b7a748c2db05be3a3e03f81a904ca08c2746c31306f93a2e0408313070511de0c684769d130d545d74e878d6a1752742c29905593a0e2ad84b11d03160434d86d70dc939fe0d581ad0aad0d1e03283469cfb15b42be4e7b87560f4a73cc05f01b6082c0374e7780be083c0374e75820e073c0164e7384c214821bec08106f90d26032830b069139c602f80dd00dd39be02f83489cdb15642c04e6b86d639a621b8e678b0219f4732c6ef0dbd398e13382329cc306bc1174e5f8da61a6637186989cbb08fc2c086210d7e1b9a72dc36b087939662628e589c1b1bbc37640f981f2053a6f9ce0d1be612d46cc4e59835e098c0fa4e5788ca0f9c21b4e55882e0f1c7274e538836108c4e145738ab215ca728c3c9079a291a727c33f06c5) (ReplayFast.packedGroup 6 0x4fc0a08465058a36b40c782ec864701840c580c48443071c2d3806b0002000c36441c7858e09442ed86131b5600341114139819e035c02b807502aa055c7928c7d1ab2012c0d180350132026c03582390b4e16a473a86130bfe094411081c71b2a0b1409d81390b1e0bbc13c845b08a20e9c44e83231b3936ae163817b027d02be6c680db015e36ac60d8ced1a4205c40ac80cb1dba365412f8eeb1f793c1e2da85b70b9617e407f82b503313bae06581f7007608ec79580891b5e094c2db8db10bf214c477581989dbb094416382fb1e813a267c4813e9b5702bc0fb8f528b9b0bac062421f89f6154c0d682af03bd02be6768d8d1a4202bc60d821f1f790c4601186fb021a077a10fc0cb02b200ec11d8f2b011217342da8c7d1df6049c18840af99da3634690821f1b2a010c05780a501a636a47ca86451ab2010c06d8c7d080b00fc7838600823f097c0c78f4c815f19146ac807b02e2036c02f80af023e094c6d885cd18fa049c0968caf1b56039479684048b9b068c071803f054e3ea42e385cd0bb618147ae82170389191602180db0bb33c94239c24b1db9047e057807b04be05c406d805f023e31f4093812d195e36ac0728f2d1d11047e0d1817101b6038c01f8fa90c02172c11c87f505f20a341088dae815f01ec12f817101b6017c0aa81571e2e3c9463e82391ab2049c09681a3195e36ac0728fb5015e094c6d8811f080b3e3c6d6411f81ca05c42028483023e17442ec8f0f0c8a088409d84729f6b087430b8efb023e1014744cfb70189178e290851f0bbf128427d421f84a20b1c17d821f183605640658f40843f0bec163825101b6087c2ef8c7d024e32bc07285e28bbf010c16380e31eba3a2436485df1ab2067c00185cb04163ed210fc2fb058e09440aa821f0c3219041734f4182e23d027d5c0391f553efe14985311b5d3ef673c8d589f77082c7934fb980f60312744c1a304a2038c01f86c91d1218027dbc18f1b593ed607f824b054607627d9c0e902493d7e0c580611ebd3ec60cd808b1f5f16cc2fa4fad808e01ba7d5c23b0c013ea601f82a701fd3e9e18783329f4b00c40ac85be9f470d840948dd69b971694165410380ea016c017804b009a013c0358c7f1aca372c2d480e303420a9c2e485ff0b26040c19181c89f43169c7cfc6071db53e760938f589f37169c3098f8784460b1417b4f7d9efa3b6a795c23b1e553c2601880c91e110d0e0d2805b00d6169c2e786070b76163c3598f0d06020d0c7c34f99871a022a7cbc48703353e5606c816b074a026a7c9c30b065d3cb6241840503363cb408f4f9184d61482328c46b08ce047c32881409f1f063c7af45b98b7202227c6cc111e02315a7c5c2231f130b141764f8789660d346254f85831604922f0c13f0bc2088a7c1c5a70c0e07927c0c6e30c2d352e68d8f011a953dfe7b98cc88c8f191c2c04f7d8c1a18cc15e4f7b9ee62f6a7bcc2391edd3dde7b98ca89eeb3a042574f739db617547794f7184d60bb27b7c21d0c2e3db630581e48a9319ec2a44f6b8b9e3bca7b4c0e502e216c42db85db0bf204fc0cc82c505f20bb27b3c67d08ce10da7b2c17102ae00cc2df4f4b874602721fec36106ae36ac6d083fd1e7f0c2c1994e75834600d473a4f2b8076068c784c0890b720872783c2391e0b3c5c76ec45f01393a2611c81551e2d0c467798cae861f0c4418785569ceb087430b85ab00d518060d182a7043a071430086168ddf1bb42c346eb82b61b72374c69309111b9e33186ca8dc7182c76d46dd81c61b222c8c17d0b211b6e0398f068daf016c76e450f84ae143a367c0cb1e111b360878e748d930944795411d82e6047235fc0651e951ad60328f4c8d6705cc79f46af849e3c12354c3611d1101ae02b806a895f156c257413f80ea04fa0f2c05b03c90236039808c844301dc110421d80ee08720a0c07502810226039808886df01e41b7434580ba0d120a1c075028507a602d81e883cf016c0f3411f80b2047a090c05902410db603c836c86e301e41b8408b80e6022a047c073011d0aa62af82a887f715741fd43f98aba0fe21fbc55d07ed088e03b822286e701e41b943f58aba0fd2258c55b096112ae2ad84aa895b156c25646a58dae1b2234dc6d70d4919de36b86768d2b1b5c34d461f8dc6187a2f4c6e30bd1165e36785968c631b3c31846018d9e18022e5c6cf0b9516ee36d85ba8b1f1b6c2c746598db61aca324c6db0cb1191e32486468c7b192431e462b8c9218aa312c6490c4917c632485f08d271a5434946858d2a1a1233dc6950cf519be34a866e8cc71a5433146578d2a195a2f7c6950bdd0c2635f83088d4f1afc357469d8d7e1a9a330c6bf0cc1195635f86548d171afc34e46898dde1aa2322c6450d15199632286648c0b1a2430246338d6a18ca2fcc6b50bf1164e36e85928bff1b742ff45818dd61602365c6e90b01192e37385808a931b342a4459b8d961522184c64b061100462cd80108b2f165c00845938b2600422c7c58f002116fe06780570b7d0b9e163817b04a20b9a76dc05b1db53bce07280591de53d760b88f5c9e47018c7914e9780fe3a5a73bc0551ced3d8e06e83dc813f01ec04f409d80f6027272cc0631cb107b603181ec86ff02041bf41f580c607d20f8c06303e107be03181ee83e7018c0f9423780fe08da117c07f045d)) (q (ReplayFast.packedGroup 6 0x14c429a821d17722ecc78783b10b790f0603b85f50be63c3c1e085ba88ef00445a6824f01622c9c0c5806104be3ee458781591e5603145af801508ee08345db449f83160bd2058c25f049e069403b805b02f23bcc7b985d11d0e07dc5db8f0f01620f0610e8239051e14c429a8bb907622eca073c0e70519004612f824f0022020c1e0849f1e56143c093859902e239e468d4599849e3cac73c81f7049e01dc02d8d1b18f6038c01c8d831e0e022411c828f051a14c429a82f91b0a35fc0cc83b10b31143e0c5825f0a1e164602f820b008e11dc062450f8316017c12f80c5024e05b437d82111b05127e0418f9c8783093c03b805b038e0f04795849f031e143c6548cab1996333473b8f011982332401e838d075e1b3a287ce7901ca093c03b8d1b1b023bcc2c886510b9e3bba24fc24f07823cac24f81f700be143c00a806e8a1f097c062449f9cf211ca23bc6fb062205b2239cf7319550f0604181591eb232a402283c087873bcc6304011802211cc1e184730316017c12f8f9d018a049c0b686fb0422315a239c18b00be097c7dc401180223dec1e1c1f91cf23042008c1c700220f0c2398645064111ce239807b00be097c1278077018a063c23b859101ca19440cd85d30bed11de0fc86451b0111ce32283e583f2346a1e1c24f034a055409c8f250472087430b8efb1de60c860fc8caa802301ec0e3805f04be093c0d2807700b600447b98ca9018a0c842e180b10c3617e41118199058a3bd2190c18f19960ef41d78ccf1efe14cc7b1845707b1004602181c704be093c0d2807700b6055409c809b002208e40c7821d1e1e16f47b98ccb075e0e947bf41c782e205e465440ff8b86186c7c540e784720872008c05f1f710006006824f034a01dc02d801101b6035c06f8b39171e2d34587813f17660b1c0ac85dd0bc2088c0e3819b00023c3c2d885bd0786022a008c00d049e069403b80e719fa2ce466e817501fe2fb40088ca106420bec0cc85f70bf2182c0f484b30a1e344c68a83418a6239ca190c15d0613049c63241018c66180a008c0ff17da33740ba8ae5049e069403b805b08e6319401c815d023a03842e885d71d0e00442d985c90b3a02c4045810103d20c841f2849f06820c24325447381fe2fb466e8175049e01dc02d80450286338c0968d0f05f6344c78086bf1a1a342424383ad0b29085e76d860d1d0e17e43198121033a10641604143849e069411d821d0c2e182c0cf8eda81ff33740ba824f034a010c07f82fb0fea182c10b847319c503fe12781a51e4a3c5c671823903f23dba073c00d049e069403b805b01fe04fc233847715c22e3c5a682c70d92177411180e7033618647878ef70b7a1b7c7b3814288ef093c79584771cf235a223bc1a50dd63cec30a44678106093c0d281591eb22d3469782c70446185c77d8f11024e32a207fc00d049e069403b805b01fe04fc2ed8b8f169a0b1c79d85dd04462c9c0cd86191e1e11fc77b85bd028610bc23384771769176e2ed8c351dba300a2edc00d1116010c2ed806e911706943648f3b01c6185630a81271dba31c230acedd1951176e1088dfc87833dcc0cfc1f700dd03fe006824f034a01dc02d80ff027e067c5c78b0f058e01ec11186171e1e3bec2de8f11164e0184062818d176a0ebc1de8bb3177214cc2f1419f849e06940cf81551e2e08e4021806f034a093c10e86170c1607dc76d421783f23b6a0eccef3197103fe0aa800d04c203fc5c78b0f058e3c9409c8b5f04da0b7427c81f9111503fe12781a501fe067e61a8f59058e088c30b8efb1e22049c5ed40ff82aa03fa09fc17b02e234ba09cc1551e2e02645a6804b02ae2c5a07fcf17008609b403740af858e05ec30a8222801b33b46c680af16e204e460d80ff04be3cc469083c1001a094c6d8813f01be36a41ae83571b5e36746d0830b097a0d3209fc2531b6205c4064803115d636542d385a90b5a176c2d985f90112066c11c8217052204fc0a186df0a66039c33e8da9090a10da006cced1b1a02bc5b88139183603fc69083c102e23cc412f80c91e56356400680b701be36a40648031033e0d741ab8c7d1b3a368407180550616076419885b1070a022a006cd8d19da02bc5b88139183603fc79880c91a4205c4018805700ea00342d385a90b5a16ec2d985f90116066c1c2847f07860f5c6d4400d878205c4798825f019200c402b807500d636540fb8db1051a08e47848089001a16c42db85db0b7617e40a083bd033610bc6d6847f031e11dc7b48cae878305c4798825f019200c402b807505f216fc0cc81f70bea17e40ff85b31de236bc6ac8089011608e41e080b104a6085c6d88f5d0a6231f4147819f01be36a21e0c385078236a406f853507b1365603581f71f7d0ff624c84ae83b3176c74440ff815e2dc409c8c1b019200c46c68ced1b2a0944163817b1b563cac0e382210bba35642d881f70112022c11c838501fe31f40cf8da901be34840cd847f07ad067e028835d07fa367207fc1c70b8e038c37580ff0202067c151832503b201546ce4dab99da04e47988c1a827302bc5b880d7027207fc6ac8f25009a11ca359c53507b904e606b807b015e2dc46768d8d1a42033c09c82211b2a097c35980350066356463e816b1e491ace06781710b7e01ac17c85a70b5a173c2ed85f903360c8c65780e50d66) (q (ReplayFast.packedGroup 6 0x101468d40af8086031c0378211027d00be108806e802300040068011005e03fc0e380af02072c3c0658b4c81ff00bc008800d034a000405280ff171e2d341638223043e186207fc04b018e02bc0cf8f73024e32e2057c1a5014a0b1c79d82230c3219040938217195100be00681a500020294233802f180630d40c980ae805f003400080a500220554792802f16be07e407f402f814a031c09c8239034a087430b860b08ce0554093802f1db5004600681a50002028405280c70022040c0ec8221190234bc07180d31bf239e46b481f90086069402d803f0c023ea411c85c7013a181c2c783a31e1a0c046f184b31cde0c0c6f64221834a0b1c364822301c61864638821f8c82085e17d82e683b3050c07186c9038f30d40658d2e828731c40658bd082072e3c36e8b16802305540088f591e4a040c0ab83e4820707e463d402f834a040c01781a51e4a3c5c11c821d0c2e3bec0ec8f11064100be61a802f17b5040e0d28b8f164e00be1638f111e3a088a008c1a5005e004207fc1a5171e00be1638f810445009658b81571699004664081571a5d0006006800115de004401781fd0286040c614803100d616a42d98089004a06e472e402580020034008802f01fe31fc67a81fd020630a4018806b0b4e173c7798cb7028616a42d980890472019c69581711f4a0be401280df1f463752012c5a70cb2097c0e38291051a0094292821309aa14c429a834d1bba37546e78257076212d4289410381fe31fc0b58102838f169c2e78ef3064632da0a1ccf502aa040c1848c28820703fc63f81fd19ea035c0818f250132026c6b28239034200d478185a70b52173c2ff8ef3038a32dc15180e908b6046207fccf503fa00cc03585a70b9e3bcc65b818b04be34ac7b282f905e900be008800119ea2bbc0068dbf04aa05ec0fe802f01fe30a4018806b0b5216cc1848e5d011103fe12a81fd005e359479281551a560bec2df819900063db42fb402f83423e0c7814011800200345c0802f01fe097c5c080db00be33d410b8c29028608841468309049a011c10f8127025a0c4469581c7196e375c0728ef31e5a173c6ec85f3023e004210fc04719ea30a4184821f02da1f9a184c1591a55088667a8c2904be036c17c8d2b02e205640cc85f70b963bec7798cb70316049c2c88c7f01ce359210bc2171ea62e0210bcb81028708446ed402f80022e04006802f01ff07e40a1402f800236fc5c08cf5001a03fc614802f1aca082c10b8001001a33d46df802f1aca082c61482f91a5605647ab8cb7024e05b43ec42179a56056417d8f570fb63d6c65b40ff970236fc67a82ff01fe00bc7dd8d64805f00bc17d8d2a81ff2e0407f81439cf2359207fcb810086095406d81a103ca182430685c91d0e3c4465b806f024e09b463f813901cf038c7d4402f84aa06840f2860d1d0e18cc78882bd196e0a9c0938c7e80233e5c6ea4001801a0004008802f01fe07f40178f9f0b4e3c0c0358ce300663c940b58c64805f07f4017817102de097c12781a501ce300c0188f9b00d5039e01780d700f6097c19181c6805f07f401740b187623162017c02f04be039c05b81a5049e02c47c340e7834a093c058821d04460b1412f8f19049e08e47bd814301ce3e9423982f9051a083409fcf731999039e1278077006a08ec5ed8c0301ca0d0a017c1fd04be01ec06b824f005e169c19181a50c26087411c8223058a16b42fc85cf028604fc07383c2827f097c06b804b013205540cc82f9027e0bb20a1c60f195104fe0b58ed6805f07f478180d704be01ac01785d900f60c8c239401180020044006813f01ff07f407f8bec827f33f409f817519b904fe67e8cdd03fa035c12781a505f63b6c304860d0b3a3c3c2fc85af043a0664035823902aa00bc04c40118002003400880d701be04fc6fc81fd1ee6039c1b08cb9190204a46fd413f827e093c0d282c7044607f40584011800200340fe813f001a000412781a5002202c411182c7028502c6127807700b6185c78785ab0c1616f40358f0d006e00c419e84b318820d246254011801a000412782170162039c0088c8081cf00cc0734217849e069403b805b058e088411181550c2e3c3c79285ab0c1616f4781806b1e1a00dc19e84b31ae20d246bb4143986a03fe01880e79f4201aa058c239049639d46b44011809605ac04c4001801a00040088b3901ce02c407f8ca08243097c17a40ff81b6062c02f825f049e031403d8bed01fe338c105812718ca337403d8bed02da057437d40ff9f560c22058c0b101cf07e473c8ce2816302c40b98cdc8163036c02f825f049e069403b805b0162039c66e8edb0c1218342ce8f0f1d0e17e42e1821d0242066c11c846b051a3444105818f19c6031411d807b17d9039e17c8cdd03321b8c2fb40b181b6097c12781a502aa02c45f680ff19ba057463280451db6050c3048ce31e1e082c07340ff82aa02c45f682f919ba05746328217025a343a058c24f034a3de478b401184be093c0d2807700b6004405b80db01ae037c5878b4d176605640b880b1176e03fc1d883ad17722e9c25e83408163036c06f8bb3169a093c03b805b05f20a2c0cc85f30b762edc1d883ad17722e9c25e8e728023097c12781a500ee016c00880b1164e01840c58b4d02e211dc0fb8bb71f722c3c0ac83c103320be414682930472) (ReplayFast.packedGroup 6 0xc6c1bf4bfd8d4e1a0a5e8c329179f126c2554bb9864e12aa5dac469176a150c29f84e71dc2161a5dac4690bea2c5a5d3c41d06520f921f8c54307e212ba5c7c6b90a592e0624c84ab071e2d36331869e9673021c593c64b0cc20e5a58bc469086d177e040807f0bbd2bbe34a86ba95d73a042ea4ae589363c4a570c55505592246040807f0a9613ea445c1bd09611fd61958e828fcf05c47d247db87963b1a3e3c0bb010201f42a6847b08951efe1c885d28f6b10ac2bd47a9817a02ec17b82fe8f3b150c15980fb07f11e4e19584aa8df706e474146f38cde0fd2376c4ff0b111bae19483f48dc716042f881628dbb0f8c1fb46718c5619c236ac03100d51b4e35386388d9f192c364c68b09551afe0de85d48bc7178c27c46b58dda1622357c64b0b4614aa32fc49b095918fe0e8824c8c37186c31f465987c619462348e6a8c37186c635815b17f918fe31f8cd88c9f11a421c464999fe34c40ac8c388c8b008405d81248c870bb4372464187220fd231fcc6302ba2fa230dc15702b22f3a0f7c263035e07ba30cc25d034e08040f7461791420c9c44846158a7a150c20546138432372a0dac1b5036e155a308c68f0915183e23d80b707b50dce1d98305068a193c1b9460d99da0e2c674460b83f606840e24609821e0aca301c6030902121c69f46039c3e121469e45b181ae092404e43718ace1622111c25b048e06a4117413d86523a0a09cc49b095d003e0078c5f076e314a058c43306d9003e1d580b0800f0edc2728253019a0e2404585b10c2619241b78371000e003c09c813d0445022679980888437068c11d821a8c0302e428f40f1830a03c409245f985c2085416c45f58d0a1bdc34186a70a06139c2f9c53d0b0d178606b809c8bbb10ac2bf45db87963a522ecc46d1d89175e79085c68bab126425645d387c210441fb45c787c2171a2e8c3e1082211b475e83f68b9711b431a848b0b931a4c37b45c7882218d41fb866b0de5170e08682ae8b57153c75445a18a9e0aba2cec0eb0299166628185888b2f156c36545938d4e0c5a2c8c26505e911ce189834c843f01d403c80730b221efc10f879d08b6113c3c984730f69164622a821f0f39163e2ae833787220fea196c32d00360cda2c1c39b07a9144e1e6850f8c9613062d1852c88ef036404e43918cde1b2a10fc3910f7e087c22b86810f2619ac19284c0872301d403c807308ee04fc3da84510f260f1c19283910cbe19ac260ce930f5111de03c80730d06198423b87b508a21e4c1e38325072111de340866b083a0f8c1fa83290f8d11ce1e383090d0619841c944678cc20e52223c5a108631b4c75d440585320b7a1f2c6690d3212ac2a183f487870cac1ca43c188e210fa1d1c2e3059d0d0e14c82b086831b7c34484ea867b192c19dc6a709d90c8611582de862f140c27543158cd211b4188c68f09110c26234843a860f04fc181c3e30d020bb633583f685cf17c42c042d184e23d12164c0fd02c5088603c807307920e4a10fc07500f2113422a87b5027e1e7210ec22b09ed085e11582d883b308ac0e3c29905b1069614b82d0833f06a4118419b80f201dc0a141938daa1ab20c1c3cb0725060603a8073032e05820a1c49b09d904fe1f1843c827301e41db85ba823f06647d780888207115c1c040ff820605e407f41038206327c0c08d00820705fc0bd8183194503fe0be817b1979039e2e785b081c7128427a40c78086026a057c18501e20532053c44701f1028e0448faf033500be06d8049005d0286254863e809f013c1d783b91c4d013e72083ad1c51004626084c30aad003618b83150aad00060008011001a2e040678d2a801b004400080a5001a34ac02780d31baa032c61480431f29013e6958cf518fe39e40ab8d6501ce171c303802583f206840f2401180020044067802519b900fe2ea8ee6804b000400880c9019e0094601403383fa3b6a012c00100220344067802500963e546a4402580020044006802503fa097c03d80d1019e069405080a5018e016c6388d4901c600cc7bb818b1ebe1ad46a68d43096a3c3435786090472164c1818d39009e3d2a012c0010022033c00681a50142028c052805b1a5e31c416380e30066088c2f0861702aa182c2cb8f250602346c0fd8f0d067612cc1a68d42802300040088b39004a010c01f8cdd01a63e54686403f8086047c3228ce318ca00fc05280c70c0208e40c9402597da032c66e401180020034008802501fe040c0578127014d03fe01280ff00962d340698f95176503fe025811f024e03fa08fc0c7033d03fe0258f7701a63e547bf4025804a040c12f80a5018e3d640a180af014e062c2c880ff019630440738f9f0b8d03fe6018fab1a3502be05780ff019607e47c640ff83f2352a057c0af0196034c62940af980603346a440a79ef6032c7bb402584be069405380a3014a031c03d80af15c22c5c0718025169a178406982c9176603fc7b98b2700c2062c7af811f0d6a2ee45da8ba7096a3c3430486111de2190c0a084710862160c1a283070d8903fe0fb81f916be3cf45db40af818e010c0cf80c7014a01ec12f81a5015e062c07f80d3027e3d7c35a81930472087435786191dee071c17682c51eba04e20e3c04304f201ba0c9c0431e0904fe02180a5018e323c32284051afd04e664884b5191503fe0218c710c8a)))) (q (q (ReplayFast.packedGroup 6 0x3a2c10a8369070a115c1cf8399003e03fc1148307044a25d40f78ac714da211c564850501fa32620f7ca1903de3534550846d10b2352c429485981fa065c63a4647848e084a183c56d098d08a61c18029003604641868487042a0da426b822512ea08a45638ac114da211c56483290a0a03f464442298abe144c0f742259b0a157c2c9855f170236746498ab715a2213c234850b01fa325a0f7cad314fe2aec42c864681ff007c1c1802900360464186831b090e08a41128e8b042a0da411c81df052631b405b81ef029e2a44169812501fe350c6c2855f060e36726c2cd3d0aba36126a1c383003600a408c830d1b7e248a639c50514f5216642c80fd14fd007e1c1801f04fe3d1c637c2eb05fd31b62b68f2309a12966234846d14b125d64bc897512c225a42828469079a392a635c3e3162d1ab61f18b17083e1ab2634c3f50816319e1a78488979b0f8c5e6813e97a72c5c5e6ce9f07e92a4617a82da8da311c454846ad8ac61b421f9c4510502040c13e86ad070600a400d8119061a36fc2af821506d236d45c082b511010c1e2af83071702276c1f982b50fc90fce07e819718d6319c6368bcd18ea31cc6378c69008203341d7805d1a850c1e2af8db10abe0fcc5c08821142e0c1c07e846918ea05645e94dbf94320ad444246ad842a0da469e8923042a1ab448f4db58abe2e044cb46d18da215ca655ccab142136c65c08a1a8d5b126c27686ad1b5b1a545e84cab9702283a183c55f01fa2e041838a16990f19f43464a199046287450f8a11143203f4323c4690652321a19dc49b06761a0a060ccab0265007600e80c1046d0bf632382fc9b2b365453c4dab867e12da6c2cb811b0a0d026d4c0fd0ba532561948e92954320d45518a93154203f428283cd192936861a384d095af2e046498ad69b3b2e046498a769b2b0adc5074d8d81fa190a6c2c50312e1360e2ac855d1295360628283708b272e043258593158535fe15b8a1a98c7065c6314d77856e29e26b8cd691702297620b8a5c9ad3105c5304d65835e098c11b4d4d94f6352c5304a21832e28826a5c3cd1c69350e12a86da9a7f0ca425745898c6e162269ec943128e34e62ad8b8189360cf2428c2b710a11b8e15b885a8c07157407e86e2890f099c28f43f3881e2e0424084870c060fcc63a4b819702386c2418d3a9a5f107c208895888633afc2184c939dc60c5a0c9cebb0936064c2764b8187e6324c2418c728147032c051474b8ace1d2a391c32717011c7e1df871e8e431c843914bb58a062ed2305c0350c15328e0668f9887830f9c1e0476180aa328a01cc0390ec1047602c811c814f06240534d2b84c63982690c1a91a25346e24e84ec9a2b150c21e41a580ea01dc0d24d1384b608c2688c49d0679343e2af864a848707041214d09865633f6373839499eb06fc2564ce38ad2161a66ec663064e0e5266ac4991771333e26b8ea2999b126c5dc4ccb8d7214a2664c25d03e533060d381f0997b154c2664cb985320b6a65bc2011da132ae7d981349953014408c4139865604e2595c0df09291c7e1ab8b2a8417082c06d82928d530b7c1238e908247048c5df86a91789048e38f8122811300c404447eb81ca056406587ea83cb068412a81e4818f03540634ca3841a091c650c1a903b9129606683b10db5047e252802c815b02b40528159047600ec08f4c9185be0bda645c1af1d2d0226064808900d51fce067806a8fd705cc17d8f551dcd1f5e253837709e91f563ea87d70fd606fc3f947d7837606f440247d58faa1f940e087d683cf12d40f34c7d869e2ef2638c3e307e9318e760848e9697032c08f4b2b9c2a0d74719476584ae093c6e9476182ba032c045475d96922d3c1a78b4a8b3f2ebc5d1834f177d0f4e2cf83d28e97141425b47239c2a0d7c71c472186a60d64710471f86b20d5c723471d896a318a38dc24f1e191c5e5d783511745133e0b9819c87172ecc1c58b10899734dc1ab8d3a824738cc1b08e38816b133c2a584ca80cb05cc66a406386f213d2030c1790245004e59580b500261364638875680270184214871700c210a459580b500ca018c02f801f00261d5c3a58751079a1d9426987610eba0ccc19f832919162e6238bcb2b00c2103c05a871f0e361c5c390871d0e4631ee19483e118fa3b12595c0b518f62caa647c4990955322e0fe8d9a8e2f135c269871698e30f343b24b2b80ca017c71d872586ae2f1a030c061016a019402f8c7b17860d5c71b4717879a1c92359c3e107e9018605a8c7b0ea20d84032806100be2f0c5958407175902d6638806500c2017c63d80b517862cac5d684070ea102d6638857b18e231ec2b6857f016a1c5c26c8c8f0ec102d605a806303fa1acc6da4c7b817e11ea638cc8b18f602fc031847b191e31c429a8db498e331ec64580bf08f6323c26c853500ca017c5de8e3103fa31c2647c4b3018202d4032806307ba14846da8e31096a392a645cc7b017e02d4032805f003e004c214847b19160f745de8e3106660d4c70d4c8b89a61d8263dc429081e3a8c63d87609903162c374c6e90ded31fe123828c98fb3a6c1fa4c7b8eae1d44632874a98e30cfc38e4311974e0c422a4c56b0a923b12632c3e11d8a1224339868c98c706840f3c25703cd3186186837c98bf05d417d8eec98af06cc0f640f581ea0492608c4ef1807) (q (ReplayFast.packedGroup 6 0x242c27f84e70a860fdc20785770449242e19b8ab315762afa47cc55d158a2a4455c48f182ca0e02477c29505bd23862ae87f70aba05941b486df0cfa25741f1843708e22542464c64b0c420912391c64b0dca1a2c31485b985521514256450d8e461a7a10dc32b0aba3b943258b810a1a1a2c3308139072a0e3c0e1821b019a16e2463c46d0b0d127624e850b1b552116751852282cb11440b2483588362982415c423086120a6349867b0cde15a41f0846d18d111262248556900f3444273880709fe134c29b46418aba19023ffc49b09a612b442286970d1234423f7c55d10690a26144827501890e4e3458bce83570efc27f853682cb114c0d5816507261ffc3f78829105620262af8ccc8ffb126c0e084ac872706ac0b2839311e228ac043894706d229d42af87ed99ba1b2a1c9c16503560e4a1cfc04d013d0e4e1b487ed0726157c32586a71a220e7c6668a791d4a29ca1cfc39f06d223b447a88ef1dca15b426984ff1806131a1c9c8c7125a250c4a580870ab63b9436584ff0a16198c4a2839309a63ab23f6c5590fda1fd64678ccd136d1fb62ac89288c231844372416588a606ac0b287fd0fea06ac0b2836908a61fb440788c910311fb622987ec8ffb20243fe8a1f100923362a7857891930cac2ae86cb0dca2e043318695072a08ec09c41658356059446480fd0aba0da447088cd135523962ae8d0891c31574472890b06561b2c33783f907c223e2464c55d06d22322466c0871489059667e8a1d035615741b486cb0cc6059446688e1010e28d2484c4d90af123862ae864b0d4e0da46888ccd149e3a9452448cd8aba192c3538369119a287c4868d111d4a2422466c64b0d4e0e7c1b488e111ce3b9468884ff11c6300c19b41658aba1b2c33185810be203f41b4844d088a0b7417088cd1a26269c4ed86e1010e0e4c24281649a271574666c1c115c923362ae88d7199a2332688c49d0a16139a67ec827123d33361958cab89361b3a550c0df051929163658663146b0c941ca4a1f8656126c2ae86ce909b1a5425548278aba1fde6d686e48feb1fdc413884d03821fd250ec1ab06fe00ac68949378aba2326464896f126e0cac0438cfc942b013404d41ab88a2114c0d5844505ba0b7c14f8a1504e20a0417a4a15816e0dfc00d809b1a2925ee4df897b122d24a6496864b0d1633344a148238d3e1a84315866f10460aa242dc2b7103d20d621084309047151c1fc47bf86561efa410c41f0aba10c23dfc4ab1cbe3aea391c66f07f51b8e2858ee48c231a545dc4341878e1c8a0d5c28103550cf67528934835724a42af821508a20e7c2298369035632ac19e8d39105629841a0844d1ae229b21a0c55f089a3674536433d8abe29d46888a73067a0d0424b84ff1aee0cde2698306835724a42af821508a2114c1b486e3089a06ac2078577066e34e4308832b0f7e211c20888348f7f157c07e8823083a2a4a308ca350822291219bc2251a222a6c2088ac0844b2afc2088a988357157c10a82251a720cdc07e81ab142a1efc50e4337906a36d441341ab9a72157c07e8337146a06ac5224225844a287c54d8ac1109a06ae0cb846d03561842112c2151032157c07e82248dc724a42af821508a2114c1b488211a721b8c210885b14aa2a9407e832b10470f8455046e39a72157c3718a151a7a208a371cd390abe1b8c07e82b714aa0cde1958336904324a42298369089a208269ec3e11b1925561f08642904320844aa4a1b958a104454f4955943e0adc56a48218abe085441080fd12aa284c3df8a1a92ab0adc4f54929842a114c1b48d3d089a24a2495c32b0d6524a62ae892912d220244958955032e10445fe49298aba2e04494896712a210446d84db587c20cac3204db1970220144b389511b3b065c5fec46d1d850e7e189837e8357157c75f401f803e1144140839f049a09c413e8bfd05ea061c1c181ab142d2ff616c829f17fa077a6c2c3e11509353627f8ee49a9711a478a4d4385b2061c0a74d15849a09f40ef4c998ada134264bc471086d324e2b484711e2932262368a8497fb006c1c14ad78ab2156c4b9401f88be007a565c0290705064e061819285e709940c382f2957b142c5594a178036077a4bdc2b7131d214615b8a168b270fec1fa82a707e11056238894e803f114400f84148a770ca41fc44b983f212e220ac25b03250fce1fc833b8cde1a7a181c26703250bb617685390a7613b45fe843c85db1b7c19e867d1a29064e11b802b0705007e00f83f308a20da410a84570325089619e82ed0dc9064e112855f067636742af859306061054428841f176a064c41d4851976a210220ac55f01fa2b5c19e86e5083e0bb62a182ec860732242af80fd15ae2e0420f8303156d0cee2af833b14da2a04218841914c10cee2af833b159610c420a8a928677157c19d841f08610cee5488abc844b2144112833b12ce25ac0c98415129d0cee19d897b083e064c5da895c92f72ed44b2433b92c625c419d8c6a90a325ec4b089690d5a251a410c55f170221444104c898abe2e044274c75826e0b6a639c19702c931b624c86ce95771074181c30318d52a861c883f89523399c6354a19852a0b6a4bacbfd18d521661e685268453159c2828586844b24fc4a48bb5128107be6398a7e81ff037c149401f88a20e0c014801b02320c3418d83f3090e) (ReplayFast.packedGroup 6 0x247200fc45d003d047e251811e822f0f9c3658c930d0a0b8463a8438803f108c4ef8117003e23c208bc45309ce045c21185630936156c218836b07c6107a1b5c36b11f910c62b1836b11d5045e21184310fde045c4b447ef8862114c21187ef12b6156c4a783e708e2116c73589308fdf045c218c5c3084625043f78423003e10c44b548df80560772428cf1b081910c608b84e68847211c21188470ab610c21b5c1c106d5211e22e84e68beb07340ea802c89cf007c42389ea89c717d427184e6908f211c00f88da908f211c75b801f13ea344c00f89268f7f140c3df4847803e23d475b894b10122a023ffc993056e246a3dfc55b0caf3afc665436b8ae6397c32f401f803e276c00f836b13bd16362b483e708e23c7c2c5436b803e156c229845f139e1b7c33e89a513860dac3ff44359e423c52188c41d06210cf632b869e82731044495401f88a6117c09c847513a23adc3f889a7067a157c4b7836b104e2bec00f8970867b211c4f3413988be114c2c68eb70272156c19e88471392156c36f867d1d7e1bc423485690c6a1efc72b8f2f0b0e0b846458435026e13fc24b849905b627cc4f6854f09a6132219ec55b08d226ac24d85f5086a237c2ad8ebf0de226ac1c98ccd067910d636f867d1d7e1bc42b486351e5e24bc21a433d867a2142497c2e1026e286209cceb708be114c46989a313aa156c325868b027211744d94139827207044a68411125d216619486408d1301447a7458d88be163434448038a7e10e22c6c55b0b1a200c4d547bf9e5e1efc31a468988a6117c2ad8689147a200e1e5850e8d13156c75f86b90a062162327cebf0d1e17ce20b848889cf11a42ae8ebf09ce1bc42f9458d8ab63afc36f86f10cfa1a24234849b0a061634401858689cf11a475f86df0de219f4344858d0c9e13a417084e6951711a42368a8a9567156c6554a9188da2702547c6f1148b156c75f4a3f8ad2246251cc6250d4128d6577852c86230f34188492f92ba25344978a1d865623e2505c55b15c928261958c71140f0cec258438f87920e3a233c4670d051a4e349848883571a3c37881aa92f30bec78a49479cce251a4bac67d0871259e20e8315862a3a4a360c325078e10747598c70835715a423681aa8d271a4c360459185be164416d49659d7e1bc42c64961864a3a4a477c21511dd251e1f184388c9f0f8c327493790ca0aec4894929925225ac20e894a9253108c2108940921720ac482c2b7057221d247cc3e10c8123c647c841d084623c2480ce471aa6121472648ff90760b6247cc8ff084223e247fca5b083629c247cc413152d23c620b8a6288771224643843a83d7133426381eb0a3d045e08b82ae91c311b4234894c886f0dac21b48519272258c4bc884786d617d2422c25b01ae0a3a421c0f1025d20fe03e807f05b920ee14f82a1005920ae44482b51339209e1b58bb49043016477f48078ada39b2401c53f05c213a421c84e7842a139a400c47119c51b8e4f182b7132917d636f867d0c961a9c2348309162e04dc2a1853f09da3c5410a86e2886f0f9c23885f5086d1ffe1f38c968ffb135c2bc47f789ae39f23fac3e317a51fc62348c888fab012c06b8098828711c42348a96803f050c00f83808f7f04dc371c2e105b9007e22d801e866f11c454741658aa60b620a1c44f003f050c4dd801f0fee1efa00fc143003e05944a1855b1d160da41c1831b0dc6353419b46e38286250c4a2855b06d21b8a00fc01f0faa0a043dfc1430f7d1f5647881431b06252c22b882b12811efe2af87f4803f1fc40a187bf0faa007c22b8a070936157c308401f8faa05943df87ff0702157c0a1864b003e1a2c3fe88f48fff0adc3df47f182861efc0b287f10286263a3f8c55f06d20adc5348a710d961a1472b8a628fab050c6ca87bf8286245a379cd111dc20e4a375c3e10652086a362c6f30d3d1ab61f183e115191a5e0b4824c844b0704741414382ca040c0b28143044a0da434b845f07011a5e2ae8847152220fa0d5c5870356122232cc32b0c81151e20e86ea8287050c11281650fee040c1c0845f07320da4356849b0d8a151c29b8f391089151e24d855d09b21f543ff84ad0d2e151c32c46c5900620044ba88068d5b15744218a91107519461f1855d0ca119663f88ccd1075050e0a1845711e1107e36586c50cde0a941fb43938a16159c2c341438aba05941b4814307261fbc47c841f1cce31ac4f1441f8aba33344804393924e209c1b4895d0d5a259a10dc3930cda0fd20a1c281044a05940a1801f04720b141b4841f0cb22b1410d8a468cb308e42ae86591522086c51f46598aba2ae432c8a4e883f08e4162841f0f7e0f8c6bf82b711c2282a3dfca3904362aa220fc55d083e2a44428849b056e1efc504414382ca007c1b4882112e624ec4b2896b07c634bc0a148219042259c498895b07c62386210814386560fd4336868b0cc21a9c09c8395028606e404182150499151e33e8c6a844b055411281650fee23841c1802b0052006c0f0811907060c3407e8e8b06d2040c4f388ff0aba07043728c7918ee18a433582a90a8e0d441fb48ff81fa23fc55d890491c315741b48961126e1b7c33e8c6b08ae25a23fbc165003e0e02273c13705b908963f788f111c2059422b80fd0aba1fdc2ae8e8b06d223e41c1831b0dca1b7c33586891a22))) (q (ReplayFast.packedGroup 6 0x15b42bd4add95de38ba0afc0fd02bd2b6e492899b056e27da56ccad915b6142c56e4ad98a06141456c48c9810e232273bc4fb09ea099c29049478a0a251a73ac18705e9138e27182ac91d312643c94627883a105c47445b983821a6431385b88b27107419485929cdf125c29e86ed09ed399e194858e9cc3034c77c4e5f85c618d2516c329064e28b2725c1730b7d225620b84651d8d185e5ce838917350ee61dc86171129390e018803b007a2d6a672c00d068d185e192861699c3014c7d343b98652185a1c1c45107060ea21a2c3b908120d125f2cbe519ca08ec67040b1876a02c26a4ce471c420d745e24d0d81d6053a629cd491a1a05646294e358096026a713c00d06992de649b899096cf2de40fe81f916cd12b6013801703b9107e20f84ac957b08ac1264ab5957a2ad2555c1151555386628a87568a2f145c0624aab83ae0d0a543ca8708da2aaa6fdca8b155d2bbe5cf835d1755251e24c8aee8a031404293465d81e20b6a2f2c54f0b8516de11584fa86db0de427d41418aba251a002c3af019a0e2421981410bca3bdc32e85b706da00140454df9830e05b2019c60700651106220814e98ff096c63f460588aa0cb2130c53104c20a4a2d7c6050b5d16ee06e85ba9bdb12f426d4de387b2115c1ee4061877201826eec1a9048e08c26edc53307b92eee0da82368daf02dc1ee45bb9cde006c037437388120dca001c5bb0dae169c00187f2973f2eec5cf83571c312eee1a78353177537660ac803b090a028a6ebc99705c6261a4c4c99905c62622129c3b900ee094c03040e181c23be208cc04b0231375602981189ac30c341994b799ac207fc5bc4dd385be061c16c4dcf923a23540e089da9b970b8c4c2414d81ee053268bc15901452ce62af8b3899a70d5c1a78ba28fd7345c7008cd31aa21fac62e4dbf885611d231fc07b00fe18fa2a8c08100fe01f4225855109f536d62ad8ee49b633a8421e4dad880a1ea26d5c54f0aa6131a1cbc087072d367605e808100fe116414382790f52178c00f4cbd8a9e32f22d0c5a10af11f1e22687c69b2b020403f84fa96f72dac2728b7a880b01fc03e8404803b093400e8f469b1b092412f82df030e03126c1c22b1aff09346bec0d7013535e67428eb500a208b26bbc2491e2d35366a6894a958b2b143d44d7189a2136a6a6c32b127534f615c891c969b0e5c5a684b09093212407e8a709437286c53c4d2f894213da116c22b045a077268acc5709a106c60f681b10559315e1348c569a27156c7404b2585360ab251ac1ff146a12c255dc1891575016602b805900ba2c921ddc17902e22c6a1d6c3ad1afa0ec46bc43ad875a0eec6c3485187c215a431a846d0822214206ac44d08b2053a021c04301a934463598cfd87c23a72274c50309d1112622482de95cb12845724ce38a0a3ba266ec51501c5336e13481ec97ff099c11b480388d2383433e88030b0d2fae26c857e8afb157475f4425884a15f24b9c97302b6055c5ff497397d6057466d48d7918221c40e08862837706ec0de8972918b231448f81bb11ad23160df81bd11893336135851e997f140c5b44cab836a08ba651c42f029d327e0ba8c9e992f037c1ec4be7816e0f62198c01706612ab603b807517cd0cc6014833084c705cc5568ee6835f06bc13181ec99131194245433580aa0cd40f048cd919a0ab2643c96f005a041c1574c7987920c9c577c52715de12aa63bc113056531d625080e31ec2134237ac69d0de906ce1da83af077a390a08ec1b303e1039e0d381ec807300e4073811c98e313c42434c6b8cd2194a3abc4a104390f7e1ef86428027004c3ab4c6982763cba05fc3e10815004e236801280bf02fc02f80c0980703f41fd46bd8d7a1bd25e9c21d04560592181c4f106052b5e2af8ad6979f09fc13780c4976b07441564b8183a23a12591c19709152c5e3908bc481ab035404e4ab18dc62472421c84302d924c60a18931156109c61268271046d2bee2368ec6847f086411f4ae58a2a13da562c07d00fe0b7a50cc08114312aee0c782da859b0b8c166423384b608ca546c25b04c213da537c25b045d299605b83d694b7030c79a4a59807a328a51ec1a9046928e60c382f094330c3401649df8abe360a291c26b0a4501862048060939322f41e38898920b24144ce49ab92de170a439c87310e91c9671d87251c91260627d8517045d0426084802c92df0a6c14e802c92d70634099493188da2a3231bca5912610b3e171858b0c6e0b3a4b4c3e708e23b124a7c12d02d9250608682b28b130b8c2c482ce926f0b8c4c042cb85c60b2a498ca5b08e22992497ca6f08262a52482c2e3131503be07680ef0aad0dae2b1836a91fb117c229837c908f0b8c6c0482b878e211a360c4690d8117362e6882a908f0c9420e8e18905720ac49345cd920a24da174c2e90b9920d619482249013108441a47ef833e071a370ccc316460d5c65f45f5817202dc17a44e7838206fc43144e38a9e15ea21cc5f5055910c622c801e884725d436f441f947209121b5c569139905262b4847107ce3c7c2c3411787c2216200fc01f13b6007c4f3845d003e045c22988470ac6274414a8559136e27141f084e2822f007c0a488470fe215644e881171389052600f884702920b6c17086e108da271200fc42313be007c404842311a9007e211801f0532) (q (ReplayFast.packedGroup 6 0x134468a8cb715c11a4e349852c8dd7213c41b86eb1059228e45188bf0dd622ba764ccd30c862a026b4c41315492b262078ac189c639e47564a93958210742098a92958335a4536439787920c941cb4aa3999e10ac54dc2ff05c227cc53fc6b7152629b45638955158129865648aa30b8e29fa503c329140e325235bc3cd0a5a1ae435b8e0d0c6a29845d38a9a9d870f541a5839906393b061a5831c9c8f2b04501c55d0c961a2c19484ab0a8619021edc2ff1dbe097c1ed45659532397c50144198aca106476442718506026c1384ddb931e20444bf89b302760b326c6c6990cd2284e255854307f1283e16f8dd31a1928365078a1312c2283264dc96f055929ee1e38938944f289c1e58a6a8b1726d44dc858b136528ae53d8cd5145514061e6850084bb09740fa4bed8532391a0a3c405028d29262b48dda91ff00d4524455980ea2fb2169c5591935099616982648007016c001405780ae3b620bec07b1b1900160be8004907f20fc47f441b8842106c4d84e3b864e28aa711ce231c760d4c5e34ebd9bea2e5c1a98de89d730ca44cf49f986520c9c4fc4e539bc612522b1c5631d92106c2108e5308aa26c21a1c2991f4e33840ea83429bbf377c7be8db6887325bc21c47d188be1f42759c503118d1f464218285013910e66438027087117863e8819b0f95092e12585e09c8f391c75a4ead85fe3a66060818b02652aae0ea86088fe31acc41b40e9826a03a409943378fe20cda543c14b1d311b4614c8aab1d69167654384690da10fb6742829907d904560a681870b3a0aba084c11503aa07340844115855a0acc08a896e9d5332dc05a410992de04241574e7585323a147548e751d213aa614c8e85033e0b62750c2eb038d3a7e0148c86856f264415b89188fdf030c17587ee9d3b0bac36643db816e0a3a05cc0b907b53a6e0c38f709d33004c2254aa985f6122a539ca99157e174c5394337866e2aa274bc1970fbd024e00b80931c2103ae07581509d0f0f9c2388e868ce30f8407e867107ed2aae35082ac8cbf0dec2db414785322aac19081470cbd2c3e22b8be68d9f146c06241b5836a08d230bc55b0d9d0fb61f68e90871b0a1413980c4871709b413d80c4870f185c1c58387071a2c3a246c46509190fb60a78d0d095a0d0a009c01307d92e7e0098b9e8397004c0e5428980260a2208fc013023d145e00985169d2b004c77e4d8d8026363247fc01311fd2f3e0098bce9357004c4d54c878026321a50cc01314310ba600982e892df004c4b7483b802620ea168c01305a11b360098e988d43004c36640c580260312016c0130059197e050821c8407197c10186a082cb08ac0b285b69d032a3406b82909cab06e407d83428143004c0504e47820e10e6009843892571e4c19d892a9c83051c08241098026045408446178c2e2c2a6cfc3531b3d388601a8e4a9c2f3b7c17f4d5f83fe07f46af4d8f96ee2d960fc8b6492ab0ca424c8e808ed310bc1be46c98cda126436447518aba255202fc5611d91004e0098d8f0ea2106c76440138ed2017c21580130ea137f626f8aef09b9371e2ad8c6c9b1f15943a84d719ce613da66ccd8f03fa2e1a669c11305663aa4655c29d194f39e40978ca59f0a0bfa5d7c0f3025d08161028d7092b713d427d8267195509961328bfe926724cc38fc71f19a62eba499cbbf1c3a0d4c71941fb893207ea470ce0f1bfa13946e3441592860c94499423f91c210544ad42038c4a08fa0f6c3b1077a0edc72041a7808e069c10181ec993f388471c834f1c8d300e60180fd0ce12fb6039807917d9208603a8820993b04ec2c64c9b8ab6157453c4b1980ee01cc03c8c2880c301d403043ed87da0fac016480d8fb2203415d881e84c703941314a4983fe1fca1ddc4990cda07ee34586550d3a12bc1b281fb09750e3e193838e82e32b0c2368a9c80cb01940b88179194901960328c9c82e70eec5978173163105fe524817902e605fc66c4a49949205c40bd8ca69493327c64d42d583a20aca0a6c18705aa0532514ca29065229226e6c53501be378a6a8c9dd067e270a480ce251b9a139470b448389063544240890083db01bc05c81ec8907120c4804105820a05b252dc18b05fe296a613cc2702d938460b684531471359622880f6984f114c0a94b2781be0f72475c62711d5288603b8073184d1b6e0de841e8dab0cac28687928a93105c1f384650a91162e2b384690b150eae06683aa83a7216c3fd41cb8396074c016457d81921b521d5c38907561b6a046c0cb0119123e2be868f0aba0c941e3841d0b1e123c0aec15d164d21765668a2110b919c633882a897ff153c2aa8bba81e703cc7c244c98aa6153c2aa81b51aca2ffc26440f781ee05426edc3e708e2102a414c4131051231e2b488c69b43037c6ed484584922112556c07b1e8507960fc81e4830b01cc5564153830a054a5d4c56d1b411ffe3ff89d8973f014475c4441831203ac0b3844095bb2b745cf835906aa0d445ce4add95ba38441af835b17513846708836117312b7656e8e129c4f152c2a98e2683e709a40f94bb98ab21b9476486950a7a2ee219ec33d1ca92bf61ea8afc990311b46404c63879a318a749c3291a213a2e19f846d1a213a2605b847a8d7b141435e82288c8715743214e819d023252743c13b084518462ad84990c213a0619d84aa95df) (ReplayFast.packedGroup 6 0x1441f681dd088639fa07cc4dd09be12942b681d71d6a101414c810705fe1b4408f855705d60fac07c86a8894b137c26e8cb703ae1bac2528836886710cc544483799560aba252c2ab09491bae2b686eb055e154c268826f84de147a375c10705fe097c17b8ccd106e02ec08f45a788ae0cb20f2c8f1085a2f146a98d891b6e3a6447f8e070b4e181c0f2459f857a3df43168b211ed62cd2056c0ad16ad079e15e8f7d0c5a2e245bf860703cd133e24a844d08f907ae5fb81eb0579132e6128c4109ca31220f5cb870c6217dc31685cf099e3bcc265835d19bd02c6480835313f9022e2b180b105663a140f5812d01b6022c17f8edf031e394a045c0b1055a0acc08781eb1d0a036c037812d0116167c47881f70a9e155417c82a304e6081c5dd8dde83d70be4058808b1d0a0acc08782ad0536167c15186eb03ee084c1618273050a09e464586310c6607d404c85f70b5a2c540fb85530a9e0be423f82ff1dbe33340f5816f1ec22b841a146eb856603ec156829b1d5a103c7918b670dd52b862be80a5180d133667284cc816339e40588ae11d5a167c22b8493065a2a2a570c08b1cf22c52451c2471a411bae452850d118102c62cf808b1e4a32dc58a82ff1d5a097c45c8ddd0556115c19682f90546124c37589331ec2130c05883428dd73394499459f95c2022c451802584f22aac14280990412084426d81f705f20a8c16186330b5a18c42fb82ad0aa6153c7428b1508fe0bfc08a80f3199a167c26880250afa3cfc3754b15885a3ab2570c20d1145296e76682b29147022c26f44a5897e33921e8c13314b60302045c2f901161c7425285790a9e0ab415780511d46330428e8a9505fe3c9412f88a307a22a2c6b08ddd06852a2e1a5893287a3014428e82a315163a3c1e84a8b8546091c1e8c0b106920ccc1868a8b15c200c41e840b192663d8457080b1166d2b860fe8cd91b7613946d748a387aa1b5c76f86a908a2343238ece790e39129604584a509b907260198101061a2dec44f81a103f20b0c317862d0bfe173c0e4803b0461227e5af8b6909ca2d62080cb0d0c9a390c3f981a103f2072408082c28fe72d745b0834f16b500ce3b2830d113e0f441618031006a18b4605803318111d965fb83d100621bae01a86ea8c9b1d945b944a585fe333425240ad976e2ccc5b58b09015a2d1a1a2c7f30c0207f416183d10c5a00c43268bd5181e0d1460a46019aae0d5c6ad44a5894a0acc15685550116153c17f8265021e2a542a98e851a2a3cfc30083da913f07fc0fe8d631aaa13946ac47f3806a07fc0124601855a153c2a985551a2a3d8462b814d09c6103c17c82a304722c9c757844b0c02213c4518d5f16ca2dea300c60116f62b845d2889f03f232fa300c5030c0200d40ff82c30c5e18cc2ff85ad0c161fcc69346019aea0d746c344a585fe22e40878107162a022c25280b304fe047c7a781dd005618045d4476596da0d3c5b744a5999a022c45c8107162a0aac12f828f03ae3b4c12f856d19ca326408f80bb080a0bda01ec059161a05cc5d28b7b15c20e1c1a7803d0eca12945d848b9975e0aba44fc8a3079a22e4194889e962b022c26e4061962a2cb45a18bc117622f24066806097672ecc5fbc1fd17cb2f941ae83571b352f966cf8da2979730741ae8c18961b2c2c588834f16192ede5848b73019a2c7c5998b6f00c22dda5bdcb7b16e12df654a8b26833b2df411d8b5a81172a5404540a5819e0672012c2c30c5a18cc30385ad0fe601ac2be80a517ee00945fc4ba596fa2e942728b9a970f2e1c3704bb3858618cc2d6806b0afa0344626835318852e1e1ae835319890f4616186330b5a1fcc2be83d08b3f05cc161862d0b9e1c8411880cb033902c62d686330585015602980550565022e0588ccf03ee0be41518aab050a0b0c317862d0c6218cc2d985cf0c0e17dc2d6808b0afe15e413c8dad0a3a15342a7854b013210e415682af025a0bfc12f8e8f0b3e1b5c1a58e950639167e59b83431ec2167a59bc57d18ba0d74623408b999e2cdc0458b27167f0d2c56e4b37841e1c76271812d0565022e1428aab199e07dc17c827901322cdc106827304120ab474282b30aaa154c14d8bff1b5a04a417f8c87029a3b047b08ccd018a05bc38e82310e42022c065819d03320f1c0ac8b3a966f0a141ee471d8afa0f443f988ff0dd700dc606408b84621c8472180cb011a022c0ac8be516862cdc38e8b3084632c047798b028163333c1a4832d03ee0be41518aab050a09e41618099066618bc31686310c6600ac186865b0b9e17dc2d682310162103c3754ae197822ecc2728b82846309e466781f70afe15e428e854f055e04b417f825f04620e841a1857d151727f41ab8c5c86872edc5c384e5179502c6108832d08a20e843758aab06660c34180832d04f20a1404c8ccf069207dc2ba830f0686359405846eb841a138a058c20d056604a4058857d07a223fc6098357181d0f466028357180102c6196838505f205cc39080b10dd6213c23a8b3f02b22c4a058c3d1033a06641e6869318a602c459d43d187a2032c588472196363bcc5974693879a1a4a38bc7210e2d27f671f8e2b09ca3742427ca8b109d23b62a9831c843327f410c88ec8a1b0ca42868bd09583086447a4a9588562b0245fc3c714ad22be07d8eb4909f2a542388dfa906f))))) (q (q (q (ReplayFast.packedGroup 6 0x3a1408a8a950a9e15e42b8810f053a154c2aa800109a2373475782f707b602ec0b78239005a0c0400784fb089621142308385055a0a6c15982ff19b604a417c82a3000901962d7860a800b0d1400282c30c5e18b42d985cf0e4208c404680cb0076023c0ac8b30800b363c03281f916be2c745988b45160e00145b0406596ae2d1c5848b331bb22dca007cc7106ee35fa003c00f080a000475a8051020e02840038f61053235e427e80690695001607281590009001e007840500023ad402881070142001c14c8d791d420b7c686836d065a325c4994007801e0a6400084e105f20a8c26f84dd096612842b68eb51af2155c02880ef19c2071c75082df01ea029c0a78ed308a22a54003842f08920fac04f83d5068e01941c380a5174231f45d640a5814a02d675c89a6814b1b845cc8373173501960328054804b099c117400f804a003c000813501d20f44111805104fe0294058ce730159029602880ad0556001c0088de3024500960078025085a000422b832d014a0cb42168493151502b627b84f901020282052c03304460f6c1558d2f000e124c0088932804b00042bc8ea30a96088c6b8400f9bfa137c11180010aea00cc26e82ab0942155c1ed80078942177c350831909f50006012800f000e00940198001021e0ab42a7829b0af20be4140828705fe0f441458f23029a10b404c8b6708ae0cb4030c3b900b735046838c470fce2e8a000c02500660a1c000403391720bfa000c02505020f440128001000e0a04249803300a2016a019c025000e0a0434482ab00a201840198069868e130c0064033804a0a04000800700a2124c0194061816a07740158346800304a4000842c80bf0e641eb4001804a09dc14582ff0002061c02c405b869600ca02cc07d0189000601280071d4618642b882771e4a0bfc1408e8f05560144648834b000200ce02f893280030bfc2918eaf05f20a8c532845107320e840198059068600047118433168101660fe80b1110900ce101803306862ddc2198b70806700cc16186330b5a15f4610403399b201a47118cb31b76094c6d34007804a001c007ce79056601141438ece800f0094143800f055a0a746528133001e0acc156829d004a3294087828b05020264742823305363c8c29a85310066149417c82a3085a113422b805902060cb4003400f906e041c0198ca5001e016617f813300c210b2007c033004a14c429a8cb70502014402f80591ec23c9413b819f0a4a0be4151800796320ea4099842d08fe1244003805b00ca05cc0568387001e2c145aa8b4f03da03341e9400f96320294407800f03da06cc0ac8d18814b016c0b980ad014a040458d8b2f169e033441040a582e62c145818b011622034c410406583fa3df415e86330b5a15f4612835d1855001e0038b4716122c7c59980cb04c5001e0328bcb000e347c1ae8d22800f032401880a50bee17ec77d8665023a3bcc0ac8cad196232d40038cae823b33b4677860d1cf50166012828100a2017c1558107196e3c9429a853100660a8c56e842d05fe04a402c8061830e035202cc05508fe01641408277033e0be474881850f5200f40b98b0d015a1d7408086cd031e1134030810303d904060658594815b093c12b8b88807b01540fe81eb1efa03240678bfa8067009417c82a30ae22a54269803d055a3a1415984e30aaa153c14e829b0f5203ec087840f05fe04a408e802d050209940a6828b0a6214d404c834b0066061417c8101063e0cb422880ad13760fec3338673033a07e40fe8b3116b22c745b08b45075a05cc072824f1cc1067645688bb118622dc1f084651d8902b617c8eaf110a02b40ff8600820301544dd8765161a04043f9832903f206744304033869603ec2b881a1061a079c01981c9113e14340fc887883cf00cc5bd41a180aa00cc3f981f90342079a101cceb19d20d4c599403d804a0a042568ca7004a0a0401e8ac909a601440ee805f00560d3429a8add0aea26ec2ae828100a20774015802301f612b41ef8b9e835b06b45b9835516dd06b61ac83611b4500f6012803d05020f42045cb751b4a0d5c6d9403d811600f42568ca681f3093c12b82551b9100f6012857509a6022c65b81b90ae2014415582ff0252077402f8ca1005606b429885351e4a00f43f78e9107da110c2ab403d85f204541a682a307060dfc1378ba5007a03e410189f884df2ecc0188037099503e61c389a681170a04012c02501160be4151871d01f20bfc73c80db04be0ab474282b317fe398c022812d00de07dc1088dde823f39e452d4025804a2a5417f88b901f6022c07c826e804b022c2528025011615e4751854f055e03ec08f82fe80ab2f94326402580aa0ccc2518a950ac60092251c0550666022c25184e3094b2a4c2b18ad5154a045c54044a381162a8c2164333841a0152137c447154a2a041f08ec881f320246b48a8080ab3ab402a82b301f20154156829b01163c8c5b3888481f3137c17f82e1011610ac07d840f14c21adc7238a6c80bf237c199405580be0cb402a845708590156252805f00aa3cfc26e84df0666128c01581dd196e09bc64c405f8d5215c421682ff11720aac07c840f092624cc02f8ce48d5306e404586a9154a2a045038ad48d5303e4252c08b08563a8c54d411f85c229fc53040f981f2137c26e856d07b63ad414c87ef1d22) (q (ReplayFast.packedGroup 6 0x2ec4f489db079a35ac6ff8c371b8208ec31340bb87aa156c07480bb019a1b9432588eb0d2a168c51589bd0c2614044ff40cd81d2107405dc55b0d96198c372869513c2033405d8c31191e3794559838914a103a66b68c391b8603a46f3410181920ab42a7890907aa000415980f7065a0bbc096808d03ca00142a985551ec23b041a640ef84ba084a046cccf0191009606480f7011a03bc0e681d5004a00f4484854b034103be15982ad021e15542a7855302b50236064808d17d61fdc0778253039a0754643807f004202f408a40ef819202343fb823101ee0cb4253834b020209940dc80c917d60f543fb80f7065a0004177847503ea2b741078e0b1bd2120c07741018192023427140bb871e03346478a42811b08c406480f7065a00040468253039a07541cf8c87004202ec448847b068e1544667890902a10236064823101ee0cb400080290036129c046809f0202333c1a5815104cb0dec1f5831c82a306e41ea82ef02a207d4002812d0c3620620fac1b30a7a07d2080c00105de08c400d80c901ee0234253840f05660ab407d85550a9e081c23a8265199e04042ae863715f1040637286df0cd638345398d810201099666781ed0ab61b7c70686e50d2a12ac5168d810b161b54514425385660ab4083810f0aa60a6c6ca802c811b129c015808d034108ce0dc80011bae333c0ee42318192000407b8ccf03c9080e2b189f084032a0452a8a1d1549032610181b9019208cc0648201040607540e68231007a0684253876d190d08c606480f70402080c0ea81cd037208c40ea81cd0342365404684388403080c0dc80c9040208ce4fa8a0b13d5080600080c9120a080c07b82ef004a0cb41ea8201000e37fc6f2824f143508c624b84a703661f3c64340c981ee08c2012c1d5039a00f401285530a96129c1578ce10192321a012c4fb004a13d2101c201055a0a6c2a9854f052a155415980fb000203dc11982d30462241412981e713ea080c4788e6684c70c941948a4e84a70004482810f020e0bbc0d0815b143227ac12788f11bcd093e1938329145d08ce10082ad0aa6153c14a85550566043c07b823100022414169823303ce1b9434a89f517a227aa119c00105a62414177815b065a0f544f580071d7e379435c852d145908c64788446840f256c040837b0871080e50286131219079e0f388f4840303dc216415b807a256a07bc00105de044c63b82af0a9e158c736890508b6113c1cf80f7126211d457c8d01190630ec0ad8839192621020fac55b1e2a06cc24c859c83db156c2a18ebf0c861bc42c541a7834e32f20f5c34f1bd1079e5408613140107966eb89891a2612642558cd51d7103a611d80e883bb262424c81b283930c9c05a41b38ab63c4a0d0c98109e9067e06180b7052106760a7859082e72e4c1a98df0829b0a64091c2db01e204ca08ec58f14c620bc5348e871401045629080ac82070ddc27d410194ee1b7455b40f58692048a077ca6b064a2902074c32706522372072ca75064a292a066c32706522892064c07b010202cc6f183a8818b0cb449940b1880a1b42053c1231f260182052c717162d0016050800506a60d746f740a19bca2e2c1ab8de080d3318473b40619a9201841af835b177d01865d183611c3900461e48892800300040088e7905650006086800080ab0ca44b3403388ba117c1964011800204340194005971a0d3c5c8400199a60004002801100aa0ab474282b3053a0a6c022828700c201a453780b080d300440028055055a01a47b080998422081c65e406980c2015415685530002153c742855512b5018613c800480ab39e4008403d81020ddc21c4011800a0a1c0028aab002236b4156829b053a154c7428001050a09e41398a6f014200f410988cd03ea3ab4216845705fe01845f389331ec21314071403d9d5a00040028aab00220ab414e829b1d0a09e402a82850132154c2a78555056604a421682ff029a00f202ac01100d2138a01ec27914de115c23f820903ee0be415180a11dbe2f9c4ad8f6100aa00f42cf406980220acc0948005041209e4555828501323a14156829b14de36b44b781f700020a8c5be8ccf05fe05341a58f9100d1028650c84fa80d315c417c87d7065a01543b2859e80230014143801080c309a406240119d5a00140348201050a01845558001085a115c17f8033065a041c1558dad00220f645454011814213342a683d912663d8400884fd05d2088a034c001152a001455580611b5a10e405285790a96333c0348a8a814b0f546d087d680d3358473b4061841a001608f8004800f394452b8a8310562b32002c00500020be40348033021e001c1568e85119a0a041e882ff0aaa153c2a9829b0f520454216828b1e46256c643845701322d9c1868060800f00140348033020e043c000828105fe001c29985150696032405280a6819301fc74e8222814f13ec25481dc814b3584499408f978e07f46dc405f8a6e017c27a4069800201a4002408d86f61182034c069055a3a142a9829b050214c453784f680d300cc140853100a2041c003cca10159001600382f9055a0acc742829b021e00140348f2316ce079422b82ff065a35f41dc811500b501a626f8005800e0ab42a7857909ba001c156854f0af2154c00080051ec212f427a40058966001c15984e305fe097c156829b19b6) (ReplayFast.packedGroup 6 0x1fdc19683d5001a04b44994025801e3a14755832d07aa10b4478820d1cf2352200ece990299003e01281d1001e138c0128bb50a9e003c48480c901de2aac04c863f08720b540e8808d08a203ac63b827b01f60004177812d025236fc0c8840f0146154c2aa82ef069604041d3801c82033b0c00240a39bae03dc19480a281df0324012809905aa2ed40e8800f08a203ac00082ef09ae1fdc264812d025236fc126821303222ab2074cb971c020d5c6fa40c99556009404c863f08722ed4007854f1212154c08187d7044e333c29040a39bae03dc4c486c907f5026601281d1001e138c000802503a231dc16a8bb50a9e003c484808d199e00ec1ea832d05de04b4074408d8856138a020c46106f63b0201dcdd701ee26242ad832918d9003e0468457004a09f401282d501f6074463b800105de0cb4064800f0ac6047401d84db15b21474712403b976a0a6c0e88aab054612cc6b3823903ee09b46be8237186236f401d81a3038a17f42ff86070b521c6c2be8d911cc62e2a007c001004a074463b82d501f60324196808d08fe2ed414d82ef155618fc21c844d01d60104075800f01f6032419682ef04f6028c071831301320f6400240a385a613fc08040418472136c13d80ef1ade340c6f48e35024e010461e8d3502fe345a007c5530a9e155400780e3062613441048daa801f35f413d8d7f01f60324196847f04720bbc00786cf063a05bc6f68e59042604b420d8de7187235b43248d310082028a046c025011a000422881d118ee0b5407d82ef0192158c0a8c42d11e211d44988e0482033afc66589f68193375c48280f702020ca41fd866d0cde1a2c36c85730a7a12aa046c02503a231dc5da829b00020bbc555808d0ac609c4482832d07aa032408ec24f04c629e2064cde51ca22174696408d804a09f455580250c7e10e40e88c77176a154c000846106f613ec27a82d50aaa0cb418e8ded1cb2191c09688f105de381c2238904804b009404680c9019b10ac5f540c9804a115c01280c9000200940668aab013e115416986e50d2a079419682ef023a093c6478c3114a624440438856823b106c22340cd804a1154046811509aa0cb40008563120a009422a82ef049e37a2046c02508ae009422a800105de02346eb811d019a10ac271857f041e0cb40a88af715be0d7c57841518dbe38340008dd713ca36044f4411d804a033421587f6822b158c4f540cd811a0094064c455136e032422389ea8193104c2108a9e811b009422a8001011a0324066811509c606e42ad86e514163a0c34a8329145504562b1855b15b2241436f8e0d06e2080a066c0c9011a2aac0128455065a0334271857b037215342a58891069610e418e83690ab61b2c74181b30cc628b424c838f145103360128455019a06e408a4101920a108407b40cd8002032426d802508aa0cb40468aab013e0bbc15982ad0aa60a6c08080ef01d60334036812703ca0f646f4835b0fd50326046802508aa000406487f70ab6158c372866b0d2a241412786fb0ab60acc15680fb052a284c0f3408d804a1154207842b023a032404684db1556154c2538e27055e10e409680b307b2031208ec563049e2acc10040f7931e0b8c4bf40c9804a1154064844d01ed04560e48e82820315542a7820681ef06e40d98545027a03da064c00101921fdc01284550ab6128455582b3055a03ec2aa82950a9e081c372866b019a03dc21083290d5a0fe207bc0010ab6160431e8dda819b0cb41778447120a093c6f340c989420236012842b084e103c04681b90177111c1278e82811b00942158427081e156c55582b3055a03ec2aa854f040e111c127811c804b000417780f70192009404680bb17d62424207854f0ada0abc156845101f606e451e80cd1bae0454372866b136e190c36e8d84819b156c0ee86e50dbe1a5470680cc817703dc0648025020227a40008dd7011a02ec3fb851d05de054451e8451022a276c1e689b7083a38247638469156905466eb82ef05660ab407d85550a9e11440da811513b61b9432583cd0cd6168c29389b7156a107436e410181ee0004064808d0ab61b7c70686e50d2a02ec3fb8101037217542288989027a162a080c55b0b0218f4372866b0d2a0acc15680fb052a11446ed8329142502ee07b8025017627a40008dd7011a103c1778151147a1144080415181ee009405d89e90002375c046840f05de0ab42aa854f08a206d4080c9db079a040408ac55d15da086453a4101866e3b1a05dc0c90002023466780bb037211442ad86e50d2a17544c481f4817700042ad85810c7a03dc046840f055a0a542288a031bb50236064802501ee0cb405d81b9011a2fac3fb83d50202276c4db882b134d04062ad86e50d2a06cc2ea849b10a62b1c515848f14a1023600080c90202375c04689090a9e0abc096856d09b203dc19682ef06963af2080c0c9011a24242a782af025a103c05d80f7000224242b681e50ab61b7c70686e50d2a153c15780fb03720cb417780cd0f8e03a4532828881d30d2c00240cd83da34fc2c5408d881e009405d81b901ee000417783d501d2023406689e913b6040437286df0cd638345068d810ac904062ae8a2715e903a66eb80cd8366126c7418a031c7502ee06480f7065a009400082ef05660ab40878555052a153c04f81b512120f5408087f703ca))) (q (ReplayFast.packedGroup 6 0xb61bb802c83932b2c17841c58056285a0cec2e905fd040e115807b020606720dac55b03823972081c1030542072a03dc22b157a040c03d80951076054441f41a784560072071c4ff01c5068e10b81a184fe0ba20cfc4ff042a13da0cec22b0eae146c00e40d59d6a035414c8a0e832310bc746417f842a0b2a0bec4990d2a1a6c25c85d482f308a4201874a818b3adc0624103894e040a001c1fd000505ce0bc882082b715a4640415181ae05f20a6c22b1b06005c00d844f023a154c6a18320823b0df42db410988fa2caa080ca33108e27ea07fcd3d10fd03be1bc8e7681cb0c9468840b9817203fa06ac0051af1032633a8614818b170c08682b3053a0bfc70880bb809a092a059c00503e2330459240ad91f6021c51b40a794e20cac52340a38456283a04cc5690ace2a6201ec55b1ee9004e0168013014500ee6e5899480670cac1f9879280472aec2208590803b0b646e982f4801f10a45f54007801e001c0b9400f9bc22e2c1ac8de6801b25ac060400786be0d445c64005800a11640064005801a3adc0068001000e042403f80150042007405685630c7e117c229845d0102008c1978033000a00f466781e5001d001600680070212000422e845308be01fc00a8021003a02b42b1803301660f5c19784d703ca0d3400240338fa61eec3ca87c50ca21e8a003c00704fa0034003801d013200cc01582350002158c177845d007a24144f588f1085a379c01d8dc2813309f404c403b865200ea04cc01b005200ac53780ac8083158c482403b95022b04500400580020bbc0024007801a117c003400f85de08d46f48e0f11c2039419481ee800f001c1a5800e800f003c185800d08ba000417783d50ac6333c478842d120a001c6ff400f801a00cc007800d0b861554476400f803a0c6c007806d001a0c3422e800100760f54053403b801e0f5400e831b00da0034186845d00020bbc0f2800581320012007c00d061a0c6c01d801d0002158c48282ef07aa003c56c8df71c060d3c6f5403b803a129c27a803b003a129c020806d001a0c3422e83d50002029e17781e51bea07ac700403b80760266006820f128100ee186804107aa0074253806d001a117400082ef00760012036c4d7060d0106186801d001a010422e83d509b610b40644041894e003e22e8041001e131a020c45d001e08144a0400f8a9e0ab4216800e803b00740208ccf06950106006845d00020bbc2b1890508a60542012c64b0b1e190434583f0803b007422f800c803b003400e8025007b17944844025807a003455585c30aaa154c22e832d063a26ac03f80bd09f6147a00ec001001a00742b1890505de158c4a080250066117408e8de8804b00cc012401d801a250400e800f87aa00cc007401d881e00344a085c3007a00cc2a98555063a00740848d950a390076000845d003900f6006803d021a168401e800d0b86153c484800112820204084830d0632304417784d7041e08cc080403d801a2504086808102120c3401e800f07ae01b409a403d801a117421640258a5e083c002401d87aa00740d380c4803b06e4177820f000a02ec6eb400f95ba083c064400d8002003c5c08025080a2fb400e8299001a01040618e750fae130c1a5401d804a115c012800f080a2fb47428001008200f473c801c808300a414c8451033900f60078eb5025a103c01e802501f63a140dc840517da00ac7558b8105322aac00080c315762a1c73a87d7094e13fc020854d0ac20c7418f842d0ada15d473b853301320fec33686670d1638342c3833707fa167204cc6370e490106007840517da2e04012803d1d560a6475a8ed7061e0ea421689090dad00f6012800f080a2fb40148b8105322aac000803d06ea39d4061819c804b003c5c0840517da0a6400080410626003407780250afe02640ad856e8133003c755804101de00947428aab1cf2325c0534025804a01040078299080a2fb400683131702000404c815b0052067c06a859081df003c14c840517da003425f834a813310ac2b74041801e3a1473c800f003a0104012800f1d6a3aac0968493018901060128041019a003c7558e85037210145f680291d6a0a64000820f013211340ce81330316197204cc0fb081e03ba020c00f1d560cb40128eb500820264052806d07b2032664f814d1c3a0d5470a4099825a124c4994041801e08347424025801e10145f68eab170200040128099121215342a5856d065a09d40208e748133003c012840517da0a6404c817f0192003c755832d1d6a064409681a111e2327a0d0c06d07ad0646064800f1d560cb421680a48193003c2028bed0532009404c8eab1d0a083c064817f8ade0032064c32d085a032456e40ef82fe03bc1fd866d0cde1a2c36c8ebb096227aa0bfc99f136e2ee44df40999d0a10145f68b810002135404c8ea90626056e66e82751ce9032653280c08133145428c8e74804b003c5c08e8503723ad4755802501920d2c1ea832d018a04b404c83d5193e1074209814d146224bc1e48e1c81330f541968c9f013205361ad83511c6503265c08e85041e0d2c1ea8eab065a2b747558eb501f63a140dc840f0192163c04cc8cf013226f2064c0c901df0ca419289a68193267c19389b681470dec18e4099933e26dc4da8811010e0f2c5a64025801e3aac75a840517da0a6401284d70ada) (q (ReplayFast.packedGroup 6 0x281c4da419585460a046e741738ac6236a036c46d00da05cc20b87da82e701b41c283cb033e1424283847f0a4a069430781af032a11ec0c4818d15ce05cc57141af88fe069403683850a4a183c1e58ae8834b01b41c283cb08fe11b42928afc833f105c1a8406d835e01b420c846d0ad2067c2ad86ef0a06069440389f4834b01b40cf855b08da15a478a82e30dde140c1a9800103490d4e3c180e1142106960cf855b08da15a43778503053639940368923034a03844dd419f80da0f3420b819f13cd06be0f6806d08da15a40d7855b0dde140c4f641af959e0f3420b819e80db0d4c1b6837f0ada0d9c25083cd082e0d4427f87d7068e01b40d7437f83da27942ad8e8713a50db6228836686a70d9c228846d06da1a3c1a9436d883219fc5228c691571056e20b815a86cf11b41e6841709121a3c52289a686ab105c57d4353879a17ca19ec45b1ea10b4e16989cc86770f345d38b8e82af055c644433388d22592197cb79000d051e27f8146834f1a646c68e55096103b615a803c819f03b40d34003819e000a17ec20d157904ee09d8db107450b3643f82c7932a0ad448e42bf8abe1b2a12ccadb0546001401e422d865207ea056c0ad1071088e6a38d4106a62d4a0cfc50306a1011e02388da82ff325419d8cd482f30cac24c8c8f12561a640bc413d837e2822062c0c5076a0ef471640c59c520edc71e40b186aa249a051c8c510ca217c0e08880808f0cbc4f5403d93d6249c02388db007a03144c582991d0a3ad405881b90146067a062c001133a00f440f855b018a26bc36f8e65027a26fc08982af052a0b34227813b13b104f619580ea818b0b14482899d007a207c062845713c503162ad819705f900f622f810d1d6a262c4a081b9135e0cf44fa80c5133a241401e8332808f222402389f702fa1efc4f889f5094205fa023c55b008e207c09e89bf19a63aac4ce890505fa065c22a89e2827b0cbc09e4047865e08e44a08a0b036627d424c804713e105fe197855b02fd07fe3678756838f2464002887a82b32664118899081c315a423683e1082215745fe875115f61b2c3778f1502ea034c33d83b104b2038420640eb8ab63a0c3658617037219bc3ce40af923211c448d40678ab639a2032c10d06da0d9c0e3815910e6365c0328b93024e34c465d88750fb2065c43f8067089a03aa033ccff0c923dcc6bb8dc280cb019c1b68367038e05644398d97054634c403281ff0ae2203409980af0c9107fe0ac81c710e60db415183671b2e34c40328c390afa16b431982be80cb3c943ea8d6d0472019447f415986ce3b341bf836706da3b341168383038e0434405822316ea07fc6ae8f250266307c057815919e1088e0fc81fd12fa2d8c1118b85058e2cf4057813287073b341b68367045a0bec1bfcd2503fa2d42116cd9703fa2e4a0e3c36d038e3a1475a8051045a228a1bacc7f00390db62fa836d06e701bc00b804506e33e14098436d86da030c060436d893e04ca1b3c3670b9a32dc5928f2286cf2bbc66442ab882609a2135c4f10b81031e22c80c6834f0aac654403d865600f207ac1a7042e09ac0a34047808e2b92030c0f500c1007614c801c86ab207c07e89be86a311b437488c685a70ae448c42b7856e27320d6c55b05a5063e17f818f1b3a0e32045c1ad01150d1621784748453294c1148a56850b0a1446541bb91ae0d140dd84e711950d1646081bb1219078621587b503c215fa13ac55d04e907862b684dc835f34bc0d78c74814b223c171888c809b0d34052404783c201340288047108507860d481e1000a32820cfca0b13e905fe32b819f1cb900f62ad8a45007a160437885450c7a05fc73743438936396c4268680867b287c199c45d137d0cbe0e081bd124e0c7600288888637030c05b82928047008c24a401d803a097c0e343198ab6157445041f5864a07d2189c46d0625084e20b821285eb11b41e682f4862715a41c986f509390c3e1a58e36861b20a437b8e5e842725a433d821286172bfc357424d882e0932183c41d060d07c6414821303e10c1e236882903e2319437b86750cee0f3c1e288c70c6a19a434885110ba6122c07e8c5e860311b417a42f78abe08da17ac4890b9208a2109c6f70cee1a4410942f1883a2972174c3c714990b561e48ac285a715742af89428597140c29440a3894e197c05142c387ce39a215ec3e10826190a14ec5170a6d0a6e2ad86de851303f4452428591ea03f43fc42778b8e0bec2e8427588220802129c32b04a509be20e826e84e706fc503427188da1a4a0bec5670a0a05f435d852884df0ca45d383cd0ca628d41b3426d88da15a421a40258ab60092134c3bb1929099e2ad832900490996194892c84c70ca4118425d864e0cf466a42538ab63a0c37282a70d2a19ac509424b8932092a127c41311f1056e1e6815a841f0ca4107424d879a2bea125c1c1036508ee34786f1042508de2828656846714143574231883a089e2b38e8a8433199c3348e0d0d1e084e2368aa90c69083e2ad86e50cd6192c34584ab0a86151a103cc8f0d321ae4102c5050a5108062b4846d12f22ff20fac3c712cd07c620e81ef87c217620f6c3cd08da338a0f5c4db1c91079e72888bf15990796063812e83bb10a43fb415782ae3cba0eac1c103a3156c39141798d461bc40bc41cd854e0fea0e5c0cb1f61) (ReplayFast.packedGroup 6 0x10243d384690f4906960a28071012e01d40398bf117ea16141778be8828b114c23a407188be0694229807104560e02038c453012e06140a2812100e20e0208ec07300ee30bc6168585184501c60388abd04562f4c0ec81851822051408e838b0389069604b807300f2156403b8c2905ae30d40a2822b08a601c4168807300f201dc614848708f231640cac58518a905063bd82e30ee1025e04b845d08a61d240a0807500f201cc0ca87b1136a04fc1958466832b156c03c8073032a34243cc419580ea01e403983090d0619841ca832b0e99050603a87bd0f661e6c2348140832701d403b8e6503261df41d18772832719f403a80790611053e0c981c8820b04143b58111885600ca082c105029e04443d7814f020a04440d2807900ea1ee40ca87a1027e1a0433b866b08221acc21d834f14910696082814f022211a43dc4195820a053c0888cd30e821ee403a807902ff0c240aec685057d04460008755006610a4207807500f201cc0ae86870be205fc0ca8797179a0b24088845f0e11065603a8f210b1905fe0ae86810cd61cec39c83e70a8e1cf20aec07500f204fc72b8796829f04143e187b10f4e00cc03a807907821a043358429136a32543de410580ea01cc3b580330002041448e84290f4e26d422984510e1a1e3c1648ea712c10416000810508a61144098870503ea1c22098c453089e1c1a082c44f08a204142af813104da1e5a098c033081e01d403980fd059217ac33583fb0ba60446192878a820b1ce439b81f50e7503d6140807e81df0a6407a40bd90f2135c4dc408183021bf203fc07f010202f42f1402d810200b2063c017089e11740a740a397be101c62740698ad6220a019c001014624642bf803300021364051813100d2031c4368105123a105c12e886708b61d4443440c78066000405181310502247c24c88c5036500ce00080a3123e00cc05181310a0a1264063891d18f2115c48a40c7814604c40f689188067028c019800112e100ce00080c7014601a4019891d022203bc49c411188b6175c4a440ef818e028c48e825d026100ce0988499018e028c034845508ae252449c83e10065031e051800112ad028e07780a3018e05fc57789cb137a27a40d7841306520d2c70940ef8146031c0bf857f0af6153422a844f08ea213c22d811107aa03bc5e18e4506ba387a077c0ef06be0d6c5de40ef9c360d845d040a385020a8c2bf84d903b6028c077810502622bbc4e2819513b503be082857f09b20a8c098806915de0a040ed80ef02ba07540df88d1032b0cfc20b834b1af505760ae86bf11a905760df869f0cde06944e18c95136903be26c828103aa217a063c0ef0afe136406340ef832a05fc151813100d215ec2a58aef06922a7419f815d03a232340fd8ac302e20c4c71b8ad31d1211d41ee80ef05d238ba0fdc45908aa37520e8ca9d082e104c561845514ed06560988499063e185a0bfc2f70261057619e83308223100408882111d9d04c65778069026205740bf8beb032a07440fd415b85c2056a0fdc279121d0746577813102ba05fc5f58069032a07442af83cd06aa09e447b41d184f2240a0cac19503aa2afa0cac55f03aa2a641268ad082ff2bbc441813100d22bbc4f281bf03a105e61ff813482bb11540ae41058afe1364082800d089a0bfc23e837282bb04c40348aef137227940e881d5037e115c129889704f2238a098c13115de00044b6800102ba156c136891c82bb0574577895319a6297a0aecaef02ba00044a9415d800201a409885d7123904c6082800d0afe113417f810904220dca082caef0afe12547a48eac818f0bfc75680db06e501a6063813102ba041403480fd102620740bc81ed102d05e60638105026201a407e881d102605742bd854f01f60abc1a9817908ae203a034c15d00d204c44db855f04962bac46781bf04f221e2082c0fb02090576034813101f62bbc4dc80fd020a206a034c1310abe031c07d857b0a9a2bbc22e845508b6113c200831f00d2271c40d89a913de27744e983cb02ba1232034c57b0a9a03ec227845b08aa100409880c70a962bbc0ca855f02fe272c4d6884f13ae0f9c735806913e505fe0bf81ed134105fe2af83cb046504c6063857b0a9e03ec157856115de248449285050262115422d844f123a245411f85da826315ec2a780fb055e245c577857b0a9e0abc490891912aa247a063c57b0a9e03ec157856115de15fc26c80c712322484432891f067e05fc0988916818f03ec063817f8af6153422d840106620d42063caef02fe26c44dc89b7018e115c4da846d06d9031e0bf89b715de26e44d880fb133e0cb4193825d136a1164408837101e204d4063897282ff15fc26c857b0a9e03ec157856115de09a40bf887b134207ec4e2417f8afe13642bd856115de05fc44189e5135207ee0df8f0a82ff03f40bf8819134e11640fa89da82ff104c19f83e10abe12640bf832910ee07ec152859a84d303f422f87d91036204c1a9833f0263104c1948268820b15ec2a782ff02620d4412f80f10316005c082845f0b6232421b8c0fb02610db635e824b137a0d9e14088ce86a7247c07e881886a30dc417f41af93de0cfc4e5402790f20ca44404021824a009c01080171d3d06564d289db1e160c9c0df819510fe278466783c9128e27720d2cf0b08b626920cfc9c308ba)))) (q (q (ReplayFast.packedGroup 6 0x222200cc28910e1002e169887a8013158c00481050e8d0026005872b00e2006403a807300ee00a4002802b0012090431186250bde1b0c0c0891d059226d40ee803e801300ac01480050032002403c891d0e7e020426c8beb0bd2103c0d5873a80f300ac3ac8071030217b4310807700e6090c3af402b80520064015807300ee090431286c308561fdc01fc205043d00ae066876680531c6401481bd0ebd00a60398077047a00a403886230bde01d403981608053006401580730ece3a94014875e805701c40398077047a188c2f781810c3a383400c82fb0eb236043da856d043d00a610f84990db5002e01f802900ea01e400587b10056179c33e8096805700fc00580290f6204143bf807500562614171858d0f4d00ae01f800b005201d43d880790056025e1e087a6805700fc005807100ea01cc0b180fb1d6a057448e400b8052002c3d9802908ae11543c6802b0f31002e005807100ea01e40398077012e028c05480ab08aa1e6c09f83e30d0e04ec2f887750592058c457873c815701e4039855b0fd9028e082807500f201cc1e086830cc21154051878107861de2051c07500f20f9c03b813b0b1a052417084ff17a61d0a04bc105012e115c3bb409780ea01cc03b80a30d0e17c431e8163074603ec03a807308ae025c3b782c91d6a1cda051c07500f204fc04bc45708aa1e22005c02900ea01e403b800b0d621a1405182ed012d02a6082877a812f00a403c80771a721eca005c0190052002c04b80a380ea01e43db83c10f55025e03a807900ee0c5c0cd8d1b0bc21ecc10f813f0ada134c212879a8017006403c80770d0a025c18b8d1b0016178204bc5970f9101c600486fe807f002437f8029007e01d403c80710302179c33e83090ea901c6014810500ea01e439a817f0ef900fe0828747020a00a4004807500f201dc0c085e70cfa064c18487b301aa34e43db4029820a00a422784510ef21ddc3c0802b80f201cc4724029807e00a403a8077005606042f385f11c1a39941d1809700e21f2c3ba8e19089e087c2b380a3053206b42c040a384560c8410b844505c21bb427c4097807e00ac0c085ed0cc217c403c8073030601c4228879080e3156c2c0402b807e002403c807300561144382870f0ab601c438986e7030501c6004802908a21c14387803f00f238641a0821e8057002401f8701005618f437c8e5f0e11018e2af86de807f11343ac402b8012041403a80770e020e8c381402988a200a43b1807900ee0c5c358866304421d22014c02908a200240158711089a113c3e0879f03021574173402b805601e403b844d1a721ef2015c009003201e401587090e261c1423686f30262087c20884d3035619a409c870e805701e403b81810bda17c4353803e805311440828777089e11343bc877f03ea1dea00cc0190ab61f3200cc2e7005204143c380090e2a01d4039844f0f420b2400c402980121c5408287870f7200a40c087c3005611543d0402b80ea01e409f867d05361f32014c07500f2179c33e843d07ce1eba004c0090ed500663a0800501da1c9a004c10508b2114c3aa800900f21d64399875308d2157c16140099d6e1d0c004874705de01e41718af300ea01dc04b40098e8e0024231807500f201dc3a183a3059e18ec29f8685087e114c3aa400b9d4a087a004c743001201dc03a800b0ad20b3c3a3400b8ef6002403b801905c60bbc6e24009801200a400c800b043e00ac03980771d4a0bbc61185831a5212146e0403f89da14e42c0402b8e8e0b8c3a1400b8012002c014807500ee11b42b387710b121dea005c4b308e60064005802b05de161403b8d2915da00fc6e08485014500ae0398077144212d460b85851e52308a00cc00b0032114c0a7401989e60024546822f005623f2005c00900e209ac00480711a5601d400c8235005606dc5d4821f08e6018c05481e300ea3414005846d028102a60f18d2b00ea02a425a858519cd02a60f180750b0a33ea031cd1919e612d4685401980e2002403a807309e600645f8803f01510066038800900ea01cc0318a6f04b6037c5508019052213645f9839b08ed018e03884f3001201d4039806317de02a67408a8d0a6e136479b406380e213cc0048d2b00c61ef42ad80a280c701d4039848500c602a4546853709b23cdc5f140a988da1eb2031c481079602ac054877708d2018c3be40ab8e5a018c234872e815301cc03b82410c3a187c706819308a20dec5d4823b0201028e03a80770efe261404bc5a5074501c603a807719f20614004807500ee335c014848519ee00fe1cd80d907ad00a603a807300ee1dfc4c28731074618e43108240801701d403c80770efe26143e083a30da613aa004c09700521564039807900ee30a4038800905e630d2004c079005201cc04b800901463162004c09700e601e401480710ab23a6c61a845302a62f6c0a28c5502821024625834b00e601e40058009015202ac25984c5183600fc0f440a3828a0652014c14500e2114c04b80290146061403980771d36308c22f807700e606140a98bd7185a3a3451084090281028e03882ef012e051408e402980e2114c181845f028a01c4229809700e63a34630837d005206940a98a39035e05040e28c4f188a028c0e48dcb0efd07260c9868d18cd07160a080730b0a31442048be0835f01cc61d8c3317b2) (q (ReplayFast.packedGroup 6 0x24fc4a680e112c60f3402a895c81c324fc752895d04c6257a038c9cf00e203845428829057d038603a8a6680e301d44d989cf0652004c06f870b10621f840388ccf1079037e019840f01fa163a06cc005019b004c43e40c9802600a205ac013110d009619580248167158c0dd40af9d3232e2055cebf0355002600480e08007002400140578012015a04bc0090b7902364f184171399022e07381b0810334bc4f840799f0a04ba039c3cd14f501960328c9b039e321a032c1d70c1100fe16b8c26807b2a3c31a402b864e0992009c02b08fe00f4064801312321ed42b68921067e28fc01f80af08ae115448a89170826039201fc44d0055004e0fb82a300f200ac00081f70f6a10ac06a856d007e004c4e389b90826019409a401383ee00ac01f80d5085600040098339067e01cc17785a7065d01ce0fb803f08560202009c1f7005600fc3da856d0856000400980b300e6020674c87b50a9e10ac0914073805626443da856d05de24dc1a58b8d03fa364a009c1f7005600fc3da856d0166004a01fc5dd011a3c0421584e3099e3eb2009c02b0f6a15b41a5802b085617740fb801303fa022c29a81e0802700ac3da854b01aa10ac2ee800103ee2eac5b7841303f21d3c5ae803f1d6a00741ba810f020e228c3b081a90026042201fc2ef01ee2e32015c03d0056020406a803f13c226d475289dd0ace276c19489c31aa20aaa01fc03d0102035404b802b007e266c4c789971d4a0ca40ac403f807a020406a803f005601cc4de89e90146272a039c0d51d4a01cc4f289c71372028e20b8219192901ce06a807305e226dc0f889c480e703542288611133e268405a8230807f00fc040803d0056035405189e1136a3a944ee856713b6270c6a880730155028e01e808101aa00fc04b802b08d2028c4cd89bd083a0f8c36089ad13d2151c334868f1646117c40e40a3807e00f404080971d4a11a406a80a3132227144d8841d06520f8c36083f5134219a422f868f1646204a051c41707ce028c4f28999137208642a340a38ad2105c19f8969042619e44c7822d132d020604b803d0ae202040158913058e2494752892101462464109803e81473a94490891f123209742288914812f00f42b8808100560004019891d124a10a47528919122e2484131891e807b07dc03c82b9007900ae01580010ac602044938075014500ae0fb802b121601e2015c02b019a036404b40a38146247206cc0cd0056035448e8913123e156c631845d0ff503562d58e6c819b033406a89db1cda05f42b689dc81ab105c4e2855b1cda15b411b89c6819b03341e6841d136e156c28740cd805624744ed89b5065203aa04bc097014603344cb89c5136e0c3413b88af130d03361e6855b04de0d544d840a3922e09bc48f4081807a00ae06480cd00ea00ac75280810eb627144db807113c9020606480cd00ea00ac7528033081e06fc140808111b2271c23680a28103092c39488d100e2233a015c0cd01920a8c01580750102272c4de81f508a226b2066c0c9056a265c066899b02fa09bc4cc8807131d033615a80c9132e1d147528999132201c412e898f08b62632064c2a303ee02a4166844d056a02a415181f7059a26443da856d13320cfc01f84710ac2265c0558455131d02ae2098e92815300cc20780750856025e4da808f9406276a01ec2a303ee00f4015890a8103157c2894075885200ca01ec9eb037e114478589ae805700ac01981f7001600ac0198563007a105c20989e308aa26fa01ec1f7005600cc2b1803d010226fc22a802b0066158c01f89e308ca01d423a8e4c80eb00ac01981f700e902060fb802b0066158c047803c805700fc207802b085210ac04089db123a26d44e181bf065232540cf866d102e1a2c05440818102025c4e289cb04de26c204bc1ad08ca025c055851313d102ae0558513137902ae0df846506220ca464a813d0cda26b422f868b103a02a625785450ce1025e48b89250622247a040cea50102119404b8917124231ec48f40979d4a020423283e7035a025c4dc89b709323b142a48675054a16e41b340979d4a020413989e50eb601c2040c9c5138e24644d881bf065212641f186c5095d00ae0fb8081012e00ac207807589be0ae44f581f700ea002c054828102e502a601f8465037e028e2af8afb044a29140d9834f0191025e0fb80810572109c4df800b011f09cc4f5408183ee01e62b1803c805707dc2b18079050200ac0dd89eb010200ac03c81f70ac6278c14081bb03b600fc005846508ea362a015c03f08563a8c6df8073005501e601f807908563a8c6df802b066e213c0be859c805707dc664802a80f3158c4fb81f70ac627ac01e81bf00f2278c040c427137e281c005407983ee2b5c1e68895001501de4b083c9098219b203ac0ff13c501ce2348471138500ae6dc81f90056362a01fc03f00e6276401989d10002246c0df84291382281c4d94073807e0ae4000891a80e30024183403f83ee264c15d80ed13a201c44e7842b007e1ed2038c1f713260aec07680711d4a274c15a891b00e6153c4e082af01f6044c13b89b280e7274473689b3065208c44e0407193a2264c0fb82bb01da275c0be89d30ada1ed473689cf04de26ca01fc56d13a618444d1803f08ae273a01fc56d13a6270419f847f082e2a4423a830e805739e404740298ac6) (ReplayFast.packedGroup 6 0x1ee0de897b00fe06f403d824f030501ee22c814900fe06f44ef86cb0cde074c03d819280ff02c40de897a80f703f4043407186d21fd400740639d621aca016c6b318d6393a014c01d18de2f3c00ec1c900fe00b4031802900e208ac00e81511e4a0484150807b031604640f2407f805a018c014807104562af4090825f1ba6062c10580cf025d00b60318029045605945e982d905ba13bc150802d1ce601fc05b8ca303a901fe55e8cb7151a01fc051402d84560b6414f82a102ca0b7403f8091014e052c04d80950059026e04d801b0ed1029e5e981d11ce5024611582d905420b74048816480e308ac03f80710aa60a8427d80d905ba03140538091816e024465181d710750316115855309ee0a7c14c807f157a2a3465b8e73018e028e14980a30189031e05b827b018e077a062c553151a08ac27d81d1052603140a540d9845601c42a984f709f601fc2fa8f9103a203840538abd196e0c6c05180c585fa064465e40a788b60532038c22b042e374c0904029829e06ec06281150936156c014800502b2343c36f86e50d4e3834053807101c100a608a849b0ab6192c34581bd02b233d401440c5837604540a7849b0ab6018c11c864b0dbe1b942c086a70b463834314866b0be2140c2748db5042a06f40ac81cf033a029c07e82a90386031417082dd026e09440af860302ea0bec0d283ab0a5503162ad86b50a7e14ea053c545052a15040b04083879a047203ec1151d0601f40fb80b280fb0a1c0d88102804b117c22c8115010601f40e0845d028a0604478802480fb117422f8459022a020c75b8929030606bc0a986b30cda1a2c03e888b0201020e031817280fb0454002815301b20f8c22f817d000a24740a9841d0cb101c61b586a507ce064a031c45901b2072408e845f00c601c40a7807d02ba10dc0c2407d829e045424d855b104e058c413852507ce15a408986f10d561b1c47784e880e3045429280630ab608ac190807f05ba01c414c82e10342056419986e280c7018c03e801304f2050203ec1c900c604ec09b845f00fa056422e811502ba029c4da83e3034e0d0c35c814f028e14a203ec6e300c70724062807d02b204dc0418bd309fe018a041c137022a156c170808280fb072403e8299018a068c07740c588be0312031c80300c5021e1f083f8808f115c064820304f2045424c8459008e05cc07b841f02e6021c0c040b18652045200cc11108b2006400284550161006622a845900020444009801902b5040e084810302022ce40ad400f86f2003a0a5c14b001d075e1bd800e83ab111400740bd817a05120e8c5df03fd06de0098f72833f004c0cf419d854625ea0b0c4e90bf21662095c1c10229044e0b0846d118e3acc0db84ff0eae053a06ec1d30225005629a80dd077e005400985790afe153c096842908563eb418c82b1059a0d5443d403990f2002443f40279b2a145a00ac013002a00cc75285bb085210ac7a9812b025a3b2c0ce83851106004c43d833f198e009c69b8c85007230fa0ceca651c2d005606e806f002a06720e7c85b022505fe0be81c102fd053650a814c837b004c0de41c9850209f42e6827d05060a041ba8e84838b282c08a41a9889e06a20dfc563109103162b180c4837b158c18e40718ac601c2058c563016100662b18018811b158c04640478ac6011a056c563015906ee2b182588373158c14240a58ac602920dbc563045106c62b189c8835f158c6a640a78ac6029a0d5c56303cd06a62b189308287158c0a141a58ac61e120cfc5630581066e2b18a62832b158c55341938ac627320c2c563152d060e2b189588303158c4d7417f8ac6239a0bec5631275058e2b18a3682c3158c52b415d8ac6291a0adc5630fd105662b1892682a7158c4a5414f8ac627d20a4c563133905162b189be8283158c45e413f8ac623d209ec563120d04ee2b18acc8273158c4f141318ac6262a091c563140104762b189f68227158c412410f8ac62232084c5631131041e2b188fa820b158c45841038ac6218a080c56310e103fe2b1883881ef158c40f40ed8ac62292075c563105d03963f8882c81c3113c00740c593ee27d441389ae809f013c1d980c481b3114c007408388d2352c36f853f12e9020622b860480ef11440074055802621ca007c00f0106264a007c0d90102003c02a8ab714ce01dc5424055801e004c14388b4801f0204009800f01b2038414388b3078e0152070c0e501c203641c2800f07aa0c9c19680eb006636fc70d884f067618da02ac013113a015445340eb81ca038406c83270026003c4da88b3155e333c03b8947138d039600780d9078e0f24557400f88b2003a06cc0d908be003a06cc08101c200cc2078a23140628ea066c15b05fd028e081821d151a148204bc65b012d020e0078459010226cc4e889cf01462702040c45d001d01c627f85050101003e06c891b00e203643ff800f019a10ac5f587b50ada275c17b89d2801f274407080e50106004c4e7887d1382003c05189b281cb01c44c9408393ae273c0418815130601b44e0408381c220544e7808313aa275c06c891b0abe3afc3788eb31381020e06c891b00e2264c4e8801310fa157c68786cb0d1617bc337808315d6274c0ee85931365020e0dc82a7038231cc4698083157903862b189d880e3158c4ec80330856036403a89cf00e2))) (q (ReplayFast.packedGroup 6 0x2c0008005022224740158287002224f44ab802112a10046005800102222474008802b050e01cc66780050066103c011803b125a00b449a403b80160004088891d004600ac66780050066103c01d8949044e25da01dc00b0222000448e83c700160004088891d004600ac66780050066103c23683010912018c4a2402b8026002c0118005002200cc207800110ce21ac434886d0d6619b4345802b1d4a23a4437402b80160014000886902222474010888680470044000800500561052008c45f002200040118041007625c2020cea5001500ee0088001000a06b44a88943057a143c00c83cd1239008e0088001000a250c005801100022544402896d01320cfc011800b07c200cc207846d017e19d433b86690cfe1a441fb815700ed0096088800a80230044143800100262192011c11112390046005800102222474008802100160004002893d0066103c138402180160f34019840f06520f945c7401180160004088891d000a00cc207895712920f8419483f50436199c4918e0d002201dc400807101c50046005800102222474002894906520044019840f12ae0f841fa866d0d3a195434584dd12ee07dc2b5833f093234441b18365096e12ec257846b08de0f3c01a825700ad00460058005000225244ab8033081e3a8c2bc89770ac23a2a003cb8316e62ca40db8b3a800b01d40054003879a0042000c0490016017406a805301e2046c00980410046011400180210696001c094800114ca117c1d28024800301741a58003008a0104050800b00ba01140208021069600140298003000e04a415980c300020354078811b00260ee4793845f004b010401180050c3600ec3ef88510fb9000e00580d500a6000c7a881248007002c02e8349000a0004022804d01aa014c32280130082008c06180b702de0634196806701d20984146806500ee0e743eb8047004a013c4518d99172a37cc69980f90005019e00580d507420cb202ec00b00020014752831b00430084029404d80a601741598fb30186013202ec00500a6039c061802080ab22a415e89b480a7014c02a840f008a04ca02ac00b0046001400980d500020104022812f01f6043402a88a90ea226d202ac00500aa171c74b899080ab263c0cb87dc80a7008c00280130082014c005800500260354011887b10fe104443c405390fe172c43d4051830e385a026c00501150126000804880470104005804500021ed42b6842b00460bbc00980d5000a115c19683b91bce2e2c1ac834b1bc1012601182ee804b002c01282b2808f0014238846911510116002811e8077000401182ef000a00ec30d80130fc501060118001000a0152011c0410016008c2ee403d8016134c1a54023804600f475a812701e202ba011c03d008204cc01e8299055a3ad40288001000a39c4011404180163ad4012c0d501f6009201ec00b1d6a03ec2ba800b0f6a10a4012c013000200141518875038e21fc13b88788037002c2bf800b0af6153400d83ff005e04d200dc45508b6006c012800b0afe1fdc014c211167d00960058beb07a9006e22a845b0036002c019857f0a6a02e200dc00b003600742b68ecf167d00762bd800a8037115422d801b004a10040228347003900960248178803b002c00d805315ba0f5429a85770099003e73e800b8052011c0a1800b022a156c1b586e5032619dc1f3807c801701fc005800f004a010408a82a308b20adc01e8ab08017002c036815901c2003c03682b708e20f9c03d8131003a05cc1b5811501ba05240e0805d0ab6108c78a864b00ce1bbc0bd82e50c420c141d981b511920914272836f010a025a03dc00f00da0adc1628041008e327406e406d8016003c00980051d56043c05280e1020a32740ad400f801e00a622a800a801f064c023800f005205642af81390286020c327404781c2002a007c287008e01b40148ad700f6053c66e8369001e064c0a182c280f70a0401480b3038901b6014828700f5011e014806d008e080c0a78ad70016159c28581a90ddd01b6005845b00d901f6046840a80db002c22a809100da0d3426d81ab07aa080c719833f032a1414185406d80da129c00583e91d82045418f8203191e1a2c0148ad70c9501b6005845500fa0ddc0eb8345028601b414081ab03d501b6005845d08aa01f41bb81d7068a050c239801b0406027c04881ab1c6201b462d407d814e0ddc101802900160f5422e8115093201f40d9832702fd01ee0098101020a05040d8855f06a901b619f80ac8053334c005c07b001600040ac400b80da00a40058985010e048a014c029029e157c75f86b905960252014c07b013603d4014409b8146002c2af813d0722026a051c12b0145002e005807b014f09e4064400b80f60064062814500f6157c32586610016006404a82bd08ae0e5c0b1400b801601ec00c80eb057a03fa036c07b00da02c415180c704f2029a063c55f052e1604315806d01620aa409580c5827e0af408340b1801601ec00c81be80db002c043809501d601b40cd409b80160a8c09f81b90ba6041a005c09b00f609e422c82a3002603b40a080090015029e009800b057a03b204dc09b014704542af864b0d1612c419481448137116408a81c1027e083c09e4095823a01ec048c2870191021e107811480ff06f40ac407b837a056403d8149037a25ec3718275056d) (q (ReplayFast.packedGroup 6 0xc4e283290065000e0058005000200340018007081e023c001840f08da002417a833f1a220ca44f4400993ca000c2078329005e0c52002c005000207dc0048329001e093c0e3400f8012000c006840f0002001419488f9138e092c13e88d08013000400589c50012276a000c00b003e00144da800f004e00040d68003081e02ac4d8400f803e002c4da800d0006103c4d889b905ea26f2006c02b000a009400a400580060084001840f000a003408b8022801700c4001c00b0002003c0118019002200b401e801d001a0cfc2a780030036001420983290b4e384a001c01900460cfc0098003082e11b471b803508f637c40c482db00710046005800f0032008c00b834b002100660098882802f002c01184170031003600988808017003400b800b005200b41088b0f018100a6005800d002e1b5c7b180c0801b0efc01b800d005200b201aceaf061d003601b800b0102003401f89dd005f0f344f7400d80160efc0408037063e00ec1a481f71a8a034c0208df102ea00bc0308bab001a08341048e371af636941d7803504aa015a020c00b006e0c7c040834900763a64017c02f1c7100ee01d8032807f0d3c19f80328077105c4ed8dc713b900ce4e389cb040e2712007c00f004a00cc6fe400380060b3201cc00310e5002e5f5800a806f1fdc00540338aee002a018c42b001500b62bf800a805715b4005402789b2002a012c4d700150086214800a802f002c00b8013003e00844dc80bd1d45008600b8001003e245c0d68021046626f413e89b70496233a00fc01f001500860058017000a007e214801a802f002c00f8013038e000443280170042247421587f7005500860098275038d007e013841300420f84009801e8043002c667800b004e0084016842b082600944f282f513b500b6013802b88260d2c717833f14062792013c0210046002c2ae8233138e1fdc2078a03138900961948947041e2772010c013004221ec010802504fa271441a88d0804b272c010c00b0826005c2ae83ef002600842ee8025004e08044f0402780161774209800104fa009c4ed8dcf04cd009e13a8016804b002c2ee8013007100860058413004a221c75288810042220a012c00b0826136426b89ef13d20086194802c803f216444040178006008400f8017132100860098003001615b43fe8874803f002c5778003003e26441a58e2f067e266200fc0031322104c4c784550006105c4ca40198016000c00081e10599005e0058003081e10a44c7899706521acc33686551c9e000c4cc40158af2002a008c33f09ba38e2002c01310f1000e00c8003000a0ca401289e8800b007c0108005002e006413c8015004e0042001c01704f2006400280150022000c012802794fa23cc1258a76804b007c010c0150022157c1e68021019a007a010c233138d000e00f80250016006400a80110066103c00180fd1806208c2a284af138a279417a89e88007002c00c8005002a000c019840f0042215401380e48043002c00a80030066103c1e6802110960c0441940258016007c00b8279002a000c0088033081e000401285c5039a009e33686670d1619cc0f78c8f1065009600580df0021007e054800a80330a1c00bc00b0026044443f800b0046004c00a8003002200cc207800510f2220c3ec806908da0cfc67e8da8802b002c6678ea5016a002c66780110abe00140098017002a0f340108355113500560058013002a333c002811100a9005e0058011199e000c00987e5000a228407e82bd1155005600c8003002200144da80fd102d001e2b38569138d000e00a845f004a0f5400f845f0176009473c80150026005c44380031086002c01980010252076c65b801302aa08e41238167000e02245f78c1d17ba06dc61540178016007c73c845f0176005c000801302aa001401982f9199e09e4106818f0fa204a41a5833504461c7c5df802b004e3132015c35718ba009e0188046803f007c01382ff005609240b4816b025e062c07982df1c2d00ae005803305fe009c00f80370252005422f845904f205540098005065a0f5417c802a806f05b4097803f0d2d007e005802704fe09e417f8033025a01bc00f809305ae1a5a013c00b08be0bfc12f8033004e010c06d812d02da37e402c40278016005417f845f004e044401b8c9704be0a3c002832d02aa0be476a8e411f0a004c015c8870772000c0154037802e005422f802507aa0bfc0138005065a002c0c7802503ee0554008855f00660be43e88129007601140208037008e30146a78d1d011207042878170808f16fc725817719a101065de8b11169e05dc0658199008217da022c02500020be41ae804514b22c145838b13090a373a022c5b5008318c40cf403b80220be4015803b16162d6c5d08b491c8605dc2428b4b0396070416a403b807600d40188c0c8077034403585ad0c66067a015cb9d1a76330c7108d72802f005c17f810b00f1009e06b809d002e012c03c401588be00541438023802621ea00fcf53129d005600580150222136400980050071005600585790a9e2b1417f825f05160c8c005811105fe0a042bc854b0516007c1438ea503e600040ed801516ce00141dc832d05f204bc085809d00a2016a00fc01f05d6009c02f401580160a2c17f8287050215e42a78ac500663d4c09680151bf2385c14e84308023) (ReplayFast.packedGroup 0 0x68001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23266 : (runProg 6 (evenMask 217) (s23266,get4 s23266 0) p23266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h88 h91 h94 h100 h103 h107 h110 h114 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23266 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4944,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z997 88),Z5549,(R u88 Z997 88),(R u88 Z997 88)⟩,⟨(R Z2186 u122 122),(R Z6939 u80 80),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3491,(R Z7789 u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5096 u27 27) u91 91) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 Z1223 88),Z5784,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2459,Z7139,Z2459,Z2459⟩,Z3737⟩,⟨⟨(R Z462 u12 12),Z5290,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1659,Z6714,Z1659,Z1659⟩,⟨Z2826,Z7367,Z2826,Z2826⟩,Z4067⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5422 u27 27) u91 91) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1921 u103 103),Z6823,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7554,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4985 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1048,Z5650,Z1048,Z1048⟩,⟨(R u36 Z2256 36),(R Z6969 u52 52),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3531,(R Z7813 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z302 7),(R Z5151 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1280 121),(R Z5807 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2544 121),Z7182,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3783⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5322 u27 27) u91 91),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1717,Z6752,Z1717,Z1717⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z7417 u80 80),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R Z4166 u114 114)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5455 u27 27) u91 91) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u110 Z1961 110),Z6860,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z3331,Z7612,Z3331,Z3331⟩,Z4583⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5034,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5732 u114 114),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u110 Z2325 110),Z7010,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3610,Z7834,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z328 71),(R Z5181 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5839 u114 114),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2651,Z7266,Z2651,Z2651⟩,Z3831⟩,⟨⟨Z621,Z5375,Z621,Z621⟩,⟨Z1777,(R Z6777 u52 52),Z1777,Z1777⟩,⟨(R u57 Z2941 57),(R (R Z7466 u52 52) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4307⟩,⟨⟨Z882,(R (R (R Z5473 u27 27) u91 91) u107 107),Z882,Z882⟩,⟨(R u36 Z2031 36),Z6877,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3386,Z7655,Z3386,Z3386⟩,Z4659⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5069,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5757 u107 107),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u110 Z2396 110),Z7047,(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3675⟩,⟨⟨(R u1 Z389 1),(R Z5262 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,Z6005,Z1553,Z1553⟩,⟨Z2719,Z7307,Z2719,Z2719⟩,Z3874⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5393,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u36 Z1836 36),Z6801,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z3018,(R Z7499 u52 52),Z3018,Z3018⟩,(R (R Z4350 u27 27) u91 91)⟩,⟨⟨(R Z915 u114 114),(R (R Z5491 u27 27) u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u57 Z2086 57),Z6916,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3446,Z7769,Z3446,Z3446⟩,Z4913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4948,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1003 88),Z5600,(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨Z2207,Z6946,Z2207,Z2207⟩,⟨Z3500,Z7793,Z3500,Z3500⟩⟩,⟨⟨Z268,(R (R Z5100 u27 27) u91 91),Z268,Z268⟩,⟨(R u88 Z1227 88),(R Z5792 u107 107),(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7151,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3756⟩,⟨⟨Z472,(R Z5298 u114 114),Z472,Z472⟩,⟨Z1680,Z6718,Z1680,Z1680⟩,⟨(R u63 Z2834 63),Z7377,(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u71 Z746 71),(R (R Z5426 u27 27) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1928,Z6828,Z1928,Z1928⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7562 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,Z4515⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5015 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,Z5712,Z1054,Z1054⟩,⟨(R u76 Z2284 76),Z6976,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3566,Z7820,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z308 7),(R Z5158 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1313 u30 30),(R Z5817 u114 114),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u121 Z2551 121),(R Z7196 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩,⟨⟨(R u76 Z576 76),(R Z5346 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u36 Z1726 36),Z6759,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R Z7425 u80 80),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,(R (R Z4193 u27 27) u91 91)⟩,⟨⟨(R u65 Z843 65),(R (R Z5459 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1973 u118 118),Z6864,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3352,Z7618,Z3352,Z3352⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5040,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1105 88),(R Z5738 u114 114),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2339,Z7015,Z2339,Z2339⟩,⟨Z3620,(R Z7846 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z335 7),Z5204,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1464,Z5847,Z1464,Z1464⟩,⟨Z2661,Z7278,Z2661,Z2661⟩,Z3837⟩,⟨⟨Z635,Z5379,Z635,Z635⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6785 u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7474 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4327 u27 27) u91 91)⟩,⟨⟨Z888,(R (R (R Z5477 u27 27) u91 91) u107 107),Z888,Z888⟩,⟨(R u36 Z2042 36),Z6882,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3413,Z7659,Z3413,Z3413⟩,(R Z4679 u114 114)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5078,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u71 Z1172 71),Z5766,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u63 Z2404 63),(R Z7069 u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3708⟩,⟨⟨(R u65 Z415 65),(R Z5268 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1581,(R Z6329 u80 80),Z1581,Z1581⟩,⟨(R (R Z2741 u54 54) u61 61),Z7324,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3878⟩,⟨⟨(R u110 Z687 110),Z5399,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1871,Z6805,Z1871,Z1871⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7533,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4362 u27 27) u91 91)⟩,⟨⟨(R Z943 u27 27),(R (R (R Z5496 u27 27) u91 91) u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u121 Z2117 121),Z6923,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3452,(R Z7774 u52 52),Z3452,Z3452⟩,Z4919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4956 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1015 88),Z5613,(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨Z2243,Z6953,Z2243,Z2243⟩,⟨Z3506,Z7798,Z3506,Z3506⟩⟩,⟨⟨Z285,Z5138,Z285,Z285⟩,⟨(R u88 Z1232 88),(R Z5797 u107 107),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u110 Z2481 110),Z7162,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3760⟩,⟨⟨(R u76 Z481 76),Z5305,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1695 65),Z6726,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2843 63),Z7385,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4107⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5434 u27 27) u91 91) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1946 u46 46),Z6851,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3318,Z7597,Z3318,Z3318⟩,(R Z4531 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5021 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R Z5718 u107 107),Z1072,Z1072⟩,⟨Z2308,Z7001,Z2308,Z2308⟩,⟨Z3583,Z7824,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z317 7),(R Z5163 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5821,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7222,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3808⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z5366,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6765,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u88 Z2911 88),(R Z7457 u80 80),(R u88 Z2911 88),(R u88 Z2911 88)⟩,Z4227⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5464 u27 27) u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),Z6868,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3372,Z7622,Z3372,Z3372⟩,Z4623⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5045 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),Z5743,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7021,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3651⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5854 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2665,Z7284,Z2665,Z2665⟩,Z3858⟩,⟨⟨Z650,(R (R Z5384 u107 107) u114 114),Z650,Z650⟩,⟨(R u36 Z1820 36),(R Z6789 u80 80),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2961 121),(R (R Z7481 u52 52) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4334 u27 27) u91 91) u107 107)⟩,⟨⟨Z901,(R (R (R Z5482 u27 27) u91 91) u114 114),Z901,Z901⟩,⟨(R u36 Z2049 36),Z6895,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3424,(R Z7671 u52 52),Z3424,Z3424⟩,Z4711⟩⟩,⟨⟨⟨Z194,Z5086,Z194,Z194⟩,⟨(R u88 Z1212 88),Z5772,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u63 Z2413 63),(R Z7076 u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3715⟩,⟨⟨(R u65 Z424 65),Z5273,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6569,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2761,Z7328,Z2761,Z2761⟩,Z3882⟩,⟨⟨(R u7 Z707 7),(R Z5405 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1895,Z6812,Z1895,Z1895⟩,⟨Z3071,Z7540,Z3071,Z3071⟩,(R Z4387 u107 107)⟩,⟨⟨(R Z967 u91 91),(R (R Z5501 u27 27) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2145,Z6929,Z2145,Z2145⟩,⟨Z3458,Z7778,Z3458,Z3458⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4960 u27 27) u91 91) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,Z5628,Z1032,Z1032⟩,⟨Z2248,Z6963,Z2248,Z2248⟩,⟨Z3522,Z7808,Z3522,Z3522⟩⟩,⟨⟨Z294,Z5146,Z294,Z294⟩,⟨(R u121 Z1268 121),(R (R Z5802 u107 107) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2509 57),(R Z7172 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨Z491,(R (R (R Z5318 u27 27) u91 91) u107 107),Z491,Z491⟩,⟨(R u65 Z1703 65),Z6748,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2858,Z7396,Z2858,Z2858⟩,(R (R Z4131 u27 27) u91 91)⟩,⟨⟨(R Z779 u12 12),(R (R Z5438 u27 27) u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u110 Z1952 110),Z6856,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z3322,Z7602,Z3322,Z3322⟩,Z4559⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5027 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,Z5725,Z1076,Z1076⟩,⟨(R (R Z2318 u46 46) u61 61),Z7005,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3594,(R Z7828 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z321 71),(R Z5172 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1409 28),(R Z5826 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2635 u52 52),Z7259,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3827⟩,⟨⟨Z605,Z5370,Z605,Z605⟩,⟨Z1765,Z6773,Z1765,Z1765⟩,⟨(R u57 Z2935 57),(R Z7462 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4275⟩,⟨⟨Z864,(R (R Z5468 u27 27) u91 91),Z864,Z864⟩,⟨(R u7 Z1995 7),Z6873,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3378,(R Z7630 u52 52),Z3378,Z3378⟩,Z4643⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5051,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5753 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7026,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3661⟩,⟨⟨(R u71 Z364 71),(R (R Z5217 u27 27) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5864,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2710,(R Z7298 u80 80),Z2710,Z2710⟩,Z3863⟩,⟨⟨Z654,(R Z5388 u107 107),Z654,Z654⟩,⟨(R u36 Z1827 36),Z6794,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7495,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4343 u27 27) u91 91)⟩,⟨⟨Z911,(R (R Z5486 u27 27) u91 91),Z911,Z911⟩,⟨(R (R Z2079 u100 100) u103 103),Z6908,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3430,Z7675,Z3430,Z3430⟩,(R (R Z4906 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5092 u27 27) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 Z1219 88),(R Z5777 u114 114),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨(R (R Z2451 u103 103) u127 127),Z7088,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3721⟩,⟨⟨(R u65 Z431 65),(R Z5281 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,Z6589,Z1606,Z1606⟩,⟨(R (R Z2769 u118 118) u125 125),Z7340,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3886⟩,⟨⟨(R u7 Z716 7),Z5412,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1905,(R Z6816 u52 52),Z1905,Z1905⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7547,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,Z4431⟩,⟨⟨(R u28 Z972 28),Z5532,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2161 u46 46),(R Z6933 u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3472,Z7782,Z3472,Z3472⟩,Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4945,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z999,(R Z5572 u114 114),Z999,Z999⟩,⟨Z2194,(R Z6940 u80 80),Z2194,Z2194⟩,⟨Z3493,Z7790,Z3493,Z3493⟩⟩,⟨⟨Z247,(R (R Z5097 u27 27) u91 91),Z247,Z247⟩,⟨(R u88 Z1224 88),Z5786,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2461,Z7142,Z2461,Z2461⟩,Z3738⟩,⟨⟨(R Z464 u12 12),Z5293,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u1 Z1663 1),Z6715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2827 63),(R Z7368 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4071⟩,⟨⟨(R u7 Z725 7),(R (R Z5423 u27 27) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1923 u103 103),Z6824,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 Z3228 63),(R Z7555 u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩,Z4455⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4987,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,Z5709,Z1049,Z1049⟩,⟨(R u36 Z2259 36),Z6973,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3533,(R Z7815 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z304 7),Z5154,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1288,(R Z5811 u107 107),Z1288,Z1288⟩,⟨(R u121 Z2547 121),Z7185,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3786⟩,⟨⟨(R Z519 u27 27),(R (R Z5323 u27 27) u91 91),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1720,Z6756,Z1720,Z1720⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z7418 u80 80),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,Z4170⟩,⟨⟨(R u1 Z817 1),(R (R Z5456 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1963,(R Z6861 u52 52),Z1963,Z1963⟩,⟨Z3335,Z7613,Z3335,Z3335⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5036 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5733,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u110 Z2328 110),Z7011,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3611,Z7836,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z330 71),Z5183,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5840 u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2656,Z7267,Z2656,Z2656⟩,Z3832⟩,⟨⟨Z623,(R Z5376 u114 114),Z623,Z623⟩,⟨Z1782,Z6778,Z1782,Z1782⟩,⟨(R u57 Z2945 57),(R Z7468 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4315 u27 27) u91 91)⟩,⟨⟨Z884,(R (R (R Z5474 u27 27) u91 91) u107 107),Z884,Z884⟩,⟨Z2032,Z6878,Z2032,Z2032⟩,⟨Z3388,Z7656,Z3388,Z3388⟩,Z4667⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5071,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5759 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2401,Z7059,Z2401,Z2401⟩,Z3677⟩,⟨⟨(R u1 Z392 1),Z5263,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 Z1557 63),Z6213,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2731,Z7314,Z2731,Z2731⟩,Z3875⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5394,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6802,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7500,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4355 u27 27) u91 91)⟩,⟨⟨(R Z916 u114 114),(R (R Z5492 u27 27) u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u57 Z2089 57),(R Z6917 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3447,Z7770,Z3447,Z3447⟩,Z4914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4952 u27 27) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u88 Z1008 88),Z5601,(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨Z2210,Z6947,Z2210,Z2210⟩,⟨Z3501,(R Z7794 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z269,Z5111,Z269,Z269⟩,⟨(R u88 Z1228 88),(R Z5793 u107 107),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7152,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3757⟩,⟨⟨(R u76 Z477 76),(R Z5299 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1689 65),Z6723,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2836 63),Z7380,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4089⟩,⟨⟨(R u71 Z748 71),(R (R Z5429 u27 27) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1931,Z6848,Z1931,Z1931⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7564 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4519 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5017,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1058,Z5713,Z1058,Z1058⟩,⟨(R u76 Z2287 76),Z6977,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3570,(R Z7821 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z5159 u107 107) u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1322,Z5818,Z1322,Z1322⟩,⟨(R (R Z2581 u52 52) u54 54),Z7209,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3803⟩,⟨⟨(R u76 Z581 76),Z5348,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1729,Z6761,Z1729,Z1729⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),(R Z7428 u80 80),(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,(R (R Z4195 u27 27) u91 91)⟩,⟨⟨(R u65 Z845 65),(R (R Z5460 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),Z6865,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3353,Z7619,Z3353,Z3353⟩,(R Z4607 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5042 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1114 88),(R Z5739 u114 114),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R Z2347 u125 125),Z7016,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3627,Z7847,Z3627,Z3627⟩⟩,⟨⟨(R u7 Z336 7),Z5206,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5848,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2662,Z7280,Z2662,Z2662⟩,Z3839⟩,⟨⟨Z641,Z5380,Z641,Z641⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z6786 u80 80),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2955 121),(R (R Z7477 u52 52) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4330 u27 27) u91 91)⟩,⟨⟨Z891,(R (R (R Z5478 u27 27) u91 91) u107 107),Z891,Z891⟩,⟨Z2044,(R Z6883 u52 52),Z2044,Z2044⟩,⟨Z3415,Z7661,Z3415,Z3415⟩,(R Z4683 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5079 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1175 71),(R Z5768 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2406,(R Z7073 u80 80),Z2406,Z2406⟩,Z3710⟩,⟨⟨(R u65 Z418 65),Z5270,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1582,Z6425,Z1582,Z1582⟩,⟨(R (R Z2743 u54 54) u61 61),Z7325,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3879⟩,⟨⟨(R u110 Z696 110),Z5401,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1879,Z6806,Z1879,Z1879⟩,⟨(R u57 Z3032 57),Z7534,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4363 u27 27) u91 91)⟩,⟨⟨Z950,(R (R (R Z5497 u27 27) u91 91) u114 114),Z950,Z950⟩,⟨(R u121 Z2126 121),Z6924,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3454,Z7775,Z3454,Z3454⟩,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4957 u27 27) u91 91) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1020 u92 92),(R (R Z5619 u107 107) u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z2244 36),Z6954,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3517,Z7799,Z3517,Z3517⟩⟩,⟨⟨Z290,Z5141,Z290,Z290⟩,⟨(R u88 Z1233 88),(R Z5798 u107 107),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u110 Z2491 110),Z7164,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3762⟩,⟨⟨(R u76 Z482 76),(R (R Z5314 u27 27) u91 91),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u65 Z1698 65),Z6728,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2848,(R Z7386 u52 52),Z2848,Z2848⟩,Z4111⟩,⟨⟨Z772,(R (R Z5435 u27 27) u91 91),Z772,Z772⟩,⟨(R (R Z1948 u46 46) u54 54),Z6852,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3319,Z7598,Z3319,Z3319⟩,Z4535⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5023 u107 107) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1073,(R Z5720 u107 107),Z1073,Z1073⟩,⟨Z2310,Z7002,Z2310,Z2310⟩,⟨Z3585,(R Z7825 u52 52),Z3585,Z3585⟩⟩,⟨⟨(R u71 Z318 71),Z5165,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5823 u114 114),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2613,(R Z7225 u52 52),Z2613,Z2613⟩,Z3818⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z5367 u114 114),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6766,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u88 Z2914 88),(R Z7458 u80 80),(R u88 Z2914 88),(R u88 Z2914 88)⟩,(R (R Z4255 u27 27) u91 91)⟩,⟨⟨(R u65 Z853 65),(R (R Z5465 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),Z6869,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3373,Z7623,Z3373,Z3373⟩,(R Z4627 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5047,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),Z5745,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7022,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3653⟩,⟨⟨(R u7 Z343 7),(R (R Z5214 u27 27) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1484,(R Z5857 u114 114),Z1484,Z1484⟩,⟨Z2697,(R Z7285 u52 52),Z2697,Z2697⟩,Z3859⟩,⟨⟨Z651,(R Z5385 u107 107),Z651,Z651⟩,⟨(R u36 Z1822 36),(R (R Z6791 u52 52) u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2962 121),(R (R Z7484 u52 52) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4335 u27 27) u91 91) u107 107)⟩,⟨⟨Z902,(R (R Z5483 u27 27) u91 91),Z902,Z902⟩,⟨Z2054,Z6898,Z2054,Z2054⟩,⟨Z3425,Z7672,Z3425,Z3425⟩,Z4716⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5088 u27 27) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 Z1213 88),(R Z5774 u114 114),(R u88 Z1213 88),(R u88 Z1213 88)⟩,⟨Z2423,(R Z7077 u80 80),Z2423,Z2423⟩,Z3716⟩,⟨⟨(R u65 Z427 65),Z5274,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1603 u127 127),Z6577,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2764,Z7329,Z2764,Z2764⟩,Z3883⟩,⟨⟨(R u7 Z710 7),(R Z5406 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1897,Z6813,Z1897,Z1897⟩,⟨(R (R Z3092 u52 52) u64 64),Z7541,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,Z4391⟩,⟨⟨(R Z968 u91 91),(R (R Z5503 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2151,(R Z6930 u52 52),Z2151,Z2151⟩,⟨Z3469,Z7779,Z3469,Z3469⟩,(R Z4931 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4961 u27 27) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R Z5632 u114 114),Z1044,Z1044⟩,⟨(R u36 Z2250 36),Z6965,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3524,Z7809,Z3524,Z3524⟩⟩,⟨⟨Z295,(R Z5148 u107 107),Z295,Z295⟩,⟨(R u121 Z1270 121),(R (R Z5803 u107 107) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2512 57),(R Z7173 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩,⟨⟨Z493,(R (R Z5319 u27 27) u91 91),Z493,Z493⟩,⟨(R u65 Z1704 65),(R Z6749 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2864,(R Z7405 u80 80),Z2864,Z2864⟩,Z4150⟩,⟨⟨(R Z780 u12 12),(R (R Z5440 u27 27) u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1954,Z6857,Z1954,Z1954⟩,⟨Z3323,Z7605,Z3323,Z3323⟩,(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5030 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5726 u114 114),Z1082,Z1082⟩,⟨(R (R Z2319 u46 46) u61 61),Z7006,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3595,(R Z7830 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z324 71),Z5174,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1412 28),Z5832,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2637 u52 52),Z7261,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3828⟩,⟨⟨Z609,Z5371,Z609,Z609⟩,⟨(R u36 Z1768 36),Z6774,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u57 Z2936 57),(R Z7463 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4279 u107 107)⟩,⟨⟨Z875,(R (R Z5469 u27 27) u91 91),Z875,Z875⟩,⟨(R u7 Z1996 7),Z6874,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3382,(R Z7632 u52 52),Z3382,Z3382⟩,Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5754 u107 107),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7028,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3663⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z5220 u27 27) u91 91),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5866,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7299 u80 80),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3866⟩,⟨⟨Z657,Z5390,Z657,Z657⟩,⟨(R u36 Z1829 36),Z6798,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7496,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4345 u27 27) u91 91) u114 114)⟩,⟨⟨(R Z912 u114 114),(R (R (R Z5488 u27 27) u91 91) u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z2080 u103 103),Z6911,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3441,(R Z7676 u52 52),Z3441,Z3441⟩,Z4908⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5093 u27 27) u91 91) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 Z1220 88),Z5779,(R u88 Z1220 88),(R u88 Z1220 88)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z7089,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,Z3722⟩,⟨⟨Z440,(R Z5283 u107 107),Z440,Z440⟩,⟨(R u28 Z1612 28),Z6661,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7363,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4052⟩,⟨⟨(R u7 Z719 7),Z5413,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1914,Z6817,Z1914,Z1914⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7548,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,(R Z4435 u107 107)⟩,⟨⟨Z973,(R Z5533 u107 107),Z973,Z973⟩,⟨(R Z2162 u46 46),(R Z6934 u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3475,Z7783,Z3475,Z3475⟩,(R (R Z4937 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4946 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1000,(R Z5575 u114 114),Z1000,Z1000⟩,⟨Z2196,(R Z6941 u80 80),Z2196,Z2196⟩,⟨Z3495,Z7791,Z3495,Z3495⟩⟩,⟨⟨Z261,(R (R Z5098 u27 27) u91 91),Z261,Z261⟩,⟨(R u88 Z1225 88),(R (R Z5790 u107 107) u114 114),(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨Z2463,Z7145,Z2463,Z2463⟩,Z3739⟩,⟨⟨(R u76 Z467 76),Z5294,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u1 Z1672 1),(R Z6716 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2830 63),Z7369,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4079⟩,⟨⟨(R u71 Z742 71),(R (R Z5424 u27 27) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1924,Z6825,Z1924,Z1924⟩,⟨(R u63 Z3231 63),Z7556,(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4461⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4989,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,Z5710,Z1051,Z1051⟩,⟨Z2280,Z6974,Z2280,Z2280⟩,⟨Z3534,(R Z7817 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z305 7),Z5155,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1291 28),(R Z5812 u107 107),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u121 Z2548 121),(R Z7189 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3787⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5324 u27 27) u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u36 Z1723 36),Z6757,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2878,(R Z7419 u80 80),Z2878,Z2878⟩,Z4178⟩,⟨⟨(R u1 Z823 1),(R (R Z5457 u27 27) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u110 Z1965 110),Z6862,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3341,Z7614,Z3341,Z3341⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5037,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5734,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u110 Z2330 110),Z7013,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3613,Z7843,Z3613,Z3613⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z5193 u27 27) u91 91),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1447,(R Z5841 u114 114),Z1447,Z1447⟩,⟨Z2658,Z7273,Z2658,Z2658⟩,Z3833⟩,⟨⟨Z628,Z5377,Z628,Z628⟩,⟨Z1791,(R Z6779 u80 80),Z1791,Z1791⟩,⟨(R u57 Z2946 57),(R Z7470 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4317 u27 27) u91 91)⟩,⟨⟨Z885,(R (R (R (R Z5475 u27 27) u91 91) u107 107) u114 114),Z885,Z885⟩,⟨(R u36 Z2035 36),(R Z6879 u52 52),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3390,Z7657,Z3390,Z3390⟩,Z4668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5073 u27 27) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),Z5761,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2402,Z7062,Z2402,Z2402⟩,Z3696⟩,⟨⟨(R u1 Z398 1),Z5264,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1562 63),Z6269,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2735,Z7320,Z2735,Z2735⟩,Z3876⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5395,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6803,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u57 Z3021 57),Z7506,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4358 u27 27) u91 91)⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5494 u27 27) u91 91) u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u57 Z2091 57),Z6919,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3449,Z7771,Z3449,Z3449⟩,(R Z4915 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4953 u27 27) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1009 88),(R Z5602 u114 114),(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨Z2212,Z6951,Z2212,Z2212⟩,⟨Z3503,Z7795,Z3503,Z3503⟩⟩,⟨⟨Z270,Z5113,Z270,Z270⟩,⟨(R u88 Z1229 88),(R Z5794 u107 107),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7154,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3758⟩,⟨⟨(R u76 Z478 76),(R Z5301 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u65 Z1692 65),Z6724,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2840 63),Z7383,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4095⟩,⟨⟨(R u71 Z749 71),(R (R Z5432 u27 27) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1937,Z6849,Z1937,Z1937⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7572,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,Z4523⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5018,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,Z5714,Z1067,Z1067⟩,⟨(R (R Z2289 u100 100) u107 107),Z6979,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3581,Z7822,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z314 7),(R Z5161 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5819,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7215,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3805⟩,⟨⟨(R u76 Z587 76),Z5363,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6763,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R Z7453 u80 80),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩,Z4211⟩,⟨⟨(R u65 Z847 65),(R (R Z5461 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),Z6866,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3355,Z7620,Z3355,Z3355⟩,(R Z4611 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5043 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5740 u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7017,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3642,(R Z7849 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5211 u27 27) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5850,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2663,(R Z7281 u52 52),Z2663,Z2663⟩,Z3840⟩,⟨⟨Z646,(R Z5382 u107 107),Z646,Z646⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6787 u80 80),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2956 121),(R Z7478 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4331 u27 27) u91 91)⟩,⟨⟨Z892,(R (R (R Z5479 u27 27) u91 91) u107 107),Z892,Z892⟩,⟨(R u36 Z2047 36),(R Z6886 u80 80),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3418,(R Z7665 u52 52),Z3418,Z3418⟩,(R Z4687 u114 114)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5082 u114 114),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u88 Z1209 88),Z5770,(R u88 Z1209 88),(R u88 Z1209 88)⟩,⟨(R u63 Z2407 63),(R Z7074 u80 80),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3712⟩,⟨⟨(R u65 Z421 65),(R Z5271 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1600 u91 91),Z6457,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7326,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3880⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5403 u114 114),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1893,Z6810,Z1893,Z1893⟩,⟨(R u121 Z3046 121),Z7535,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4364 u27 27) u91 91)⟩,⟨⟨(R Z964 u91 91),(R (R Z5499 u27 27) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u121 Z2128 121),Z6926,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3455,Z7776,Z3455,Z3455⟩,(R (R Z4922 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4958 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5621 u107 107),Z1023,Z1023⟩,⟨Z2245,Z6956,Z2245,Z2245⟩,⟨Z3519,(R Z7801 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z292,(R Z5142 u114 114),Z292,Z292⟩,⟨Z1235,(R Z5799 u107 107),Z1235,Z1235⟩,⟨(R (R Z2505 u80 80) u128 128),Z7166,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3763⟩,⟨⟨Z483,(R (R Z5316 u27 27) u91 91),Z483,Z483⟩,⟨(R u65 Z1700 65),Z6730,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2852,Z7387,Z2852,Z2852⟩,Z4115⟩,⟨⟨Z773,(R (R Z5436 u27 27) u91 91),Z773,Z773⟩,⟨(R (R Z1949 u46 46) u54 54),Z6853,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3320,Z7599,Z3320,Z3320⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5025 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,(R Z5721 u107 107),Z1074,Z1074⟩,⟨Z2313,Z7003,Z2313,Z2313⟩,⟨Z3589,Z7826,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z319 71),(R Z5166 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1405 28),(R Z5824 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2632,Z7226,Z2632,Z2632⟩,Z3823⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5368,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R Z1763 u114 114),Z6767,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u88 Z2923 88),(R (R Z7459 u52 52) u80 80),(R u88 Z2923 88),(R u88 Z2923 88)⟩,Z4263⟩,⟨⟨(R u65 Z854 65),(R (R Z5466 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),Z6871,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3375,Z7624,Z3375,Z3375⟩,Z4631⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5048,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),Z5748,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7024,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3656⟩,⟨⟨(R u71 Z361 71),(R (R Z5215 u27 27) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,(R Z5858 u114 114),Z1485,Z1485⟩,⟨Z2699,(R Z7294 u80 80),Z2699,Z2699⟩,Z3860⟩,⟨⟨Z652,(R Z5386 u107 107),Z652,Z652⟩,⟨(R u36 Z1823 36),(R Z6792 u80 80),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 Z2963 121),Z7489,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4339 u27 27) u91 91)⟩,⟨⟨Z904,(R (R Z5484 u27 27) u91 91),Z904,Z904⟩,⟨(R (R Z2077 u100 100) u103 103),Z6903,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3427,Z7673,Z3427,Z3427⟩,Z4904⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5089 u27 27) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 Z1215 88),(R Z5775 u114 114),(R u88 Z1215 88),(R u88 Z1215 88)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R Z7079 u80 80),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,Z3718⟩,⟨⟨(R u65 Z428 65),Z5275,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6581,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7337,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3884⟩,⟨⟨(R u7 Z713 7),Z5408,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1902,Z6814,Z1902,Z1902⟩,⟨Z3105,Z7545,Z3105,Z3105⟩,(R Z4399 u114 114)⟩,⟨⟨(R Z969 u91 91),(R (R Z5504 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2157 u46 46),Z6931,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3470,(R Z7780 u52 52),Z3470,Z3470⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4963 u27 27) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,Z5634,Z1046,Z1046⟩,⟨(R u36 Z2253 36),Z6966,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3527,(R Z7810 u52 52),Z3527,Z3527⟩⟩,⟨⟨Z296,Z5149,Z296,Z296⟩,⟨(R u121 Z1271 121),(R (R Z5804 u107 107) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2518 57),Z7175,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5320 u27 27) u91 91),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1706,Z6750,Z1706,Z1706⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7406 u80 80),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R Z4154 u107 107)⟩,⟨⟨(R Z783 u12 12),(R (R Z5441 u27 27) u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u110 Z1955 110),Z6858,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3326,Z7606,Z3326,Z3326⟩,Z4571⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5031,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5728,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7007 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3596,Z7831,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z325 71),Z5176,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z5833,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2645,Z7262,Z2645,Z2645⟩,Z3829⟩,⟨⟨Z615,(R Z5373 u107 107),Z615,Z615⟩,⟨(R u36 Z1771 36),Z6775,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u57 Z2939 57),(R Z7464 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4291 u114 114)⟩,⟨⟨Z877,(R (R Z5470 u27 27) u91 91),Z877,Z877⟩,⟨(R u7 Z1997 7),Z6875,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3384,Z7652,Z3384,Z3384⟩,(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5054,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z5755 u107 107) u114 114),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7029 u52 52),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3670⟩,⟨⟨(R u71 Z367 71),Z5258,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5869,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z7301 u80 80),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3868⟩,⟨⟨Z663,(R Z5391 u114 114),Z663,Z663⟩,⟨(R u36 Z1831 36),Z6799,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7497,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4346 u27 27) u91 91) u114 114)⟩,⟨⟨(R Z913 u114 114),(R (R Z5489 u27 27) u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6912,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3443,Z7677,Z3443,Z3443⟩,Z4911⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5094 u27 27) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 Z1221 88),Z5780,(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z7101,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,Z3733⟩,⟨⟨Z459,Z5285,Z459,Z459⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z6677,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R Z2771 u125 125),Z7364,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4059⟩,⟨⟨(R u7 Z720 7),(R (R Z5418 u27 27) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1919 u103 103),Z6821,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7551,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩,Z4439⟩,⟨⟨(R u28 Z978 28),(R Z5545 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2177,(R Z6937 u80 80),Z2177,Z2177⟩,⟨Z3488,(R Z7785 u52 52),Z3488,Z3488⟩,Z4941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4947,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1002 88),Z5598,(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨Z2198,(R (R Z6944 u52 52) u80 80),Z2198,Z2198⟩,⟨Z3498,(R Z7792 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z267,(R (R Z5099 u27 27) u91 91),Z267,Z267⟩,⟨(R u88 Z1226 88),(R Z5791 u107 107),(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨Z2472,Z7149,Z2472,Z2472⟩,Z3741⟩,⟨⟨(R u76 Z469 76),Z5296,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u1 Z1675 1),Z6717,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2833 63),(R Z7375 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4083⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5425 u27 27) u91 91) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1925,(R Z6827 u52 52),Z1925,Z1925⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7560,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4463⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5008,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R Z5711 u114 114),Z1053,Z1053⟩,⟨(R u76 Z2281 76),Z6975,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3564,Z7818,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z306 7),(R Z5157 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1302 28),(R Z5814 u107 107),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u121 Z2550 121),(R Z7193 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3789⟩,⟨⟨(R u76 Z574 76),(R (R Z5325 u27 27) u91 91),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u36 Z1724 36),Z6758,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7422 u80 80),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4183⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5458 u27 27) u91 91) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u110 Z1968 110),Z6863,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3351,(R Z7616 u52 52),Z3351,Z3351⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5038,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1103 88),Z5736,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2334,(R Z7014 u52 52),Z2334,Z2334⟩,⟨Z3619,(R Z7844 u52 52),Z3619,Z3619⟩⟩,⟨⟨Z334,Z5198,Z334,Z334⟩,⟨Z1461,Z5843,Z1461,Z1461⟩,⟨Z2660,(R Z7276 u52 52),Z2660,Z2660⟩,Z3835⟩,⟨⟨Z631,Z5378,Z631,Z631⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z6780 u80 80),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2947 57),(R (R Z7472 u52 52) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4319 u27 27) u91 91)⟩,⟨⟨Z887,(R (R (R Z5476 u27 27) u91 91) u107 107),Z887,Z887⟩,⟨(R u36 Z2041 36),(R Z6881 u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3412,(R Z7658 u52 52),Z3412,Z3412⟩,(R Z4675 u114 114)⟩⟩,⟨⟨⟨Z141,Z5077,Z141,Z141⟩,⟨(R u71 Z1171 71),(R Z5762 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2403,(R Z7068 u80 80),Z2403,Z2403⟩,Z3707⟩,⟨⟨(R u1 Z405 1),Z5266,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1574 u27 27),Z6273,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7323,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3877⟩,⟨⟨(R u110 Z685 110),(R Z5397 u114 114),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z6804 u52 52),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7531,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4359 u27 27) u91 91)⟩,⟨⟨Z940,(R (R (R Z5495 u27 27) u91 91) u114 114),Z940,Z940⟩,⟨(R u57 Z2095 57),Z6920,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3451,Z7772,Z3451,Z3451⟩,Z4917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4955 u27 27) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1012,(R Z5611 u114 114),Z1012,Z1012⟩,⟨Z2242,Z6952,Z2242,Z2242⟩,⟨Z3505,(R Z7796 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z271,Z5125,Z271,Z271⟩,⟨(R u88 Z1231 88),(R (R Z5796 u107 107) u114 114),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7158,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3759⟩,⟨⟨(R u76 Z480 76),Z5304,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u65 Z1694 65),Z6725,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2842 63),Z7384,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4099 u114 114)⟩,⟨⟨(R u71 Z751 71),(R (R Z5433 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6850,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3317,(R Z7576 u52 52),Z3317,Z3317⟩,Z4527⟩⟩,⟨⟨⟨Z35,Z5019,Z35,Z35⟩,⟨Z1070,Z5715,Z1070,Z1070⟩,⟨Z2295,Z6981,Z2295,Z2295⟩,⟨Z3582,Z7823,Z3582,Z3582⟩⟩,⟨⟨(R u7 Z316 7),(R Z5162 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5820,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2585 u54 54),Z7221,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3806⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z5365,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R Z1760 u100 100),(R Z6764 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2910,(R Z7455 u80 80),Z2910,Z2910⟩,Z4223⟩,⟨⟨(R u65 Z849 65),(R (R Z5462 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),(R Z6867 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3357,(R Z7621 u52 52),Z3357,Z3357⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5044 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z5741 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7019,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3644⟩,⟨⟨(R u7 Z339 7),(R (R Z5212 u27 27) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5853 u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2664,Z7282,Z2664,Z2664⟩,Z3854⟩,⟨⟨Z647,(R Z5383 u107 107),Z647,Z647⟩,⟨(R u36 Z1819 36),(R Z6788 u80 80),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 Z2957 121),(R Z7480 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4332 u27 27) u91 91)⟩,⟨⟨Z895,(R (R Z5481 u27 27) u91 91),Z895,Z895⟩,⟨(R u36 Z2048 36),Z6892,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3422,Z7667,Z3422,Z3422⟩,(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5083,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u88 Z1210 88),Z5771,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2408,(R Z7075 u80 80),Z2408,Z2408⟩,Z3713⟩,⟨⟨(R u65 Z422 65),Z5272,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6469,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2757,Z7327,Z2757,Z2757⟩,Z3881⟩,⟨⟨Z705,(R Z5404 u114 114),Z705,Z705⟩,⟨Z1894,Z6811,Z1894,Z1894⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7537 u52 52),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,Z4379⟩,⟨⟨Z966,(R (R Z5500 u27 27) u91 91),Z966,Z966⟩,⟨Z2136,Z6927,Z2136,Z2136⟩,⟨Z3456,Z7777,Z3456,Z3456⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4959 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z5626 u114 114),Z1025,Z1025⟩,⟨(R u36 Z2247 36),Z6959,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3521,(R Z7806 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z293,Z5143,Z293,Z293⟩,⟨(R u57 Z1242 57),(R Z5800 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2507,Z7171,Z2507,Z2507⟩,Z3775⟩,⟨⟨Z485,(R (R Z5317 u27 27) u91 91),Z485,Z485⟩,⟨(R u65 Z1701 65),Z6742,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2855,(R Z7390 u52 52),Z2855,Z2855⟩,(R (R Z4130 u27 27) u91 91)⟩,⟨⟨Z774,(R (R (R Z5437 u27 27) u91 91) u114 114),Z774,Z774⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6854 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3321,Z7601,Z3321,Z3321⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5026 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,(R Z5723 u107 107),Z1075,Z1075⟩,⟨(R (R Z2316 u46 46) u61 61),Z7004,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3591,Z7827,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z320 71),Z5168,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1407 28),(R Z5825 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2634 u52 52),Z7232,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3826⟩,⟨⟨Z599,Z5369,Z599,Z599⟩,⟨(R (R Z1764 u100 100) u114 114),Z6772,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z7461 u80 80),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,Z4271⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5467 u27 27) u91 91) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),(R Z6872 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3376,(R Z7628 u52 52),Z3376,Z3376⟩,Z4635⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5049,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z5750,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z7025 u52 52),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3658⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R (R Z5216 u27 27) u91 91) u114 114),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1487,(R Z5860 u114 114),Z1487,Z1487⟩,⟨Z2701,(R Z7295 u80 80),Z2701,Z2701⟩,Z3861⟩,⟨⟨Z653,(R Z5387 u107 107),Z653,Z653⟩,⟨(R u36 Z1825 36),Z6793,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7494,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4342 u27 27) u91 91)⟩,⟨⟨Z907,(R (R Z5485 u27 27) u91 91),Z907,Z907⟩,⟨(R (R Z2078 u100 100) u103 103),Z6905,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3428,Z7674,Z3428,Z3428⟩,Z4905⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5091 u27 27) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 Z1217 88),(R Z5776 u114 114),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2449 u103 103) u107 107),Z7087,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,Z3719⟩,⟨⟨(R u65 Z430 65),(R Z5280 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6585,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7338,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3885⟩,⟨⟨(R u7 Z714 7),Z5409,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1903,Z6815,Z1903,Z1903⟩,⟨(R (R Z3118 u122 122) u128 128),Z7546,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩,Z4427⟩,⟨⟨Z970,(R (R Z5506 u27 27) u91 91),Z970,Z970⟩,⟨(R Z2159 u46 46),(R Z6932 u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3471,Z7781,Z3471,Z3471⟩,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4964 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1047,(R Z5639 u114 114),Z1047,Z1047⟩,⟨Z2254,Z6967,Z2254,Z2254⟩,⟨Z3528,Z7812,Z3528,Z3528⟩⟩,⟨⟨Z298,Z5150,Z298,Z298⟩,⟨(R u121 Z1279 121),(R (R Z5805 u107 107) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2521 57),Z7179,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3782⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5321 u27 27) u91 91) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1712,Z6751,Z1712,Z1712⟩,⟨(R (R Z2875 u103 103) u127 127),(R Z7415 u80 80),(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩,Z4162⟩,⟨⟨Z811,(R (R Z5454 u27 27) u91 91),Z811,Z811⟩,⟨(R u110 Z1959 110),Z6859,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3328,Z7607,Z3328,Z3328⟩,Z4575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5032,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5730,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R Z2321 u61 61),Z7009,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3608,(R Z7832 u52 52),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z327 71),(R Z5180 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),(R Z5838 u114 114),(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨Z2647,Z7265,Z2647,Z2647⟩,Z3830⟩,⟨⟨Z620,Z5374,Z620,Z620⟩,⟨(R u36 Z1773 36),Z6776,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u57 Z2940 57),(R Z7465 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4303⟩,⟨⟨Z879,(R (R Z5471 u27 27) u91 91),Z879,Z879⟩,⟨Z2030,(R Z6876 u52 52),Z2030,Z2030⟩,⟨Z3385,Z7654,Z3385,Z3385⟩,Z4655⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5058 u27 27) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5756 u107 107),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7030,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3674⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z5259 u107 107),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5993,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z7302 u80 80),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3873⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5392,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u36 Z1833 36),Z6800,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7498,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4347 u27 27) u91 91) u114 114)⟩,⟨⟨(R Z914 u114 114),(R (R Z5490 u27 27) u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2083,Z6914,Z2083,Z2083⟩,⟨Z3445,(R Z7683 u52 52),Z3445,Z3445⟩,(R Z4912 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5095 u27 27) u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 Z1222 88),Z5783,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2454,Z7112,Z2454,Z2454⟩,Z3735⟩,⟨⟨(R Z461 u12 12),Z5288,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z6681 u52 52),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2825,Z7366,Z2825,Z2825⟩,(R (R Z4063 u27 27) u91 91)⟩,⟨⟨(R u7 Z722 7),(R (R Z5421 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1920 u103 103),Z6822,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7552,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,Z4443⟩,⟨⟨(R u28 Z984 28),Z5546,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u110 Z2180 110),(R Z6938 u80 80),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3489,Z7787,Z3489,Z3489⟩,Z4942⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23266 ok23266)
