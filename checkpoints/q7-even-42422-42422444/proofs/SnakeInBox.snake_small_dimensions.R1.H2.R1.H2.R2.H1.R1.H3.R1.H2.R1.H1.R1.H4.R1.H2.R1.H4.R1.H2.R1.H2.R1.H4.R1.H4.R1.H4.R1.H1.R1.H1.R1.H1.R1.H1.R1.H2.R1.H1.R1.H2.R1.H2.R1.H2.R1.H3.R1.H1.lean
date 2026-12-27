import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s34460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 891813892429758502) (lf 57349)) (node (lf 15235113123) (lf 8043618180232095678508) (lf 15235113123) (lf 15235113123)) (node (lf 14027399367) (lf 1117004865827848268) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915977) (lf 1130534362313244752) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293082253) (lf 837755296490422283) (lf 8781695110963702595632) (lf 95118293082253)) (node (lf 130304007577741) (lf 1026930672914726964) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 936825696159399948) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 8781442889593360089100) (lf 1859795) (lf 1859795))) (node (node (lf 10182836931262867980292) (lf 102261695397895) (lf 999917877820325958) (lf 10182836931262867980292)) (node (lf 1414164371814629418) (lf 126457259802696) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12691792317210438565960) (lf 1130500274231050272) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3187075) (lf 8560172037099036901396) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 112160655638556) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 8043699256020504772672) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 1103500667773452336) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 7674584212968361459744) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597573) (lf 3506533) (lf 8781587019075087368230) (lf 1597573)) (node (lf 1026915284114751620) (lf 8412634126500250615852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 126450951569492) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 6272559594774731063308) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 837764092583575559) (lf 122059079745606) (lf 1302673)) (node (lf 7449468971) (lf 126450682986548) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 1130517865612050452) (lf 6510223433) (lf 6510223433)) (node (lf 974935) (lf 999910177346502668) (lf 974935) (lf 974935))) (node (node (lf 1515671) (lf 109958276907019) (lf 1071978771601277016) (lf 1515671)) (node (lf 12953559213) (lf 868436) (lf 12953559213) (lf 12953559213)) (node (lf 122610379350219) (lf 1103509462792863776) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293453) (lf 7674638250666331865110) (lf 3293453) (lf 3293453))) (node (node (lf 10805829783) (lf 8265006121918684200988) (lf 10805829783) (lf 10805829783)) (node (lf 97926681079912863791333380) (lf 8486484164185122619456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 16846143672) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309887) (lf 936849888300892192) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1220741) (lf 3482023) (lf 8560262121186212380714) (lf 1220741)) (node (lf 162734700625958) (lf 8486511174787770613804) (lf 162734700625958) (lf 162734700625958)) (node (lf 44535388921869) (lf 1008926170412744794) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 6272586616372495335436) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436219409) (lf 136347495333899) (lf 1071984267011932264) (lf 5436219409)) (node (lf 4362477615) (lf 1035953265466703924) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 1103489670912180246) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360888) (lf 7010483405318030360596) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85232590831888008332066826) (lf 119852807929867) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935485086) (lf 136354475212896) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195727) (lf 1130500274633703462) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 7674737329858134196246) (lf 3227927) (lf 3227927))) (node (node (lf 10625756967207516225564) (lf 1116978477548617756) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 47833655337027) (lf 1117002666804412488) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407277777095) (lf 1103490773510832196) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 8560181050895361425440) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 3416479) (lf 8560145030894435418160) (lf 1138699)) (node (lf 1417261) (lf 868404) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 138000118751274) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 828752500785184780) (lf 811091) (lf 811091))) (node (node (lf 82814444134824463330082835) (lf 15436177510) (lf 8781695118660283990078) (lf 82814444134824463330082835)) (node (lf 3959857203) (lf 109964048269376) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 138001058578458) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007261) (lf 7305703368091958116372) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236565) (lf 1117019160754192486) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 1026922976333430842) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212065) (lf 1130512369530224682) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211553) (lf 7674566195271317061658) (lf 3211553) (lf 3211553))) (node (node (lf 15101075617) (lf 94565113954348) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453701) (lf 1035940071327039564) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755045) (lf 1130531063107223622) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211601) (lf 936849888569327652) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548869) (lf 3539291) (lf 122058140074022) (lf 548869)) (node (lf 6778298403) (lf 864785692227010604) (lf 6778298403) (lf 6778298403)) (node (lf 119311039013061) (lf 126450683002964) (lf 119311039013061) (lf 119311039013061)) (node (lf 1117020816129425608) (lf 1103512765085892696) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112710479093893) (lf 85767678558219) (lf 972881985465417790) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 112155823800372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 1130534357749841932) (lf 14966972615) (lf 14966972615)) (node (lf 2007157) (lf 936849886958714892) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 918839882200645643) (lf 1071978770393317446) (lf 10537312403)) (node (lf 105015911276715) (lf 13690912844) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930377) (lf 1130511269347491872) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260675) (lf 7969930269934786052116) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939732) (lf 123155772080156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235342531) (lf 918839884214009920) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 1130534360165761072) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 7674593220167616217120) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3424615) (lf 828759099868315690) (lf 1335443)) (node (lf 1368103) (lf 981879282807242796) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1026940568519524438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 909419) (lf 7231790286609372577804) (lf 909419) (lf 909419))) (node (node (lf 1433739) (lf 1116987273641295879) (lf 122059348181066) (lf 1433739)) (node (lf 11879702699) (lf 123151745466420) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 1130531059751780372) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 6051207677487115059220) (lf 2039929) (lf 2039929))) (node (node (lf 1515669) (lf 1026932874555457612) (lf 1515669) (lf 1515669)) (node (lf 4362592315) (lf 15301640278) (lf 4362592315) (lf 4362592315)) (node (lf 120410684874907) (lf 134702523777060) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 855785094336987158) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 900805693018800156) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 1035933474525855808) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 1130511271360757822) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440961) (lf 1071957877122252832) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 882806693846089776) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 9150611975841031946284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104460) (lf 1117012562409242714) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7449747505) (lf 7453178237092054122508) (lf 7449747505) (lf 7449747505))) (node (node (lf 14026940557) (lf 12885426187) (lf 7674737351848366751806) (lf 14026940557)) (node (lf 4362477613) (lf 136347495776308) (lf 4362477613) (lf 4362477613)) (node (lf 5839151123) (lf 936831193717538838) (lf 5839151123) (lf 5839151123)) (node (lf 2056411) (lf 999887088138846228) (lf 2056411) (lf 2056411))) (node (node (lf 120407194837147) (lf 1008926169741606923) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028272) (lf 15435907174) (lf 175926223028272) (lf 175926223028272)) (node (lf 123160269373598) (lf 1130507971215212582) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162395) (lf 7674755344256643710998) (lf 3162395) (lf 3162395))) (node (node (lf 10805829789) (lf 9150611967044938924060) (lf 10805829789) (lf 10805829789)) (node (lf 98530627489893313900199942) (lf 8265123239698251857992) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 134705074176068) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408201) (lf 8560262115688654241824) (lf 3408201) (lf 3408201)))) (node (node (node (lf 614411) (lf 3539325) (lf 7674737344151785357360) (lf 614411)) (node (lf 26941055082509) (lf 918839882200645684) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1103463281961631756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 7453232280287582666764) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 16643981323) (lf 7674755369545411149892) (lf 14161191059)) (node (lf 3959840787) (lf 119859653066816) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419007622332438) (lf 1130514567479771162) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1810621) (lf 891813891221798932) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305635340) (lf 774704903452196892) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602264933595545760) (lf 1116994970223034426) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490593) (lf 138003608846378) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211559) (lf 8781415875692177211418) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 109962706092076) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 1026932871938097228) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274569) (lf 1130522267282505802) (lf 7047274569) (lf 7047274569)) (node (lf 3375445) (lf 1071957877390688292) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548875) (lf 3440993) (lf 7674701309857208188966) (lf 548875)) (node (lf 6778363941) (lf 8486367059599694495788) (lf 6778363941) (lf 6778363941)) (node (lf 15638012101) (lf 1035947767908483156) (lf 15638012101) (lf 15638012101)) (node (lf 61030076604459) (lf 138004683014254) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7526974222789667537028) (lf 1026906486276390940) (lf 891820490707484740) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 1026932871938015284) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 1103473178103300116) (lf 1712209) (lf 1712209)) (node (lf 958517) (lf 7969849200743446724620) (lf 958517) (lf 958517))) (node (node (lf 1252017190627065862) (lf 1008911876090232843) (lf 1044957172897480778) (lf 1252017190627065862)) (node (lf 9224227824150620029098) (lf 126457528238156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354476007624) (lf 936836691275677728) (lf 136354476007624) (lf 136354476007624)) (node (lf 3350935) (lf 1071978767037874196) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 105560230494272) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 134703329247300) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7674638256163890004000) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3457387) (lf 1044936280029069354) (lf 1089541)) (node (lf 15436406946) (lf 981879282807259180) (lf 15436406946) (lf 15436406946)) (node (lf 120410416439491) (lf 1035951066443415638) (lf 120410416439491) (lf 120410416439491)) (node (lf 909359) (lf 7969660049559096819724) (lf 909359) (lf 909359))) (node (node (lf 1695919) (lf 105557411659787) (lf 122059750834256) (lf 1695919)) (node (lf 11745452199) (lf 1026940568519524404) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 1103472078725873686) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988130267224) (lf 6272586620770541846548) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1777825) (lf 1117004867103031372) (lf 1777825) (lf 1777825)) (node (lf 4228341791) (lf 123159932829786) (lf 4228341791) (lf 4228341791)) (node (lf 9224362949183415074970) (lf 1103496268921569316) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424531) (lf 1044936278686892054) (lf 3424531) (lf 3424531))) (node (node (lf 14966841503) (lf 1026906483659014172) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 8486421118188385828936) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 1103500668712976446) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 8560145022098342395936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 972878686393663536) (lf 13221798021)) (node (lf 102816082665643) (lf 13422362676) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323595) (lf 9150621011627589025888) (lf 130306155323595) (lf 130306155323595)) (node (lf 202317522141232) (lf 8559982881516640485388) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 11879587985) (lf 13690830859) (lf 8781541996272953114686) (lf 11879587985)) (node (lf 106114751766673) (lf 12482936890) (lf 106114751766673) (lf 106114751766673)) (node (lf 46734814781461) (lf 138003608682518) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056429) (lf 8560027921910960783380) (lf 2056429) (lf 2056429))) (node (node (lf 102815008776339) (lf 119853881704459) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691389105) (lf 8486367067296275890234) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 1103500667102363686) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 8560226081394077073430) (lf 3293467) (lf 3293467))) (node (node (lf 15100813471) (lf 864785690750517292) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768159698950) (lf 8486529204579442917448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394310) (lf 936857581996605510) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293515) (lf 828755800930730020) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1663115) (lf 3441023) (lf 8781560002974881234992) (lf 1663115)) (node (lf 1351106279510409228) (lf 1026926274868150324) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465223) (lf 1103472078054785036) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 999892585160196108) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 900822184887795723) (lf 999917877686108228) (lf 12013756563)) (node (lf 1387172460461703188) (lf 12885770304) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426882133) (lf 1103509462390210586) (lf 66526426882133) (lf 66526426882133)) (node (lf 210014640652350) (lf 7305766418486741418004) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88521223397517) (lf 10469408796) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 9150611983537613340730) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 101166881873968) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3408169) (lf 7674737332057157451802) (lf 3408169) (lf 3408169))) (node (node (lf 11208532131) (lf 119858310889516) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 9150566957436944203852) (lf 57730333745221) (lf 57730333745221)) (node (lf 860261) (lf 1130531063375659082) (lf 860261) (lf 860261)) (node (lf 3490133) (lf 7969930278730879074340) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 7969885243834116915238) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 900814489111822380) (lf 125905692565667) (lf 125905692565667)) (node (lf 8560262142083443769540) (lf 123152416637012) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1630363545428901930) (lf 5682263784414951669772) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647185) (lf 1116978478823964700) (lf 1044942878038360132) (lf 647185)) (node (lf 4228259887) (lf 5772050484) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 1130507970007253012) (lf 53331750395977) (lf 53331750395977)) (node (lf 991351) (lf 8560172032700990390284) (lf 991351) (lf 991351))) (node (node (lf 10256777031044682629126) (lf 918844280247222279) (lf 1044957173300133968) (lf 10256777031044682629126)) (node (lf 9224227823600260169882) (lf 14630469716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 190221619183642) (lf 1130522264463933472) (lf 190221619183642) (lf 190221619183642)) (node (lf 3178765) (lf 8560009908611962896406) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 837755299711893532) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 1026926274868330560) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604253569890156580) (lf 134704134553680) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506491) (lf 855785095008075808) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 7969930282029413957674) (lf 2483200005)) (node (lf 7046750245) (lf 8486484153190006341676) (lf 7046750245) (lf 7046750245)) (node (lf 981896882577490058) (lf 1117018059967332438) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040902862) (lf 7305586270103599759372) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288473613) (lf 5771788299) (lf 1044953873154637912) (lf 3288473613)) (node (lf 16040452263) (lf 1026943867054456884) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 1130500273559961622) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185305) (lf 7674539170375017906196) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 119852807913483) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 136354072559706) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832853149) (lf 138003608797220) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 8560145016600784257046) (lf 3277077) (lf 3277077))) (node (node (lf 53328528777233) (lf 1008892084881113116) (lf 53328528777233) (lf 53328528777233)) (node (lf 1026932878448541828) (lf 981894675970031688) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808136231) (lf 1044939575007182910) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260741) (lf 999906880153747488) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187973) (lf 3187075) (lf 7231979457584931782704) (lf 1187973)) (node (lf 783720904639398026) (lf 14630469684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793849485) (lf 1117018059967381604) (lf 121509793849485) (lf 121509793849485)) (node (lf 958547) (lf 7010483400919983849484) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 14630871130) (lf 8560226103384309628990) (lf 1543675923)) (node (lf 864788446912544912) (lf 125356808634426) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308434414017740820) (lf 1130493676758532122) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105581) (lf 8560036929110215540756) (lf 2105581) (lf 2105581))) (node (node (lf 8043618172539944263818) (lf 125353654567012) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197744817) (lf 918836585679126586) (lf 141300197744817) (lf 141300197744817)) (node (lf 193520556703776) (lf 1130534359494672422) (lf 193520556703776) (lf 193520556703776)) (node (lf 3473693) (lf 6272613645666841002010) (lf 3473693) (lf 3473693))) (node (node (lf 106113677893777) (lf 981879282806980652) (lf 106113677893777) (lf 106113677893777)) (node (lf 126457260597442) (lf 1117002666804592712) (lf 126457260597442) (lf 126457260597442)) (node (lf 9076870068535266164902) (lf 122059079196742) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440973) (lf 8560081973902582349860) (lf 3440973) (lf 3440973)))) (node (node (node (lf 42334217805837) (lf 85771235328007) (lf 999917876343930928) (lf 42334217805837)) (node (lf 103915460059277) (lf 109956800512052) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731143) (lf 138001058463756) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 7305703363693911605260) (lf 2023603) (lf 2023603))) (node (node (lf 29139004465171) (lf 981886979388424203) (lf 8781560015069509140550) (lf 29139004465171)) (node (lf 16644571321) (lf 13422477384) (lf 16644571321) (lf 16644571321)) (node (lf 53332287332425) (lf 1130493677161185312) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018049) (lf 7305793440084505690132) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914386186381) (lf 1116978477548339228) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 900825484362317888) (lf 5033746499) (lf 5033746499)) (node (lf 9445746396616225063072) (lf 1103489672657010736) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3309867) (lf 7969930273233320935450) (lf 3309867) (lf 3309867))) (node (node (lf 11476983971) (lf 11543593004) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125765) (lf 1026932872340865100) (lf 119310502125765) (lf 119310502125765)) (node (lf 860233) (lf 134705074274384) (lf 860233) (lf 860233)) (node (lf 3178841) (lf 828759099599880230) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 909828290939273254) (lf 90117)) (node (lf 8338730055520019054755) (lf 837764095804915756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668906183) (lf 119852807929940) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899593) (lf 134705074339928) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112710479126669) (lf 900805692213133323) (lf 882809992917844030) (lf 112710479126669)) (node (lf 103915460010125) (lf 1035937872303685684) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 1130517865075179532) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 855785093665898508) (lf 1859763) (lf 1859763))) (node (node (lf 10182981046450943836164) (lf 102261695397899) (lf 8560262136579375169606) (lf 10182981046450943836164)) (node (lf 1414164371814629402) (lf 13422641224) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12691900403601495457864) (lf 134702523744288) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3195139) (lf 7674737328758622568468) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 10469670940) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235326147) (lf 8265060184905422045248) (lf 15235326147) (lf 15235326147)) (node (lf 7181459491) (lf 138003608895536) (lf 7181459491) (lf 7181459491)) (node (lf 3522861) (lf 7969732118148251156512) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204363) (lf 3539301) (lf 999917875672842278) (lf 1204363)) (node (lf 125355399856260) (lf 8486421102795223040044) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979639883) (lf 1117019159478976596) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307430383788) (lf 6493920523659648335884) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1433745) (lf 837764098019508268) (lf 1044943977549987910) (lf 1433745)) (node (lf 4228243495) (lf 7114227764) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 1103500665894404116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798679) (lf 8560199054298754662412) (lf 7986798679) (lf 7986798679))) (node (node (lf 1777815) (lf 112155958018059) (lf 8781695132953935151192) (lf 1777815)) (node (lf 12953559197) (lf 16643981396) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066955) (lf 1130534359092019232) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 7969786155846221561878) (lf 3326221) (lf 3326221))) (node (node (lf 12819112095) (lf 864776897476165660) (lf 12819112095) (lf 12819112095)) (node (lf 97926681115941660810297348) (lf 981890278997311552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 134705745166440) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 972878685319921696) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1351813) (lf 3506545) (lf 8781623050071129653290) (lf 1351813)) (node (lf 162734700625956) (lf 1008900881645305900) (lf 162734700625956) (lf 162734700625956)) (node (lf 42336231399437) (lf 1026940568922259546) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 828747003226963980) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187981) (lf 136348770959412) (lf 7305793463174249873470) (lf 1187981)) (node (lf 4362477615) (lf 125351439925300) (lf 4362477615) (lf 4362477615)) (node (lf 6107603027) (lf 1103490770423824406) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812229816) (lf 7305631310497920057364) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85232590957989897477251082) (lf 123151745466379) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015844126878) (lf 126459138850916) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025195679) (lf 101166210785318) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277079) (lf 7969885235038023893014) (lf 3277079) (lf 3277079))) (node (node (lf 87046201075363972919820304) (lf 8412724189696705167388) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 47834058006599) (lf 1008916274136924232) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777063) (lf 1130514570298343492) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 7969930276531855818784) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106507) (lf 3441021) (lf 8781505959779352690736) (lf 106507)) (node (lf 26941055131685) (lf 16643981364) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 138000521404464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 7969732107153134878732) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 868359) (lf 7674737355146901635140) (lf 10134659219)) (node (lf 3557187619) (lf 112163071557696) (lf 3557187619) (lf 3557187619)) (node (lf 65426780905495) (lf 1130507970409906202) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007229) (lf 7674638249566820237332) (lf 2007229) (lf 2007229))) (node (node (lf 18143888236557) (lf 136347495776267) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695649) (lf 102261695610938) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025179345) (lf 1130514568553513002) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 7969714100451206758426) (lf 3244321) (lf 3244321))) (node (node (lf 8265006124671624773776) (lf 1116987273641361452) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933166964805) (lf 112157300260940) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273498697) (lf 1130534361642156102) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244369) (lf 972878685588357156) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 1044936279760633894) (lf 155655)) (node (lf 29140078338083) (lf 8043645201829859950636) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027399365) (lf 7114244180) (lf 14027399365) (lf 14027399365)) (node (lf 136355080093896) (lf 134705745477736) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552835717) (lf 981870486713761803) (lf 122058542874686) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 112155958018100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 1130488178797658132) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 1044936278015803404) (lf 991349) (lf 991349))) (node (node (lf 10537312389) (lf 105558753935371) (lf 8781695123058330501190) (lf 10537312389)) (node (lf 105015911276699) (lf 119860458373196) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 1103490771094913056) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 999913476418306068) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939724) (lf 125354795368476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161633475) (lf 9150503900445091135552) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 104465953628222) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 7969741125347505913888) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597587) (lf 3359083) (lf 7010555475006696325162) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1008900880974118956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 119853881704534) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960495) (lf 7305577262904345001996) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695883) (lf 425995) (lf 1044946176573243466) (lf 1695883)) (node (lf 11879702695) (lf 125351037157428) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 1130534358286712852) (lf 123709085556937) (lf 123709085556937)) (node (lf 13872496543863466164312) (lf 7305586274501646270484) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1777813) (lf 1035940073810214988) (lf 1777813) (lf 1777813)) (node (lf 4362592303) (lf 15435874390) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956933029675210) (lf 1130507971080994852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260687) (lf 882806692101259286) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 9150485866255372320796) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 1116998268758081600) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003056068993060733092) (lf 1130512370872401982) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473729) (lf 7305766425083811184672) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3506547) (lf 891813893100847152) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1116987273641803820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495237412451287052) (lf 1026943867457142880) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7047094321) (lf 7674539165976971395084) (lf 7047094321) (lf 7047094321))) (node (node (lf 1319057) (lf 12886040640) (lf 7969885257028256448574) (lf 1319057)) (node (lf 4362477585) (lf 105565599039546) (lf 4362477585) (lf 4362477585)) (node (lf 14698569923) (lf 1103496267982045206) (lf 14698569923) (lf 14698569923)) (node (lf 2056379) (lf 7305649324896429572116) (lf 2056379) (lf 2056379))) (node (node (lf 102814874558611) (lf 1026940568519524363) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028256) (lf 136354877866086) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926708908190) (lf 1130512369261789222) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195163) (lf 8560199059796312801302) (lf 3195163) (lf 3195163))) (node (node (lf 106113677910173) (lf 1035913683316555804) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217785703672605851654) (lf 981894677043822664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 138003609059396) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162443) (lf 1044957170078908448) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155211) (lf 3359103) (lf 7969885249331675054128) (lf 1155211)) (node (lf 1351106279510458404) (lf 105558753935412) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854109071898083468) (lf 1130484879725854732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056437) (lf 7969741114352389636108) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 16644137080) (lf 7969930296323065118788) (lf 10403111059)) (node (lf 12550824099) (lf 123158187999296) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 936833392740794394) (lf 1777753) (lf 1777753)) (node (lf 9445858999802391134396) (lf 936849887495585812) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1279038238836817932) (lf 8412490002516081475612) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602264933595480224) (lf 981886980462428218) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709890896033) (lf 1103509463463952426) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227943) (lf 7969786158045244817434) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 112161729380396) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 1117004865827684428) (lf 57730333745223) (lf 57730333745223)) (node (lf 860263) (lf 122059347632202) (lf 860263) (lf 860263)) (node (lf 3391829) (lf 7674701308757696561188) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 8560145025396877279270) (lf 286739)) (node (lf 3557072901) (lf 864785693569187884) (lf 3557072901) (lf 3557072901)) (node (lf 14564335817) (lf 119853881704532) (lf 14564335817) (lf 14564335817)) (node (lf 58830516477995) (lf 1103512766159634536) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7527046280383705464964) (lf 1035913685531148316) (lf 909834889216999492) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1035940071326974004) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 1103478675661520916) (lf 44535523156041) (lf 44535523156041)) (node (lf 2040053) (lf 8781505939988143390732) (lf 2040053) (lf 2040053))) (node (node (lf 10256777031044682629126) (lf 1026926274868150283) (lf 999917878491414608) (lf 10256777031044682629126)) (node (lf 9224227824150620029082) (lf 13691076684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 1103496268653133856) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 7674539171474529533974) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 7084387479601361141788) (lf 2214846491) (lf 2214846491)) (node (lf 42336097181763) (lf 1116998268757901376) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731139018789) (lf 134703463465030) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 7969786161343779700768) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3506539) (lf 1071957877793341482) (lf 1409392645)) (node (lf 15436464295) (lf 1026915279752052780) (lf 15436464295) (lf 15436464295)) (node (lf 8043708269824413548682) (lf 123152416637014) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960551) (lf 999880490532110348) (lf 7449960551) (lf 7449960551))) (node (node (lf 927837191354318986) (lf 109955995041803) (lf 1044949475108126800) (lf 927837191354318986)) (node (lf 12819226795) (lf 1035947767908483124) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322191048) (lf 1130493676490096662) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956300009) (lf 828747003763834900) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14564139169) (lf 5772050439) (lf 14564139169) (lf 14564139169)) (node (lf 11732417495893935505438) (lf 125358956118106) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9224371956382669815962) (lf 1130517866685792292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 1071957876451164182) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627843104918) (lf 1035913683047972892) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026932878649893058) (lf 918844282260521032) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 61029942616135) (lf 1130522266477199422) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178821) (lf 7305793446681575456800) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3424633) (lf 122058140155952) (lf 188423)) (node (lf 102815948431523) (lf 13690830900) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 1117015860944126048) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317119488048) (lf 8781343810401557757964) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 14027071633) (lf 1138772) (lf 7969903271426765963326) (lf 14027071633)) (node (lf 864788446912544912) (lf 12482953274) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972254741) (lf 1103509462121775126) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056413) (lf 828753600833699860) (lf 2056413) (lf 2056413))) (node (node (lf 120409073868947) (lf 123152416636939) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389089) (lf 864793390150582330) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332287299617) (lf 134705073930278) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375389) (lf 8781587010278994346006) (lf 3375389) (lf 3375389))) (node (node (lf 10805813393) (lf 900814488306352172) (lf 10805813393) (lf 10805813393)) (node (lf 127007486189767) (lf 9150611991234194735176) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394278) (lf 1103496271203270726) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342667) (lf 999892586770808868) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155085) (lf 3473791) (lf 7969930285327948841008) (lf 1155085)) (node (lf 97318390292645) (lf 105560230330420) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 1130493675819008012) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 8560054939110678544396) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 918836583665713163) (lf 8560262135479863541828) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 136352327729216) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287348809) (lf 1130531060154433562) (lf 53332287348809) (lf 53332287348809)) (node (lf 25636552766) (lf 7674701299961603538964) (lf 25636552766) (lf 25636552766))) (node (node (lf 103914654638235) (lf 85767544537116) (lf 103914654638235) (lf 103914654638235)) (node (lf 4765294659) (lf 1035930175990972474) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005191840) (lf 134702523875376) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457321) (lf 7969885237237047148570) (lf 3457321) (lf 3457321))) (node (node (lf 11476967587) (lf 123156845821996) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 1008918473831350348) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032805) (lf 1130534361910591562) (lf 8121032805) (lf 8121032805)) (node (lf 3408215) (lf 999917875538624548) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 999907980068044838) (lf 1138821)) (node (lf 125905692565637) (lf 900814489246040108) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1117015860944044116) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 5903624713299868942348) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647199) (lf 94561490010123) (lf 1071964475802632260) (lf 647199)) (node (lf 7449485359) (lf 119852807913524) (lf 7449485359) (lf 7449485359)) (node (lf 5436448841) (lf 1103490770289606676) (lf 5436448841) (lf 5436448841)) (node (lf 8121147495) (lf 7453376395475658784780) (lf 8121147495) (lf 8121147495))) (node (node (lf 10604437650) (lf 109956800512007) (lf 1071978771064406096) (lf 10604437650)) (node (lf 12953559227) (lf 15033172052) (lf 12953559227) (lf 12953559227)) (node (lf 190221619118106) (lf 122056529059872) (lf 190221619118106) (lf 190221619118106)) (node (lf 3195149) (lf 828752501456273430) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 9150422815860589019164) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 1035933474257289280) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604255219358924836) (lf 138002669437008) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3522875) (lf 882806692772347936) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 999913477894701098) (lf 4630683653)) (node (lf 7046832167) (lf 981879283881033772) (lf 7046832167) (lf 7046832167)) (node (lf 981897982089117834) (lf 126450951569494) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040902830) (lf 7674521151578461880332) (lf 16040902830) (lf 16040902830))) (node (node (lf 5435957261) (lf 119852807651339) (lf 1071975470918910040) (lf 5435957261)) (node (lf 16040583343) (lf 1035951066443415604) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 134702523662358) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956185273) (lf 7969687075554907602964) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 50031738724379) (lf 126450682986507) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935583406) (lf 125359358771296) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101305037) (lf 1103509463061299236) (lf 15101305037) (lf 15101305037)) (node (lf 3326229) (lf 7305793441184017317910) (lf 3326229) (lf 3326229))) (node (node (lf 53330676293661) (lf 1026906483659030556) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026932878649892996) (lf 1008916274136907848) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798918) (lf 1103509464806129726) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342661) (lf 8560172043696106668064) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646725) (lf 3219847) (lf 7305766433879904206896) (lf 1646725)) (node (lf 837765199746654346) (lf 15033172020) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886871693) (lf 1117019159479009382) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 7305631306099873546252) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 15033171979) (lf 999917877283455038) (lf 1812111379)) (node (lf 105564995960976) (lf 126456320278586) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544308436063486509076) (lf 1130494776270176282) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2105565) (lf 7674611227969055965204) (lf 2105565) (lf 2105565))) (node (node (lf 8043618171440365453450) (lf 1117018061242564708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197744801) (lf 9150503897146556252218) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401054597152) (lf 1130500274902138922) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490077) (lf 828750302701420570) (lf 3490077) (lf 3490077))) (node (node (lf 123705863938193) (lf 1008900880973856812) (lf 123705863938193) (lf 123705863938193)) (node (lf 126457663258823) (lf 112155958083660) (lf 126457663258823) (lf 126457663258823)) (node (lf 9076870067985174806694) (lf 134705074192454) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457357) (lf 855785095276511268) (lf 3457357) (lf 3457357)))) (node (node (node (lf 80999653353768227677749252) (lf 85765396856843) (lf 8560262124484747264048) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 109956934729780) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 1130507969470382092) (lf 14027448523) (lf 14027448523)) (node (lf 2056419) (lf 7674638245168773726220) (lf 2056419) (lf 2056419))) (node (node (lf 46732801122323) (lf 1026922976333217803) (lf 7969930297422576746566) (lf 46732801122323)) (node (lf 1531963) (lf 119860189937736) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 1130494776672829472) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 7453367392674450538516) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572230797) (lf 102265050841116) (lf 121506572230797) (lf 121506572230797)) (node (lf 6644359235) (lf 900825485704495168) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 1130512369932877872) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 999913476820959258) (lf 3326251) (lf 3326251))) (node (node (lf 12013854883) (lf 136350985551916) (lf 12013854883) (lf 12013854883)) (node (lf 128106595147973) (lf 9150611993433217990732) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032777) (lf 138003609157712) (lf 8121032777) (lf 8121032777)) (node (lf 3277145) (lf 7969786164642314584102) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 936849888703545382) (lf 155653)) (node (lf 1351717) (lf 9150422824656682041388) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 123151745466452) (lf 14564270279) (lf 14564270279)) (node (lf 136355080093924) (lf 138003609223256) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112711552868493) (lf 918820090991050763) (lf 891817192172601406) (lf 112711552868493)) (node (lf 130303739076749) (lf 109958276907060) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 138003608600588) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 882806691430170636) (lf 1728691) (lf 1728691))) (node (node (lf 10182981059645553156114) (lf 102263910383674) (lf 8781623065464292442182) (lf 10182981059645553156114)) (node (lf 1414164371814563866) (lf 136352864600136) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12691900407449987498056) (lf 1130507970812559392) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3219847) (lf 7969885233938512265236) (lf 3219847) (lf 3219847))) (node (node (lf 6936696433977169445004) (lf 10469687324) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13624729795) (lf 8412634137495366893632) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 1103509463866605616) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 828753601639006240) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335435) (lf 3359079) (lf 1044957170481561638) (lf 1335435)) (node (lf 1026915284114751620) (lf 9150503889449974857772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 136347495776340) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 828743704692031500) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 1026915282369413164) (lf 1071965575314260038) (lf 1695889)) (node (lf 7449468967) (lf 136347495596084) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 138003608666132) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130791) (lf 7969930265536739541004) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319061) (lf 981896874993221643) (lf 1071984269562069096) (lf 1319061)) (node (lf 12684992669) (lf 14630469718) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 1130496975964553252) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 8560081966206000955414) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 9150449837458353291292) (lf 14966595743) (lf 14966595743)) (node (lf 97926681115943860034904068) (lf 9150566950839874437184) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307497435301) (lf 134706147819630) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 122058140024864) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1613957) (lf 3539313) (lf 1071978768514269226) (lf 1613957)) (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9150612001129799385178) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944145) (lf 7010456379322219577356) (lf 7449944145) (lf 7449944145))) (node (node (lf 10805715085) (lf 12482723851) (lf 7674728344649111994430) (lf 10805715085)) (node (lf 4362477613) (lf 1117018059967332404) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 1130512368188047382) (lf 6107619411) (lf 6107619411)) (node (lf 9187586568371679461560) (lf 7674566191972782178324) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85232590957989897410068490) (lf 7114244107) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 15301689444) (lf 1581121) (lf 1581121)) (node (lf 123160269373646) (lf 134702523793446) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293463) (lf 999907978994302998) (lf 3293463) (lf 3293463))) (node (node (lf 10625756967207516225552) (lf 1008892085552283676) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687899719) (lf 109958277021768) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288199) (lf 1103496271069052996) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293511) (lf 8560226086891635212320) (lf 3293511) (lf 3293511)))) (node (node (node (lf 221195) (lf 3473789) (lf 7674728336952530599984) (lf 221195)) (node (lf 26941055131661) (lf 900822184887795764) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 138002266234954) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 8560027917512914272268) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 868363) (lf 7969885260326791331908) (lf 10403094675)) (node (lf 3557187603) (lf 12885590080) (lf 3557187603) (lf 3557187603)) (node (lf 12618104419557713788998) (lf 1130511268944838682) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1941725) (lf 7969786154746709934100) (lf 1941725) (lf 1941725))) (node (node (lf 15944730714125) (lf 774704901304713244) (lf 15944730714125) (lf 15944730714125)) (node (lf 7121298999747529801888) (lf 1116994970223018042) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490641) (lf 1130517867088445482) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277089) (lf 828753601236353050) (lf 3277089) (lf 3277089))) (node (node (lf 1335331) (lf 102266124582956) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 1117004865827668044) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274597) (lf 936859781019861066) (lf 7047274597) (lf 7047274597)) (node (lf 3260753) (lf 122058140057636) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 1071957877524906022) (lf 155659)) (node (lf 55528894275619) (lf 8265006130714777223212) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107668906181) (lf 136347495612500) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355080077512) (lf 138004280361064) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 112711552966797) (lf 1008892084880637963) (lf 1044939579503476798) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 981896874993221684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 1130491477332590612) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 7305766414088694906892) (lf 958565) (lf 958565))) (node (node (lf 85771907383428) (lf 105558888153099) (lf 8781587038866296668234) (lf 85771907383428)) (node (lf 105015911211163) (lf 123158993305676) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950553) (lf 1130512368859136032) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 8560226080294565445652) (lf 3318163) (lf 3318163))) (node (node (lf 8117414155484147122316) (lf 126454307012636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235375299) (lf 1008911876090396736) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 134702926594110) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 828759099197227040) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597603) (lf 3391851) (lf 8560081977201117233194) (lf 1597603)) (node (lf 11678310562) (lf 94565114216492) (lf 11678310562) (lf 11678310562)) (node (lf 120410416455883) (lf 1117012562409111638) (lf 120410416455883) (lf 120410416455883)) (node (lf 909415) (lf 7453151215494289850380) (lf 909415) (lf 909415))) (node (node (lf 1433759) (lf 1138740) (lf 1071967774337515594) (lf 1433759)) (node (lf 12819243183) (lf 136347495612468) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 1103469879702585366) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988264583272) (lf 7674521155976508391444) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14564139157) (lf 112157300195339) (lf 14564139157) (lf 14564139157)) (node (lf 4362592287) (lf 868438) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956933029675162) (lf 1103490771363348516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293455) (lf 936849887629803542) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 8486421093999130017820) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 918844280784126024) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074083391570215076) (lf 1130514569895690302) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506497) (lf 7969849211738563002400) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 909828291610361904) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 12482723892) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495239061920055308) (lf 9150612004428334268512) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 202317522337872) (lf 7969687071156861091852) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1450129) (lf 13422911560) (lf 999907981678657598) (lf 1450129)) (node (lf 532529) (lf 109963645616186) (lf 532529) (lf 532529)) (node (lf 14698569875) (lf 1103500666028621846) (lf 14698569875) (lf 14698569875)) (node (lf 3113076) (lf 7674584206371291693076) (lf 3113076) (lf 3113076))) (node (node (lf 120407060603027) (lf 1026940571136852058) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047604256) (lf 16643981418) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123160269275294) (lf 1130514568285077542) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244315) (lf 7969930271034297679894) (lf 3244315) (lf 3244315))) (node (node (lf 123705863954589) (lf 1116978477548781596) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821732469624815622) (lf 1008916274808094792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941383) (lf 1103509465208782916) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 8781695102167609573408) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1269899) (lf 3383707) (lf 8560181059691454447664) (lf 1269899)) (node (lf 1351106279510458380) (lf 981890277923356724) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 1130488178260787212) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 828755799320117260) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 864793387331960839) (lf 999913479639531588) (lf 12013723795)) (node (lf 12550824083) (lf 125357211287616) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 1130517866014703642) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986864191) (lf 122058139926548) (lf 7986864191) (lf 7986864191))) (node (node (lf 1279039888305586188) (lf 774704904928591900) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9445602264933327044768) (lf 9150593969139103825978) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345375905) (lf 1130531061228175402) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260711) (lf 936849887898239002) (lf 3260711) (lf 3260711))) (node (node (lf 3422904355) (lf 11543412780) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852101) (lf 8486484170782192386124) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121032805) (lf 134705074225226) (lf 8121032805) (lf 8121032805)) (node (lf 3424597) (lf 999903581887250468) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 8781505954281794551846) (lf 548883)) (node (lf 6778429477) (lf 9150449846254446313516) (lf 6778429477) (lf 6778429477)) (node (lf 15638077641) (lf 1117012562409111636) (lf 15638077641) (lf 15638077641)) (node (lf 1630363545429098570) (lf 1130534363923857512) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046286980775231620) (lf 85769020735499) (lf 936856486981271620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 112157300195380) (lf 3288719403) (lf 3288719403)) (node (lf 5436465229) (lf 134702523645972) (lf 5436465229) (lf 5436465229)) (node (lf 2007269) (lf 7674728317161321299980) (lf 2007269) (lf 2007269))) (node (node (lf 1252047976952643590) (lf 105560230330375) (lf 8560262142076933308496) (lf 1252047976952643590)) (node (lf 9224227824150619963546) (lf 136353133035596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 1130517866417356832) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 828750302432985110) (lf 3482023) (lf 3482023))) (node (node (lf 2214846487) (lf 7527109337371195686940) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128323) (lf 981890277923536960) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134604255219359170628) (lf 138002266783818) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3440955) (lf 8560081971703559094304) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3539307) (lf 7969849217236121141290) (lf 2483134469)) (node (lf 126455515504802) (lf 94565114232876) (lf 126455515504802) (lf 126455515504802)) (node (lf 927853687049044106) (lf 1117015860944044118) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833871) (lf 8559955859918876213260) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187857) (lf 112155286732811) (lf 1071971072872398928) (lf 1187857)) (node (lf 16040452267) (lf 119853881704500) (lf 16040452267) (lf 16040452267)) (node (lf 8265082710607389065360) (lf 1130494776001740822) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956299961) (lf 7010456383720266088468) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1777849) (lf 5772050443) (lf 1777849) (lf 1777849)) (node (lf 106115691405487) (lf 126458467762266) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305051) (lf 1103500666968145956) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 7969849206241004863510) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 85769021194268) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 9150503904843137646664) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029942616103) (lf 134705074126910) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195205) (lf 7674728328156437577760) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3449251) (lf 1044936280431722544) (lf 319495)) (node (lf 102816082649251) (lf 688180) (lf 102816082649251) (lf 102816082649251)) (node (lf 121509793849541) (lf 1035953265735155812) (lf 121509793849541) (lf 121509793849541)) (node (lf 974965) (lf 6272613637970259607564) (lf 974965) (lf 974965))) (node (node (lf 14027202705) (lf 1138774) (lf 7969930293024530235454) (lf 14027202705)) (node (lf 105564995961004) (lf 119859250413626) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308436063486623812) (lf 1130534358420930582) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056381) (lf 7674593213570546450452) (lf 2056381) (lf 2056381))) (node (node (lf 6862900449933387776138) (lf 1117015862219309152) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197744825) (lf 9150449853951027707962) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556769360) (lf 138003608813606) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391773) (lf 8781623039076013375510) (lf 3391773) (lf 3391773))) (node (node (lf 12953329821) (lf 94563637559340) (lf 12953329821) (lf 12953329821)) (node (lf 113263121064130) (lf 1035937872572366920) (lf 113263121064130) (lf 113263121064130)) (node (lf 8781695141208057757862) (lf 1130517868967493702) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375437) (lf 8560054952304818077732) (lf 3375437) (lf 3375437)))) (node (node (node (lf 42333143965709) (lf 3506559) (lf 8560226095687728234544) (lf 42333143965709)) (node (lf 97318390292621) (lf 1116998268757737524) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1130494775330652172) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 828759097855049740) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 102260219002891) (lf 1071978770259099716) (lf 7748434236364146507923)) (node (lf 1387172460461588500) (lf 112163608428616) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769431) (lf 1130534358689366042) (lf 66526963769431) (lf 66526963769431)) (node (lf 25636487230) (lf 7969849205141493235732) (lf 25636487230) (lf 25636487230))) (node (node (lf 121506840682651) (lf 85767678754844) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033730115) (lf 1116994970223198266) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005126304) (lf 138001058758704) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195179) (lf 999907979262738458) (lf 3195179) (lf 3195179))) (node (node (lf 12013838499) (lf 125355869110316) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535098593321028) (lf 9150593979034708475980) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 8121032777) (lf 1103500669920936016) (lf 8121032777) (lf 8121032777)) (node (lf 3424599) (lf 8781623046772594769956) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 999913477626265638) (lf 1204357)) (node (lf 94569074278532) (lf 8043681230626878980140) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 125351439925332) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676941) (lf 6051198665889813790732) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 11543085067) (lf 936857586492899398) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 123151745450036) (lf 3154468903) (lf 3154468903)) (node (lf 6510223437) (lf 1130514567077117972) (lf 6510223437) (lf 6510223437)) (node (lf 8121147479) (lf 7674737324360576057356) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237141) (lf 981894675969933323) (lf 8781695128555888640080) (lf 1237141)) (node (lf 12685107373) (lf 15301640276) (lf 12685107373) (lf 12685107373)) (node (lf 1558295504352788506) (lf 134705073881120) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 828753600967917590) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 7379562406379015110684) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 105560230510656) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425541) (lf 134704671424600) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211583) (lf 891813892027105312) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630814725) (lf 3441009) (lf 8560226092389193351210) (lf 4630814725)) (node (lf 7046832165) (lf 9150566939844758159404) (lf 7046832165) (lf 7046832165)) (node (lf 1679437) (lf 1117019159478976598) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 7969669056758351577100) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288604689) (lf 125351036878859) (lf 127558248497256) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 123152416636980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229187940496) (lf 138001058545686) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136904835801273) (lf 6272613642368306118676) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738740763) (lf 7114227723) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935583390) (lf 126458870415456) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101304989) (lf 1130534359360454692) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 7674728322658879438870) (lf 3162391) (lf 3162391))) (node (node (lf 10625612834976808796176) (lf 1035913683047989276) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1630279) (lf 1026930672914825288) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1130531062570352702) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 7674737335355692335136) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646737) (lf 3375485) (lf 7674701315354766327856) (lf 1646737)) (node (lf 837764100167843978) (lf 15301640244) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724033677) (lf 137998105485324) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 7674566187574735667212) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 15033524320) (lf 8560262132181328658494) (lf 1812127763)) (node (lf 105564995944592) (lf 12483117114) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106587207) (lf 1130496975293464602) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105533) (lf 999892585697067028) (lf 2105533) (lf 2105533))) (node (node (lf 8043618172539877081226) (lf 126450951569419) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557171377) (lf 102260353433658) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025212121) (lf 138001058709546) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522845) (lf 7010483408616565243930) (lf 3522845) (lf 3522845))) (node (node (lf 123708011454621) (lf 1026915279751774252) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457663250626) (lf 1008918473160163404) (lf 126457663250626) (lf 126457663250626)) (node (lf 1908841) (lf 138003609075782) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 882806693040783396) (lf 3490125) (lf 3490125)))) (node (node (node (lf 81000833945388945089052676) (lf 10469212171) (lf 8781623053369664536624) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 981894675969933364) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 1130512367516958732) (lf 14027448519) (lf 14027448519)) (node (lf 2056403) (lf 7969786150348663422988) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 1026922978950807610) (lf 8560226107782356140102) (lf 46732801187861)) (node (lf 34638576115739) (lf 123158724870216) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865737) (lf 1103475377931894816) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303889002688) (lf 7674728321559367811092) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 88521223348365) (lf 105563585773596) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 918839882737614912) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 1130514568956166192) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 1071978767440527386) (lf 3375405) (lf 3375405))) (node (node (lf 15235080355) (lf 7084387488397454164012) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 1035940071595622476) (lf 13490512069) (lf 13490512069)) (node (lf 136904835916005) (lf 1103509466014089296) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342681) (lf 855785095410728998) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 972878685722574886) (lf 286725)) (node (lf 3557072931) (lf 864785692092792876) (lf 3557072931) (lf 3557072931)) (node (lf 15638012103) (lf 125351037157460) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542600) (lf 1103509466550960216) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049477) (lf 85767544340491) (lf 936853188446388286) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 1117002666804314164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 1103509461450686476) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 909828289194442764) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981059645083369476) (lf 900825483422728203) (lf 1044957172629045318) (lf 10182981059645083369476)) (node (lf 1414162721943142426) (lf 13690896460) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691900407449987481672) (lf 1103489671583268896) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3227907) (lf 7674755343157132083220) (lf 3227907) (lf 3227907))) (node (node (lf 8117288054694580748428) (lf 119857237147676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161600707) (lf 8486421113790339317824) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 1071953476190060592) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 7305658338692754096160) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597579) (lf 3408231) (lf 1071978768245833766) (lf 1597579)) (node (lf 125355869642884) (lf 94563772039212) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 1008926169741606998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960551) (lf 7010429357724455305228) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302667) (lf 94565113888779) (lf 936859785516154954) (lf 1302667)) (node (lf 7449600047) (lf 119852807929908) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 1103509461987557396) (lf 123709085573325) (lf 123709085573325)) (node (lf 16645021926) (lf 999913475881435148) (lf 16645021926) (lf 16645021926))) (node (node (lf 14563942549) (lf 1008918473160097803) (lf 14563942549) (lf 14563942549)) (node (lf 1564735) (lf 15033172054) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1103478676735262756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 8781442895090918227990) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 7527172387765978988572) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 8486511185782886891584) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041039229124) (lf 138004682702958) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408193) (lf 1044936279357980704) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 855785096081817648) (lf 10000375941)) (node (lf 58827831877675) (lf 1026915280154820652) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104516) (lf 1035947768177016922) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7449944113) (lf 7305604284502109274124) (lf 7449944113) (lf 7449944113))) (node (node (lf 11879456909) (lf 12483387450) (lf 7969876249829001691198) (lf 11879456909)) (node (lf 401453) (lf 126450951569460) (lf 401453) (lf 401453)) (node (lf 5839151171) (lf 1130514567211335702) (lf 5839151171) (lf 5839151171)) (node (lf 9445854496202495295672) (lf 7969714097152671875092) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102815008792731) (lf 136348770959446) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356162593) (lf 136354743648356) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708908190) (lf 138001058676774) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326231) (lf 8560181045397803286550) (lf 3326231) (lf 3326231))) (node (node (lf 10625756967207516209168) (lf 9150593952646429409308) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 56630687883331) (lf 1117002666804428872) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288167) (lf 1103500669115629636) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342663) (lf 8781587015776552484896) (lf 3342663) (lf 3342663)))) (node (node (node (lf 352267) (lf 3506557) (lf 7969876242132420296752) (lf 352267)) (node (lf 24741897609229) (lf 900825483422728244) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 16846143605) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651122103079349665842) (lf 828753600296828940) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12013707411) (lf 1138794) (lf 8560181070686570725444) (lf 12013707411)) (node (lf 3959840803) (lf 12885606464) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419557713788950) (lf 1130512368456482842) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1941693) (lf 8560081965106489327636) (lf 1941693) (lf 1941693))) (node (node (lf 18143888187405) (lf 94568469331996) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545776) (lf 1008908577555529786) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025113761) (lf 1130522265135022122) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326241) (lf 828755800259641370) (lf 3326241) (lf 3326241))) (node (node (lf 2617548835) (lf 105564659515436) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 1008918473160179788) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032807) (lf 1130517869235929162) (lf 8121032807) (lf 8121032807)) (node (lf 3342673) (lf 1044936279626416164) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 7305766428382346068006) (lf 286731)) (node (lf 3557138469) (lf 8412580083304722071596) (lf 3557138469) (lf 3557138469)) (node (lf 14564270277) (lf 1008926169741606996) (lf 14564270277) (lf 14564270277)) (node (lf 61030076801099) (lf 130856782831726) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 6346382602072256233604) (lf 1026906483658555403) (lf 1071961177267748926) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 1008918473160097844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297862) (lf 1103472078591655956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958549) (lf 7674701295563557027852) (lf 958549) (lf 958549))) (node (node (lf 1237015) (lf 981890277923356683) (lf 8781623067663315697738) (lf 1237015)) (node (lf 102816351084699) (lf 125358016593996) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885001) (lf 1130514567882424352) (lf 16711885001) (lf 16711885001)) (node (lf 3326211) (lf 8781587009179482718228) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615890572) (lf 10469851164) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8338874188302428700867) (lf 1035933474257272896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1035953273856082082) (lf 138001461477438) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522869) (lf 7305703374689027883040) (lf 3522869) (lf 3522869)))) (node (node (node (lf 873787397950750852) (lf 3441003) (lf 936849888971980842) (lf 873787397950750852)) (node (lf 126455515504802) (lf 1116987273641623596) (lf 126455515504802) (lf 126455515504802)) (node (lf 120410282221763) (lf 1026943867054456918) (lf 120410282221763) (lf 120410282221763)) (node (lf 909391) (lf 7674512144379207122956) (lf 909391) (lf 909391))) (node (node (lf 1695903) (lf 102258474123275) (lf 972891881070067792) (lf 1695903)) (node (lf 16040468655) (lf 1008926169741606964) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 1130491477466808342) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264583256) (lf 7969669061156398088212) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1515681) (lf 1117004865827602443) (lf 1515681) (lf 1515681)) (node (lf 4228341807) (lf 16643981398) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029609626) (lf 1130514568150859812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326223) (lf 122058139942934) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 918820093004709916) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 8265060189303468556360) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 1130517868430622782) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522881) (lf 999903581618815008) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 936849889374634032) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 12885426228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 1035951066711900256) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317522337840) (lf 999883789067042828) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1712273) (lf 13690830855) (lf 8560181067388035842110) (lf 1712273)) (node (lf 106114751783085) (lf 112162668904506) (lf 106114751783085) (lf 106114751783085)) (node (lf 119860928987282) (lf 134705073799190) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105595) (lf 7969732111551181389844) (lf 2105595) (lf 2105595))) (node (node (lf 120409073885339) (lf 1035947770391609434) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926222913568) (lf 8043645209526441345082) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610177917086) (lf 1130517866820010022) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277083) (lf 999913476552523798) (lf 3277083) (lf 3277083))) (node (node (lf 12953329823) (lf 11543150636) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768226848774) (lf 9150593976835685220424) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 1130514570432561222) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 828753601907441700) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1400971) (lf 3408255) (lf 8781541988576371720240) (lf 1400971)) (node (lf 1351104630041640972) (lf 1008911876090232884) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 1130491476795719692) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 7453250294686092181516) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 864793387331960843) (lf 8560226106682844512324) (lf 14161207443)) (node (lf 1387172460461703204) (lf 126456722931776) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48934106603593) (lf 138003608715290) (lf 48934106603593) (lf 48934106603593)) (node (lf 25636552814) (lf 1044936278552674324) (lf 25636552814) (lf 25636552814))) (node (node (lf 88521223397525) (lf 9150359765465805717532) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602263833815416992) (lf 1026922976736215098) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397716005191888) (lf 1130534359763107882) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309863) (lf 1044936278955327514) (lf 3309863) (lf 3309863))) (node (node (lf 6644129827) (lf 11543429164) (lf 6644129827) (lf 6644129827)) (node (lf 57729796874309) (lf 981896876067078220) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258185) (lf 138003609108554) (lf 7047258185) (lf 7047258185)) (node (lf 3473749) (lf 8560172045895129923620) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548899) (lf 3539297) (lf 7674737338654227218470) (lf 548899)) (node (lf 55528894341157) (lf 7527172396562072010796) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143177) (lf 1026943867054456916) (lf 15638143177) (lf 15638143177)) (node (lf 1630363545429098538) (lf 5534689831825006821388) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 253969) (lf 1116978477548142599) (lf 122058945527876) (lf 253969)) (node (lf 3288719399) (lf 1117004865827602484) (lf 3288719399) (lf 3288719399)) (node (lf 6510223439) (lf 138001058529300) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 7969876222341210996748) (lf 2023543) (lf 2023543))) (node (node (lf 1252047977422446598) (lf 105560230330379) (lf 8781623070961850581072) (lf 1252047977422446598)) (node (lf 9224218816401005428890) (lf 704596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 190221619183690) (lf 1103500666699710496) (lf 190221619183690) (lf 190221619183690)) (node (lf 3383707) (lf 7969714098252183502870) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 8043618171436002656284) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 1008911876090413120) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604255219359170596) (lf 114361558278224) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3473723) (lf 8781442900588476366880) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 8560181056392919564330) (lf 4630618117)) (node (lf 3288653861) (lf 1116987273641639980) (lf 3288653861) (lf 3288653861)) (node (lf 981897982156300426) (lf 125351439925334) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449960527) (lf 8781316788803793485836) (lf 7449960527) (lf 7449960527))) (node (node (lf 2214731789) (lf 5637570571) (lf 122060287705176) (lf 2214731789)) (node (lf 12819226791) (lf 1117012562409111604) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 1130496975025029142) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905775456441) (lf 7305604288900155785236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 972878685320429716) (lf 119852807913479) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691405471) (lf 14630600794) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853197) (lf 134705073913892) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 999903580947726358) (lf 3227925) (lf 3227925))) (node (node (lf 53328528793629) (lf 1116978477548601372) (lf 53328528793629) (lf 53328528793629)) (node (lf 1026930679425286276) (lf 109956934828104) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 138003609010238) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 7969876233336327274528) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3473785) (lf 1071957878195994672) (lf 581639)) (node (lf 6862972516324592599178) (lf 704564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 9150621013826612281444) (lf 112713566560397) (lf 112713566560397)) (node (lf 958563) (lf 828750301761896460) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 14630469643) (lf 999913479236878398) (lf 1204243)) (node (lf 97318457409680) (lf 123157785346106) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308436063486623764) (lf 1130491477735243802) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105589) (lf 7969741118750436147220) (lf 2105589) (lf 2105589))) (node (node (lf 8043492070650799079562) (lf 125351439925259) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691323553) (lf 7527172404258653405242) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556769312) (lf 1130531060959739942) (lf 193520556769312) (lf 193520556769312)) (node (lf 3440925) (lf 8781695096670051434518) (lf 3440925) (lf 3440925))) (node (node (lf 15100813469) (lf 94563771777068) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177416278210) (lf 9150620998433449492552) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9076843046387410583718) (lf 1103500669249847366) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391821) (lf 828759099465662500) (lf 3391821) (lf 3391821)))) (node (node (node (lf 42333143932933) (lf 3539327) (lf 8781587024572645507120) (lf 42333143932933)) (node (lf 95119232770189) (lf 918844280247222324) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 1130496974353940492) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7010555458514021908492) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 102260353220619) (lf 7674755370644922777670) (lf 1220629)) (node (lf 16711688377) (lf 13422461000) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882121) (lf 1103472079396962336) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018081) (lf 8560145015501272629268) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 1026906483658752028) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570601027) (lf 7527172407557188288576) (lf 5570601027) (lf 5570601027)) (node (lf 9445746397715736690848) (lf 1130507971886301232) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3244331) (lf 7674755346455666966554) (lf 3244331) (lf 3244331))) (node (node (lf 15235063971) (lf 126455380754476) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614661) (lf 8486529206778466173004) (lf 114912455614661) (lf 114912455614661)) (node (lf 991337) (lf 122059750285392) (lf 991337) (lf 991337)) (node (lf 3490135) (lf 828755801064947750) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 8560226090190170095654) (lf 1335429)) (node (lf 125355869642914) (lf 8265060173910305767468) (lf 125355869642914) (lf 125355869642914)) (node (lf 50032947060803) (lf 1117018059967332436) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676909) (lf 6124985642184786214924) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 11543863340) (lf 972886383511928902) (lf 1187979)) (node (lf 4228243499) (lf 125351037141044) (lf 4228243499) (lf 4228243499)) (node (lf 5436448785) (lf 936830094205911060) (lf 5436448785) (lf 5436448785)) (node (lf 974951) (lf 7969885229540465754124) (lf 974951) (lf 974951))) (node (node (lf 1319063) (lf 1008916274136809483) (lf 1044957173837004888) (lf 1319063)) (node (lf 12685107357) (lf 15435874388) (lf 12685107357) (lf 12685107357)) (node (lf 1558295504352788506) (lf 138003608764448) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260685) (lf 828759098526138390) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 8043645193033766928412) (lf 10805829787) (lf 10805829787)) (node (lf 97926090784102505085681668) (lf 1116998268757917760) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 16443490488) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 909828290536620064) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1155205) (lf 3457393) (lf 8781587021274110623786) (lf 1155205)) (node (lf 162734700544036) (lf 8412724198492798189612) (lf 162734700544036) (lf 162734700544036)) (node (lf 44535388921925) (lf 136347495776342) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040706222) (lf 6125012663782550487052) (lf 16040706222) (lf 16040706222))) (node (node (lf 5436088337) (lf 7113965579) (lf 130856783380590) (lf 5436088337)) (node (lf 1450033) (lf 1117015860944044084) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1130507970141470742) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360920) (lf 828750302298767380) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85231410240267290920763402) (lf 136348770959444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299262110) (lf 15033253984) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832738461) (lf 1130496976098770982) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 8560172038198548529174) (lf 3211543) (lf 3211543))) (node (node (lf 10625756950164884652048) (lf 85769021210652) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 43435608825923) (lf 109958277005384) (lf 43435608825923) (lf 43435608825923)) (node (lf 135805726957799) (lf 1130534361105285182) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211591) (lf 7969885240535582031904) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13422952580) (lf 3391869) (lf 7969849220534656024624) (lf 13422952580)) (node (lf 837765199679471754) (lf 15435874356) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306155323533) (lf 137999716098084) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 7969714092754625363980) (lf 974899) (lf 974899))) (node (node (lf 3422740499) (lf 15301959780) (lf 8781623061066245931070) (lf 3422740499)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1130500273828397082) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007277) (lf 8560054943508725055508) (lf 2007277) (lf 2007277))) (node (node (lf 1286173) (lf 126453166194790) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 1008908577555513402) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212113) (lf 1130507971483648042) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178785) (lf 7305631313796454940698) (lf 3178785) (lf 3178785))) (node (node (lf 15100813457) (lf 1035922479140732972) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 1026932871938080844) (lf 1646665) (lf 1646665)) (node (lf 7047274597) (lf 1103509465343000646) (lf 7047274597) (lf 7047274597)) (node (lf 3178833) (lf 891813892295540772) (lf 3178833) (lf 3178833)))) (node (node (node (lf 81000834017446539126980612) (lf 10470121500) (lf 1071978768916922416) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 1008916274136809524) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 1130514566540247052) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 8560081960708442816524) (lf 2056371) (lf 2056371))) (node (node (lf 46732801122309) (lf 1035930178205564986) (lf 8781587036667273412678) (lf 46732801122309)) (node (lf 34638576050203) (lf 125357748158536) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 1130496975696117792) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 7969876226739257507860) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 109961632350236) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 918839882871832640) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1130517867491098672) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 7305649331493499338784) (lf 3391789) (lf 3391789))) (node (node (lf 12013887651) (lf 7527109346167288709164) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035271) (lf 9150621000632472748108) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608659657) (lf 1071971068376105040) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359067) (lf 882806693175001126) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p34460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fa942c48101654a0e0d48342a503030c925527f857618fa93ed27d24fe31ac0b08c6ca4ff059c0b18c8aa4fb323466b816518dd498e3489262a4f71b2c17b833aa4f302bc31f527788da18fa93acd0f032a331a931c2e124c549ce0c88cff0326065466e91e9196d49c61259267813a482c3ba4c73a4ce31cc63b526f815e02c41a1526d8362153a935c1eb0b7208aa934c84d0ed5499e13482651a4933e611b8cf8a45b19246a7411980a602749168118a4cb030404e526385de07f4181479190da1e42930c5b50b72378292fc69105de47143564c7384c631ca92ec62d1691373e6a685b91b9d1c6e42d871aa297199c366914b108d496e38b86f2a38f1a2c38b91c6a4b344d440c52579baa49446fd51f58b2e199c8fa8818a4ab0124047525390b61dd2928c4892469493e0c98163013a01f4926c72510b21c62925c06b007e023a924c6cb0c522dca923c6d50da6047c922c11d0311490e36a86d3007e01040c6518588f64612920c47708f2373a388c7c7013a1c44397523f8e52027291ec6491ac948ee04e83cb0e5248e642687c0a46f015402b8d4aa30b01ac3649184a46b1b242a7521d8d9211dc23c8d7d17fe35ea8f4c06d23d147f65ff8ddc86a7478490e835323f9487e06e9230a423010c8bc51ef8c92366a382c07108f602ca1a9d21123de0adc36586c906a60d0c11680a7015e06440d8802d03ca07c421d921f1b06014c6b48def0e0a098c1328c72a43b0adc8ec921ca3fb1b5436786cb23fa068c1b7833aa46748b404e5231a4560272917c84d0e8148b63a0884d0e5148ae3959193022148a620085d0a44f1924676522580ca019c66e51e380d605f48f1522390b21cf290ed21d24430adc116521d8daa1b4415b806b243a0a248f086d30d92007c014802d23f647f405080af032206c40d1808f087606246b481e52442014c69c92231b051d3e41b874ea447098c38281291b291c16150806708ee184412587750e0a1c9c04e80bd1a3d47f615b91fca4430adc3658343243f06c40d68cd0a43b1b2c0fc825ea3d7085461751e1a3c247aa90dc199022148660b89202a42f17fc11151eba3fa02c436491eaa42b216c3a552118daa1b44365828d052201bc1599210a4270a44908c1f304bd483e242854e8f7b21643de520d8e96482e42d87268e031c04904c75f037d481e0de9205813a479e8f3875ea4071b2c364920180da05628f2d1e502c601ac64451ff86860ab41b743538d96068c1a9833ea3fb1b2c1a151fb835247328fcc743106e1db28fbc7610e6b216c39a51f590da211a8f7c6cb00de47ba8f9c0bf1c01461622984368edf01c48c2470d8e1a1dba8f8c86f105b218441651e98d961b248f451ef8566096a10fc21f003e089a8f6c06d23d147ae2a78e10a3d303ac0ae51e790b21c928f2c15f02c2058c6558c8923c7011c04751e1836238428efc0a123bb028c1a151db856e47660f8822c907f193c38ac715107d475e368867b0cd6010c02285aca3ab0df41ec51d3804200b410e51d1808a458a8e7c69f10d71bc438bc86b0e2e217642e86cca39b1b2c36491cb80da05728dbc4890a9d0cf6244856e86770cf4056833a897b13fc25085f5097907f68db879083f707ec0fe8686a34f0c8c29f91a6a393020c23551c78d321bca8e2c8510f0f21843c351c38d460f1427251c1816215323c4c6cd0ab21e2442f51bf83ee00ba8dec5570d1e130440887ed09ad46ee1669156a37315543f5878990c2203a389c78906961c4c3d451b790da1e128dac2f123131b348c487888d5f1a2c35751b38eae1fb642a87eca3631fa43ffc86d0ffd46be0ee8578a35b1b2c189831505d609628d5c8550f1146a629f808303b6062a8d3c1d90106062a8d2c3230dd5468e1588258a3431bbc326886b10da20e225ec6ab0aaa214c42a8810896712cc05284bca33f1a3c27784c109a946760fa81f32331466e189919900de07cc1598258a30312248c0456d870a15b25ffc07109060e1421d4bf797ee177c2f68bfe97ef2fec2f38bf68d8f1bdc36343178d960c7418b51998d960c5a8cbc3210dd500160048005000211c41f384df0792044c8cac7c3232720dc3a15191835e046a8c7c0ab005d4636346859b23171b3440e918990aa218a0fbc1f503ee1a1a8c3c48307a94616242843aa30712340595181834a151a8bfc6f90d8d45f635286c4a2f714ec2355179882a017a8bbc5090d8d45d634986c6a2e7159c8b8c47f097545be05681e2a2db033402f516b8822017a8b4c8590fbd459e15786408adb01c424184328ad715b42b586ea8acb15942af86eaa2cb11fc25d80a10a954576038837f22b915261be83d68a8b15240578544a2b311f48ac5163819e102c02f5161834a159c23f854aa2bf11f420083d6a2bb113c23d8432a2b711f420083d4a2b3100425d51578d9a0d2442f88610f4d455629f83250dd5454e29f86eaa2a310848a7c517229b1b343ff914b90da21728a4c2b504b5451e0fc8256a28b108430c51438d161ab42cb88511037218440d514184d644fe36687811082219289ec621227714ec375513988421472258c4a9096202ca89bc6f1109e44d6436886aa2671a0433b85d70ba244c615c822ca25f1a2c357865f05dd44b61648652846b07e41588234a257131428b5129859209aa355c68b0d55449e24d84a117e9) (ReplayFast.packedGroup 6 0x4bfe97f93171ab54e163088d64a707019c08c53818c2232da9bfcd6f0b7234fa9bec2a31a7d4dee0ae937980524b329bbc19d19a247a4677530d9a9236fc364867b0ce6176c6d585b9188d211642287b10f5e0d3a8f3d1e7261947f636491fca43b48746c45375887a12da9b9c7c707914cd699a8d6ea6e336bc23e8daaa6df12342408dfaa6db0bf499c53138d921b2c6ee8d691c222ffc17f93131bdd4dae95a81c4a6d335a42448d60a6cf066c6db535f9b7e3524364867b0ce60ef49af53658f7e1f3642d87cca6c701bc15480b2886f01c421b53619a7e4bac63a535f8bb616e43148c46a6bb31ec9758d5ea6b71b246d791611a094d660639352a6af1b2421dc071087549263169248a6ab184456e5353855602ca99dcde71c02184499d533f9ade4bac64441ed8e961dd43e681eca6770ef433d86730d964cec6a752fb85724bea126c24d0a9d317e155863e98bb066c032933e849b12242468de283df029405882d683db0bfc14f819b00ca1b2c28a80170c2210a41278905049a10f400981e903de07b413086ed027e057c03c914b18ba317c0248094a6a312349a7c2b90c7d4d3624692e8933b0d1c4ce5335a66a35929a5c0b10a9d4d2623f854ea68f11fc2b1854aa68b0a641518d40a6871b249a0c48d0a9d4cfe06e8118a67b3554708867b0ce61b2c6ee933b8bb616e45b952eb85524baa99cc60f22954cde314862d249204ec4e54dbfa3c236fa99ac6491ab54cce05282daa6630274394884d0f820f2c2d8863aa65f09944fe532d8d9601bc15a825f005a1b24243843aa6570ad431f53299a4636fc8f282ff04c205140098248a64f1cbc04e532599aa11dc6635323909a1c1a990d2f91abe0a846df531f814202b416b528982b24a2467a531d85fa452a97cc29f25f110969888db70346347a00bc29f05fe005400b8145084a093a920d2411bc611d46f9531b9b6e06bc65f53198e4a02724fec34705fe27f298bd2ff0532357a98ad315054a0a9c6a453159ab20a8c6df51fda3fa37ba989c61116d54c460d281b11a09212643088490ccd4c3e67781a519ad4c363648ae8a6170df41da530985fe0cca983c0af260b02b431f52a1815a029c36581e503d64a82981c5b10c854c066b792df1a794bfe14f82951aed4bf605780ad08ea11dc6ee8e1125f7173c32152f9854e35ba97bc34505b5479e36486cb06522b523b6c09d23ce071231ac19524061b5436486cb00da057407286d3036a063c06380d702be0a740f5806702221cf43a18859106e1d7c395876d037e027411585510d9201b423686350166152c1578e10a5eb48bc3a652f3a53a2d4a905c019013a482c381472d8e5a09243bcc80b0ef14bbe9778cf4a5bf07cc96f52f1816212ea977c2ff1add1ede42687b6a5db07cc14647c78f461f1a975c06b0d9609d412d52e9855e18fa926d24d01394b9e0f9821ca5cb216c971c7270139483617f809d241a04fa8b4c09d094645a439252e19ab60bfc6bb420780de081a96fc6cb00de09cc12e529b8cf619cc94d52dd81ba044296dc2ff04914b662628518a5af0ab419f5255815a495296ac06704911dce3b98856a5631a2c95852d3855a0a22968d1cd01ca063a962c2c5069d4b0e1948348a57b1b5436886cb05220a3c95dc2a904bd081e3658206a57321bc3c9c8610f254ad69178762a4ab028416d4cb38da61b2436785450a9e12a42bc4c8d81a20b6a645c7e70f461c8a471c47d0e430df41ea470b8ef2202c39044bd85560b6a20fc69909790cbe03580c704fa4952109c1e10af1081e0fc82b104bd056636a8c8d036a1b4c96181590312322c95d898e82b3084c0d591cd01ae01b436486cb02b2057c95a92b92586323410388e3253a065c088873d10b21d7c0e085510a89084e95a8c8d0daa4a7494f86cf064e06d41b482f7026a4b12103c32f23d206d410392bd0d9e1b5494e929f064e06d4957836a840f1b2459b88e511c647a403686cf0daa4a7494f832706d61b4c3658cb314c2081c109820f13f24b440ac91cd031e023401580d704ea2c4c21c8cb7198e092c20f87790032202c38552d1a3d24af2967c27d05ad4b36155822ca5971b34428886110bd4b263c5877390821dca646cc8d11ce4b0c95a929d253e1b2436581d5039e263c0ac8c8b2577298407e8b20991b4b0c95a929d253e0c9c36a86cf191a0da268cc01d007e34260c7815a991b323436986cf05ee04d45a68d191642134c27d84fd1a122cfc95d8b02a58f48140e152c596422d3459684f11c094b0e95a8327253a4a7c960c6d50d9e04940948368a57f0abc94552bd8356334295dc40b0af14ae63658adca56f0aac8ec52b58d962b7453082e106061e6c3d8887725674a6459652b18d321ab2957c06d0d921b2c0ae81590daa1b4c014801d01ca087413e818ea55b21bc400c86110014aae166834890a7215442952a98e5a0272953cce323d232fa952c7f7102a21d23f5c8610fd54a8e34882e105e14a8612f8d5e9c1b1b2c5ba8b6f16e61784706529d868a1b2c94e8adca53f1b2c5a9929d86522bc294dc5d30bae122c31f52998d421bca94bc2e105dd4a566d684771b7d4a4e03686cb04ba096c01480ad23994a46072815ca51f067c90c51e9834e47a2946c06d0d921b2c072817702b5478e06291e2a517120431f528999ba18446745287891a)) (q (ReplayFast.packedGroup 6 0x686339813d015e4ba433d85db18fa068409e80af25d219cc33d85db01421b543698cd5034a378c8db92eb031647949268d4b0b664e5c6ab524da3ca4e5c93051e58d921b2c56d8b35027626326f1c6730cf6176c36a86d30d921b2c6ac8de3272e38542db8adb166a4bbc09d92eb0316263266ac673034204f405792e90cf6176c0509312834319cc09e80af25d219ec2ed81a118fb37cc6e78c658c522d220d0c13d015e4ba498a8191034231940d28c7d25d633548dbc6cb23ca353e17f935499ab19cc33d85db2482019436986c90da21b2c6ac8cd51c02378c69192ef01ba02fc56e8ad515b6046421085b7078a2b3c70a8acd0822118263ec6730cf6176c92092370daa1b4c3688467031646dc63e8d4f18ea33ec923c44102c6260263ec6d10da6119c63e9328a36f1b2c7008c89248e110417f8ace98cb19cc0d0813d015e4ba433d85db246e02b405386d30da21b2c99e8d6925d6096c12f846704c207948db41a1827a02bc9749315248248dc03281a1035e4cf46b492df1a7237ec68f92eb18ca3212923c0651c024cfc9808d2318cb110405d8035249d04f6632813d24a233ba09ec13d00de0aa463280cd0166491c67a8cdb19d24bac369867b0ce61b442ed8ce70b724ca4233847f19dd319692386cb027a01bc154825f18ca36fc06680b3249a0ef49af93710c8a36f2926c13d048a31949ae92df1a5600d46a48055248e4a546d68065262a1b2c03782a904be07946d58379249a32fc06e819900321c0c42d8727013a02ec05b935b1b6d319692386cb027a01bc154825f003e4bac632925126460334059933926be4d846f88df326df19146f353618da21b4c2338e1124bb4ca4313925ca6bf033400f934d880e017a99cc0cd07a6017a991c0d508fa02ca632d247262a04f403782a925d61b4c364867b0ce61b4492085db249a4c8c9728467267231946638df31b9e379c63f8b3516922c4405d8c5d098a454299cc6d10da64bac233806f05521b2c12d826104be19cc33d85db246e079412291b7a36e4bac122932918fa4d8499c8d4ea6531b249948b3498fb16e46ea8c7d267311043198b12a6532d242108b10a36f019466a8e01267e4c046f180dd236d4c8e6f7813d00de0aa492380cd0ce619ec2ed80b3091e4c4e9cb86730cf6176c6aa86c926262cd49308e10a6271b2c28a8e1118ce49845a48adb0c1e1bb617e86ed22954b9606a925788fe02ca926c6cb027a01bc1548d0d04bd491e09e924d091a33bc09e924d0916491a926c2a90c7d491e09e806f05521b2c12f934d1a1a37bc9a6923700ca4bac95f86cb00de0aa412f81e504b6098496f8cd101ba37ec6ee8d39190a46de1bc8035088202ec03f801926461c72686c02902350936926807e827b19ec33986cb049a3434944819b26ce36b46a48d5f1b7e494430885db1b564c342dc813d16e534366868ce3269a4dda686d34d26cd093691286c91a1a4a249239257049a363c09791b70a9e36da8dbc48925c90936364824d236e37ba126c3bd05fe1b243658add0c2209347085257a48e343494486730cf61b2c2ed92571b5a35246d58dbf019a16e4308930d16e604ec6db8d8f1396490c02f8135025e32ca92bc6731a1a19ec2ed924725121b2c17f92571be6373c56d5257a48e3434944933d246a11fc17f86c90d962b5417f80a50ce619ec2ed86d30da21b2c56e8adb0c2210846ac8de3159e16dc23384611c2a00fc8b552479a1a4a243648d5f1ac647948db8d68a3fb00fc02f51e59ade3184364867b0ce61b2c6b085db26fe2b6c59a8b491acf0bf428a86ed26713436686934d19dd34366868d6723ca122c92882af019a02cc6db86cb05fe231a8f2d37d244a4d346db934d25d20bfc8f286cb19a2377456984df026238128f2d23708da334468f936f01ba02fc9184d67a69a35a2686c11f1ace4e349448d0d23ca49449be8db724a20ef49449225248e47f417f9251077a1b2436584770c2224045b581ed1a3e216c393809d016e02fc642925708024e52923d2511c21479608f86730cf6176c36a86d30d9647946d68d491b5636fc9af85b90c222dcc09d92451395479636493890d92153c99e4d0d823e34340908d949a1b19cc9c6867b244a359c97292510bb611fc9be86cb1a1a35246d58dbf0b7218449868b730276491c4e54d0da46e11b405286c90d960bfc8f28d0d16d6184469180bf013a1c9c42d874b0eea4ca40a151e5a676495a686c2ff0ce619ec2ed923708da1b2c8f2861103da2dcc42d8727013a02fc67d85b91a19479623680a51ab2348c0f580bf013a1c9c42d874b0eea092413091e5027e036c08e8caaa5cb4e641de847d1bde11b49be8db71aaa384468f8dfb2626015405f92e503d94e666f78db7267b384417f861126794e5e20a860723ae017a9c6c11f271a4ba29c9cde7017e343a9b4cdaf017e34126b3c11f272648946b39368a72b00fc8b653698d92153c6b44d6799fe358c6b784771a7e01549be8d67013a02fc6b2847f1ad1359e6b784771a7e0154394884d0f8235a49b4847f06f24dfc6b283cb07ce048c6b35393a68635a29bed37d053e0a746a4537da6fa357a9c6d38d014a4e4615782daa71f09240f58d54a71b1b3c36a812106d11ce641b8738a7170ab41a153898a9e37ba9c3c34703794e069c08cd4a62f35f46ad86111b11) (ReplayFast.packedGroup 6 0x1074381899305951bb630786ed1595264e36489930a9e356423f922c93271b244c989ff8a9e01bc36580b108fe096c13b8649046e34ca4c9c6c91326153a4cfc5510389264e03786cb0162096c13b88a1846e34f2381c13d0342228468f8d55018600fc36786d506d61b241a38e110e0618a45d147038336019405e8055268a11dc04e8729109a1f0436786d506d60d1c4c9872d0e05264e28a8c6708ee015433d86730d96176c6ee83790b720f445a88ba90d424db2450c6cf0daa0dac369818b1a3e1b2436583471c22319c4768c848e0738443248dfa883b4d140cd80650d92350490e8d891b060b2c01f80c30a9e015423f84891afe35ec56a83790b721ca442687c100be0f7c1e542cb8d924d2c124c06f0daa1b44365921304b507b609e81a1268a066c03282bd11420b2c20e806b018602cc236847f091248dc38182ff13fe32fc393885b0e961dd4124801303d605140f68d588493030c01f806b0da61b44124824f04c21844049846122d6192c70a4703a47a35ba20ec13d03421b3c36a836b11421b4c36886cb051a062c4c9841d05961b249a4813d03421b3c36a836b11421b4c0c5899305fe1b44146870305961b242a781eb00aa0bfc9a2819b00ca11b4244899f10b61c9c56a89ffa67637524cfc2ff00ca1dd40f6824904ca32224c9c6c90d9635bc6308cff18ee0d1c476c163133e264c6b389a291434d1436486cb262e35046ad92e1243a36244808b6b03da360c42d876924a249ac6bd479d825e36820d0c13d03420ad493c86d10daa01bc15a86cb04b6097c0f982910f3a123406180b28f3b360c6aa82371a71068698381a08e5b100402f441d99f64cbc63a42cb9a5635520d0c1a10d924d046f741a1827a1b240d088ed22c22d3c8f1872d13fe478c17f80d30d9245849a2819b00ca355402a88a110b61c9c3ce841d013a0b2c0cd9308883b04c436491611c0a1b2c211841d16b211740928dcb194a134c5b148a180ca1d2c3ba8c7d271d1cb617f813d268a066c03286d50d921b44365828d190a099405c8a011142280c2118d55013a07ac39651e38d9245846c14b4f8d9245846b448ed8342120409e93450336019436a86c90d9e1b2c1b591e31a7e350467d82ff068e02f44768b53169e108c04e8d550e4a152c42c85510ebe07128f1c1a109021b242a78d2a9bc71cac04e4d2b80aa1b3c36a813d06d64d140cd80650d9635a417f8d831a56347c1a380bd16a6108c04e872b106e1e7c9844d2b8d9e1b541b591e699cb1b5436886cb051a35a46c18d1f265e3212381c6c90d962d3c500834704ca31ba0d0c1a10d924d046aa41a1827a06849a18702997f11bc932470380aa4d140cd87031ad20bfc0f58dfb08de032c0328d8301820274393885b0e961dd41248c7d84c2492c8f1815f194a036c09f47038daa1b4c368828d08ce35a417f8c850e0637ea4ffc12f0daa1b3c1b391e68e071b2c22089ff04ca360a0d0c13d268a1b240d09341018601540cd80651ad20bfc0f58c6d0e4e216c3a5877504920984925870302be04fc06e8cd098db37ec56ac46f013a030405f8d008e07030c36a86d3248a492a0d0c6d50da61b24368846703164d046b482ff0e0504f6365813d014e02b40c881a119c633a466d806900aa0a8c983928919ea4b7c975825b04be11dc66c8c6d04c2007c01a8ad5049a02dc9874ad588861104672916319d9068609e80ad014e1b2c0d08ad51a9231f46af92df04be34ac9af82391b7931f656a8de3252a36fc98a813d1a924a846d681a1032202843088c7d197e4c44923840123fa01540328c7b016e0274393885b0eea017c125804304ce34aa923c13d15aa06846a48dad1bc636fc3088c7d0ce632fc98881a5252a4c54950805500ca064405780a1014e1b4c33d86d126d20274393885b0eea092c1309247007e024c9a684610ba649761be83fd07ad491e6d78dad0daa1b4c3688c7b08ce062c2208163135d32fe0d98bf7825e363a56ac1a1027a02b4053867b0ce61b2c6f18ad51be62fdc6b1825f005a4d7c2e98df122be4dba5fbcdf30d960bfc3148adc95ab378c0d0813d015a029c33d86730d962b5412f802d24c21b2c09e80ad014e2b5412f802d0da64bac96f86731bc60684057866b0cf61b3c368846726be174c2d483d7080a1afc92e8e01191238542208bf695ab04f492381a51bc606840508ad5080247f465f524d8c224bca65fc6d50da61b2c0c58cbf05fe4934308929d13322d4c960927ca49b1b2c6918c8902c625ea65fc6c90d9635bc6308c7719fe058c4c3897b1ace263a56ac1a5197e2b52923c6731bc6068409e80ad014e19ec365924725d6097c016924d24c34d7c2e9915ea49b19ec339935f0ba64d82923cd6905fe1b2c56e91e58c2238428dbc36905b5378e983813c9aaf04d46a5c5790a8932fe0d280a10da61b24367803f0a8a017c5b9c50b0af12b5636a86d30da2119c0c58ad505fe109256acd6519fe491c63b47038d96321468f8dfb02c611044ca44258d921b2c56e8ad508422b3a0d0c065027a0644057923725d2490498a81a11b5a35246df8dab25420de463e8cbf01ba2dcc3088d5f26ba4b7c695803500321c0c42d8727013a02dc2124b738ce6352405792e91b7e36ac2dc867b0bb61b5436986cb261a2dcc09d8db71396363c0d28cd58252062263ec10f2635))) (q (q (ReplayFast.packedGroup 6 0x109490141a1807e1cb40d08d4d1a5e08e46f841a1a70206743a5861119562d3c06c81a08e9734fc69282391ad91cb6066805f0cd619ec33986d1269a10442ed85ad0c091c9e36a86d305b60b74056827d031e480a376c129019a4abc05692cf084b06ac0c8813902b247a403686d50da61b2436589ff031e056c06b8def034307b403493810eea48c209ed2bf055e005c09c815900da1b5436986c90da21b2c09e92eb04be119c014815b031e4b0409491e70442365209ec2af002e033436a86cf26fa068409e91b6844310842128ae2827b0abc06682db026a04a495f91e903da0d1409e92751a1e4e4c6638de7193a37a406c855326d6044209ec0cd055e4afc09e813902b2184c11082d7019a00fc02f82f7055e04e40ac863f0c7602bc94d92030bba17fc046872708421b2459c8a590dda2cca393ca53162a2c3c376c699059708548a14221819a0abc36a86d1132506860d0801683db014c02a8cb483434abc05792e8827b47a46b18d3f19fe49cc65b8d6500d2015423780bf013a1ca442687410ed6044402a80d70026473411580af2605005e09e8207002e4a240d082b923b2337c15c8cd90c7608f42e18cf28343005c674813d040e4a2431b8ce706f211d415c8ce319ba0a7c91292bf044233b467983e903da068466b41ed80ae065c05f9330802f07b46c7812f002d07b60f68017027a0b2c09787270dda369a393c2b9250e3682381c1f122611bb63768d948597005c09786c903c215146d042218556170c31d41ed827a005c103812f1ab9005e09e82070daa1b440f680171b5a35dc6af82211b7e184416580cf0e06017c0208043007e490c1448c7324fa25b2381cdbf1aee10543cf42cb802e04f40f6870304434d3c2468db6802f1b3c36a81ed06d604f410386cb002e35f46878d63068e0bfc5a98def26a218a46f9401783da04f400b874b019e1f0417f87270e5a04f40f686cf0daa0dac00b874b0f820bfc393822100d60bfc39380cf040e1b5433586c90cf619cc368916300be105420985d10b4e0b2c4768289012612ac2a248ed83e2088a165c6730d9e19ac35f82ff0596383498b8611068e348a110c6d5040e1b4414682ff019e19ac33d867322c6017c20a85d10b4e088492486d50da20a343658d891a4631cc4fe422183e208823e0c0cf0d9e1b541b5820725fe356c6b78cff068e1f0420091fd19fe318436a86d30d921b2c0c588ed18ed1f061038d5b19fe0d1c6b480bd08ee066c91286c91ac2015c04e872510b21d7c4cf85448eeb11bc23b8e008e9704f40f686cf0daa0dac1038017266a0bfc393874b0eea1b243cec0a1014a153a3bac2070d9e1b541b5874b0da61b2402f8d4b0d92142c2a2474b9ad20bfc6c18d1f068e0b2a00bc13d05724a2c00b47278da61b2436886cb008200fc921804524fa11a44cb89990842265200bc13d0c6e0ae40f686cf0daa0dac0cd820725fe48949a780a5091a33946b4879d1b0600fc63687270e52216c426874b0eea1f0400b863b0c6e1e742d885c312020f7c02f490193460f2c6ea864b1bc107b650081ed027a280c06682ab040e1b5436882d7256e24041474b4fa3e6348a501c0cd05561b5436986c90d9e0b6c6ab8368940307b409e82ab250d27fe4ff8d15017631ba4ffc0bf016e320a4d1c47508de3752127c3e9247507b66db8def027a07b406693670556081c91286d50da24adc127890113270a3c16b4901819a0aac33d8673007e017c20a84010ba208ca127cdfb1a3e02fc23792f90d9634e47088d6905fe18440f4890124ce093a0f6c13d040e4afc4ff89a30c6e1e744c981ec93ff0a7c6b449a3855649da4c9cdfb017e347a3cec0571bb918de24592fa83db4d9c1039225013a1c9c42d8775019a0aac103922505ae098496681e525b635a20d0c12f19c104f60d08cdb027a337c3ce81ed0c6e33d49138cde914301bc8a4479d834233ba31bc0cf046e08ec66c921119e506860d08bf7034204f46d680651a0a064c31b92951142363c6bb8d05017a352402a8297013a1c9c42d87751b7e1c0c06784151326017c6af801b0f39264e14b86d50da607ac308824b04c2099463d8cd5249522866df8d770f3f191c6de479d819e1b5436886cb082a484402f801f007e0a4412e47039b7e35dc3248dae8c6f07b46db4515856a190a20ec04300bd07b62469305246906860d0813d0d9207b428a91610c6e1c0c20e91ee8e0704bc6ba442586521092376c6cb05fe493231bc12f1b4d14563ce81ec883b04bc0f6c1a1027a1b54367836b03da35f46f98d0f068e1c0a0f6c1ed015a029c36786d5027a0dac0d086cb083a06bc31b825b049209dc28a8cfb19f2340228ac515068e1bb4381c629253d1bb64508d588a2b318c6c485150c524a7228ad1e70a2a1b2c376929e8c6f1b3c36a836b268a1b2c31b870319fe353c6914703a3ce14540cd80650d960d1c05e929f08464e04029809d0e5620dc3cf87030c22183c6308c5d15961a8498e470383364c246b746378d964c5c97092f2883b04f43818d8285971b2c8f28b5283db1b3c36a813d06d606849a2819b0d9207b46a68d7d1be6343c02a8347059637bc4ff8d7d1a1e02f403286d50da61b2463f818b0492058c05889a30a9618dc2a892c6859735f468783471be61b3c36a836b0d96358c17f862916a507b609e81a103da) (ReplayFast.packedGroup 6 0x1bc8d146c78d261b1a3a0c69322f91cf6349917e8e5f033c8ac472d81a645ca219c071086502560358094812701ac04945a98d2a16a221ac071086910e6038843884bf01bc12f425780de095a12cc06f04b1096e037825a8e5701bc8a3425d80de0972189c6cb06251afe34986be8a5b1b24296452f8d9214ba298c6c90a6114ae364852a812301ac048408f80d6023a2d3c6950b4d16be34a85ae8b571a542d545ad8d2a16b2360c6930d811b1634986c48d871a4c36143198d960c6218ac6cb06290c46365831082af01b40ab415580da05520adc06d02b514ce36485328e4f0e148c34725808645b2380c0cf242119ae03280db02c204fa31bc6fd0dd518d63c5818790821e020c2c1870dd20612211c62105110ee637d832122790db63bb884d0e8208821b2c62108c108860cd805525b907b60d2854c8343202c3d0415d86da1b741b2415982b21b2499b862d188d04f63d187d2813b21643a440178772365400b83b91b1d005e00b83b90c6a067c09c8159013a081c36486cb00da0574014822d0572068204ec017027247a41dc81590d9e04f436a836723ce108c31a86c90d9601b40cf815d01ae486403486d30da207b49a2822108ce45849bb8cbd02221d0c41b872b013a360c05c8c788c6b005c09e83b90272056436786d506ce18d41108d8e8c6b005c31a83b923d21b4c368866b0142017c380928d0c6e04da380c6d30da2119c8b184688cd7005c31a83b923d201b436a86d30d921b44365920302ba03940c781370186017c31bc413081e11821dcc12f002e19ac1dc8129026a36cc393801702724a9c682813d1aee02f46d680690c6a0654029820725fe01b436a86d32406057c0c78701018636bc02f916308020f7c3928da91b5602741ba84df26e61cba1dcc017077204a409a8637035637ba31bc6350daa1b4c901818f0186017c6598dee877304f4335820725fe005c0948135077218dc05681ab25fa347c0ce8d83017a0d1c029806900da1b24365872902b6057c9034729805208b231bc0170daa18d403686d32406063c061805f0e4a18dc6598d1e8e4b11b405982b90eea10049204637802e480c0af813d040e4bfc1dc819d00a601a431b80bd068e481a31bc0170c6a1b543699203031e030c02f813d1966360a1dcc069027a081c97f86cf0daa0dac00b91e9195e32e41a38725077211d4992863719891c961038057122a331431b93808cd704f400b91e9027219ac9538dad1aee18d409481350e4a480c393c1ab1b6d1c963698db31a0a32646a48297032a07b436a867b0ce6057c0c780c300be1c046d79163082a10046d48dbd1b56175c26985b709be3022380c0bd00d232fc2a987010e4919ae00b91e903da1b3c36a813d06d619ac6be92751a1e331c31a8129017a0d1c64e8227026a1cf46f4885915ca1d7c26981c51b86154c8b18de68cd7005c8f486cf0daa04f41b591e7268a04e40ac81ed00d2108c1dc819d0cd6028405a872d013919ae00b813d0ce61b3c36a836b23ce04e40ac8423025204d431a866b00be1c9c20a86bf05f11c9e8f481ed268a01a41dc819d0e521cb40d5872701b23292396d1e903da01b436486cb02ba035c393472980d22b5404e8d7f017a3452393c19d24550ee68f48caf1972065c05e8347013a1c9442c875f037a057c66881ab240504f609e801700da1b2436583b9033e4dea376c28f084b031c16d43b9827a0aac00b867b0ce64b34119801f005200b48e680a100be0ee48ad92bf082a17421dcc017027a4b3401491cd035604e40ac80a1032202bc365806d0d92056c6f7815f0556081c8f48c5f26424e0402982db068a10943ba80690772481a212ccff0c22348a1dccb4f017e4e121c7c02b077104f600b806d0d921b2c09e819f02ba00a41c786cb25750e3e00b813d26fa2fdc36486cb00da067c0ae80d7003a00a490180d1243204e40ac91e90da619ac33d86730da2017c0ea838f084a45848b184150802169c23485d31ad2088c11092bd1a5e37cc63f8dcf04ce27da212c1ed0da61b4423382211ac637cc6638de718fe019c0ce811108e602ec919438f80da04e40ac86d30da20abc95f80b308ce12341108dee827b005c09e8dad00da1b5436986c90d960e3c97582a904be00a40ad818f0252363a1c7c0691a0a04e4953819523d207b40ac937d1abe18446df92bf1b5e4da4237809d0e5221343a08d8f032a04a464c822781b204420d0cd5d0c22369a09ec017019a01b436a86d30d921b2c09e92eb0552097c014815b031e4b0416d413d802e47a433f80cd0c6a017c09e93150272056403686d50cf61b3c33e822706d2109410181a122c610042098137071e03940174425819a109231ac0410c69068606691e90daa1b4416e828f251a00fc09b805f0a1e0682212c06d0d921b2c16d8727015a4a42113c0cd0cd619cc3678129026a109431a805f082a1afc113463580da1b5436986c90d963462113c425044e04e40ac86350c52356469e82391c2918d620a872d23ae1832113c129019a19ac33d86d1008648448b185a700da1b5436986c90d96088c113802904fa3422212c135025203348f481ed02720564369866b0ce61b3c36886ed084a00fc02f874b05f21afc20882db08c202b41108d4d1a1e358c9c98635198d088611091e68e9704a48f482f70341109636a86d3031e)) (q (ReplayFast.packedGroup 6 0x484e0f4826725a9484605280a30c7d02562d6861d0c3e0252906c29503d2098c125520988f216cc1e55207816202941179203803e017a8fec1a701d6046a8fac1952466045a8f9c1a9061a363a8f7c61723d30c9c1228310a3cf1ff443a88050ff618a430a91e58cb61bba8f1c28105bb031c04942d585ba028c16a47a9a3561ea28ebc53f011a063a8dbc5f70be22b128c1d18306dd469e31685eb0c9d468e21f8554a33712848d051878a1a1b1a6a6c3271a99460e6418578a2ff15f42cb517d898213b426b51798f8220628b0c4c122c145de2be91f4a2e74a648b5c55722c7201c43a516189da4a6426b87ed10e14566286853d0ae5452637c86eaa28f18a4378495d85660d0249dc06900ce25746e187fb127644f6347876a9d47032425c4e9b85ee1b0a70ac75d02d50eee348876a87670ecc01083ba9c231dac38a86529c1b20d43c191289c0b03240494e018096115c6fdc37f076937ce35f86750b5137c63f887809bdf1fac40d85950cc213526f4c4c10fd613526f3c3290609378603180671aed37760a7818c9bab21743e986189b5f36bc6e14dcf8fda13526e5c76b0ff6186a1c0c6810b52169c02883810769370e31486189b7b07741b44db7864e0c4a6d9c5391b5536be3e987d49b5b203c2aa4dab829e14b26d4c589005d369e32286ee9b431fb426b4d958d321aba6c7c2b3067d36262c48587005d360e27d84d709aa03dc1c8818f08d606d4248855a9aff19d42d64d7d863a1baa6bdc1db039a02ca6bbc2c904d935d607e816a9adf13c46ab4d6d8ff61daa6b3c85d05c21e441834d65a5961aaa6b0c2e1060d357e0f982589abb01a40318d549ab701a40338d489ab3123431e4d57a5961aba6aac49d0891353e0328063037605a26a5cd4b100535360da83689a97214c3574d498afe186a6a0c4c30a3934fe159830d250534f63ed87589a7301a423b87ca9a6701ac06280b29a5f007410e4d2b8a7e469c19180b300d6062a692c5370a61348e1be83f907a931b60de8c6d00f5347e02580909a331c6c3df4d15834a034c92b4d0fa32a044a684c03300a602dc68082271a0b488c38c4d0182ce01ea67fc6950445093605c8443006e093267dc53d031d33e629a853b02ae00740484cf3807e0242677c2af19db120431e4ce5834e03ac0aa4ce38c4211a22bbc50b0ae315dc36d857099c301ec63681be99bf1cf436381e299b3033466bc04522d533560ce811099a302ec01b844500fd331e021841700bd331605082d6997f144c2a34cbd88fe15322e6c02b01ce03a41ee85cb8b9617343434cb987120e1c3434cb780ce0a7c9064cb587060ed2659c47d07ad32be23f841309750a2e140828a9957035416d4867835a02ca40fc04d10ce207a652c35d0dd53276911920885a70abc1694c99882e04da1abc357055a3232644c2ad05b5321619b80b299070ab40d892e498fb06c46314c7b8aa6128a63cc373079131d6071811a98e700ac1ea4c6f837e01f4636c71b0ec1265e246899698cf12241ee4c638576460a630c48907b5317e39b871c98bb1cd40814bf786fa2dae24483d496c70b841804b59888a01f25a9c0a301420ce25a8c0cf22f12d3e74d85b71d452b560168222940711f41ea4a018aa606fa4ffc1130e13464c3844283850a0a0c37549fd8b8219024d1c79110b9267e3cf843d074126663e59208932f0aec320499589a6040a4c9d19d043925b60d88546922b16c41ee490186e60f2a145c45f01250a1e14586e7050d21b63ef84a290d3462c2cc486780520432432c0dd03261c6438f809d0eca04fc0de82fb068a0ce2431c0c908ba024a430c37d076d217e36687af06950e0e1c183810d0d216e15d834090b31c5c37748558f02213640385549097101c20e48478fba1e02420c4c3072e1352126c063049920de05b924e9063019c96d482b85463172414c05724d52096365919a844f0654113481f809a087240ec69322ed16663468598827f019409f407f80c601fa125c067049505060328140828b01940a243cd80ae0f321e5c057079501ee031807a885301a421443c980ae0f221e8c05707a10f3e02b83ce828701940a1422b80aa08aa089c053022504560298114822f014c08b411180a60442213c069084d01f6031807c902b127422342f38d220bca178c69105e10bd634882f489b71a3c26d44d98d1e136226bc68f09ad0bbe34882ee885701a421546ad8d161ab2358c68b0d61135634784d48b371a342cd45958d1a16522cbc68d0b2d038642a80e09027215441447f590aa1fd2405c85510391dd643087748faf21843eb477f90c21dfa3aac8610ea91c1e42687068e6f213439b47cb90b24c6237fc8590dfd1ec642c87ca8f5f1ec43d7479b8f621e6a3c7c7b10f1d1e0e3d887828ebb1ec43ae4807902a204a3fec815100d1fde40a87f68fe320543f847dd902a1f723adc8150eb51fee42088308fb721043ed47e79082207a387c86d0e1d1f4e436882a8f8321b441247a38f461ff23ddc7a30fcd1ed63d187ba8f4320dc3fd4765906e1d923cfc85b0f691b3643486cc8f03219c366477590be1b323b5c8650d991cc643186cc8ccf212c333470f908e199a070c73101c1006638780188e131c2400c47078e0e006237fc6ff00310cce17f819b053e0cca3a5c0dd00a6486a335c1930cd51d2634892968e87) (q (ReplayFast.packedGroup 6 0x7c4118534586e60f3228ac4870a2925b6246896ca51b07ac9a24f63809a0432726ce4d251a3d8a9edc5ef0bd217d462b53d98c5a18a45ea4bd78bee17ac5eb53d7819a0b6a9ead19904e620929e9c5f90bee2f4a9e8c5df0bde17b45eb4bd197a6179c5e84c638186318a9e7c03f082a4d0a679c0c319e54f362c6802ea7970dd421f8426a7930d0c1a0831b23314d7e2e0935e8e8707e43a153c7807a0fbc2c983a08a971214293854a92d74f1c4b2821512d54f1e107821112ed18ee0d683408c7318e4058863aa78b14fc0c753af82ce4eba9e1c17101214f0626184d498df00cc63753bf887a0ed2915d22b0ab54ef62b18cbea777149c0ab53b9832a02f408c53b7843a16b29dac6930a2149e696a877924f131b60b380b718d939360b381611c994ece1a7855b100e1eb29d8c44f07694ebe134807a82ff05fc37553ad82ce02dc03e4c6f82ce31ba9d5c44300f9317e01980b718bd4ea6134807e994b16142d3436186c232929d3c62d0b754e9618f8156a7471e3c17a53a18d3a1aba1aec35d19554e7e0ca81c4a73b1f0c91c9193247e00340894f5f8b0a16a241bc065106d17663c382f48bab176433a85d498bf059c62f4e5ba73a3d7c0b28e5aa73b059c0b08e46a7371a6437751f5854647d29ccc621011a11aa19fc31f067d4e5e1bc8426a72b1e1c1775393842e166a62fc07d18be040a8e1c4c123854e3e68c807ca71b187c375538989821352892c2cd069d442697a82eea20f21344215025845647e4089501ba20e409480d85b3204d441e89291070b6a4422892c5b70b7244929c2d0a10b7242fa9c0c63f0bb14dfe9bd86f2a6fb18b4377537b909a21d29bbc34926e71ebc43b51d7864a475a9b8c5390dd54dbe30f85aea6db16142eb52c78dc64b1a9b4c31d06254d9e1b983e307914d86237843f084e0e7c3db87cea6bf122c1eb535d88ae4d6e1bf843283f707ec1165355811e024c8a9c31f22a51c2e14a870aa69f066406e8112a6970e343435349813e0dfc027802ea68b0a7411540ef81de046a9a1c0c300bd4d066bd878a9d9f1dac3fd86149d971fec4024ea99d963b3c26f8ea8a67f1b2c18d86eaa32f1bec8cb533d8cc60bca8e2c39b10af15fc2ca478b8a7a15d2356c5ed0f161f9c2cb865b0cc61ab48e282f28f171e2c42b82f30cbe1ab299dc1a3244d4ce699786610cba4cde30a9335a3e21bba998d1e1057618ea997d1e70a2d4ca610a82f30f161e343f387f10b2e198426b45998cc213442cc53259076194a990c6e70dca062c0c480470125230e2c288c2a63b16a42d380511bf5211e3b587db089920564238814a637189c2c08614a6330c94310808d05194c5e1d383af005d0e3e00e838ea62b0d9c15f864e9d7b1a4475e53099fee400c308900ca603189c806483d901620f24b0c5eb12c14bfe34892dca5fb1a94818c6f90d81231e8188e8b04ca4152355c6ab118d230e2ff85a69133230c07e88989cdb09a473652c186f2482a6e7c3911b9d3d9e012822c91bb127442a48d58156029c038806d0cee153429946aba5fa1aac46e88d311aa1a3c3c087f100d601b427684c111b206d426b80f7030a21fc0b092c091b348ac2ab46ab8d5623ac97e88d925d221fc09d8f67113d236637c92fd00e201b446c85350a6219dc470c50d0d851aae038806d0d164c04984887f11ba234c98a88d90a6a14c446a84bf0cee1a0434e84f125fe21743ba87f7226a214427286ef0d560ef42d986250bba1744470531591a61a2c09d931389864c4642e87ff0a313d9e037806d1ece091c473530f83c204da986c4ab0af14c2697488dc8ccf199c982c7f109a94c0e29f8466a603234c27d868b1b2b1dd44288d94a5ff1a2c3c04eb39d7e3acc0b18e24a5fb0bdc47592fb8d324bba97cc06b00de0a34143861f1eb94bd63f3878aa5d30c8c035806d25d14bce07b818c9c2b38543664ebda3121d22758c57f0b2d39560378eb11caa058c0b28ebc9cab3ac4035806f1c42058472a52ef8d164b2c975c5f70d594ba629e81dd03154b962f88596a5c3130c26b52df8036009410e52dda3120bba96dc76b0e2a1932963ccff051d20fe41f876a9eb31dac3f385949d6301ac037806d1c823d640b38eb0a5231fec30b4f5d803600941114ec19ada185a75ac76b0e2a194272cceb525223b040b28e589d6b3ad47ae52c180d601b47ad8e4302ce3aca95fc72506dd4af625d8466a5770b848da52af83aa0da2953c06b00da14f4950c1d703154a7e0b381611c954a76054809f05ad4a6e38a876a9b43368439852979be2135294ac6e906dd3ad675a81671c894a460b081631c4d4a360b28e5ea5130aac93b52838096024a8e7c633239d49f6123885d0f220c020ffc1ff04021a1a93cc067052a4aa293bc1f1045d49d67028325012149ce2a6926b814212e2933d365085543c62dc83ce9f7343c42a98fb8a4cb031c13a8092a4c31a7c3785257834602ca928c1a50165493e24583daa49b0aa416b524b9d1600cc777524989861462923c57f0b31491691380b300da4662920c441087e38a291ec2c922ad48de9568518a46b034c0628e2e8e17099403d870b25a948ce3088428a45b1d3c38f807c827f066406e813ea457201c3c0499580762652913c06f056602ca912c0d901ba386290ec0f12395486e0cc813f25ea044a90cc051005d) (ReplayFast.packedGroup 6 0x1a3c8a68beea98f1a3c8a68c42a98b1a3c6a59446a9870e7494b54c189f20e6c26a51538d96454aa5ac7ff0fa652d2a5fc6330d3e1bbaa5ec4c3252d52ee8d5865f05dd52e609c8314a96f19a433685d0a96b4c6ca168ab2a96709146a454b1846e387a6b6c731235635b2a57c01f259936a62d785a9076236a2a56d463182d4bd697a82f4a9571a646ab542b900e1fdc3f886a1098250aaa54c31f0a6e10b40a793f10a5a1a043428825062616b422b818b29424ceaa53c683104952963d792c4a94713c427e8bc2a52f1a3c94b54958d960c7c0a79494a943020c0e9818aa93f1a3c62987310fda52768be8c3e957718cc55d549b8d321a443ba88511aae4ac427585dd08314fc629c831f27e14d2e1c5934aa7474e8c366549986364522a4bc4f109f630ba6b6c21705e909766b6807104ba0c7c0a7818b016202bc8d681d506815256296866f0dd5524e03c87810fba112aa48c04901212f6e27a8bdaa91f13c4554548d89da2faaa45c0fd29131e048c482f10fe2199426c458f871a163aa43c20505dd355e3488d56a90b37c426d5461a8c23132a41c385090610d2a40c57f28ff462c2cb4ecf8afe3b3a6bec6cb1af951f623d84baa8f7029421d54798d42496aa3bc43b08f611aaa3ac0af068151ce32e86f2a8e300ac21d546f86424522a36c2a904bd51ae014802b04be02c421d5453815a02bca294dad900236b2a34c0cf00bd358609c8d60a8cf12842fc864c895b12b405954658d261bdc375546389ea301aa30c4ed1871517e33282eea8bb0724059545b9a82516607b81390319515e0a3818a9b07130c29f942d100620043f6880f1b054aee34892baa8ab1fc441053f5a7ea195c32c861b1d9614729fac85d1b961ffc9fa4201840207cc2d4545384be00b421d545195364cb45514d4b8d3213ec6a5942ca82350444384bcd89f613f45e6544f8756230aa26c1a701d6055aa25c66509ad512606984baa88f453462454458bfa1614a1e4ca58bfa32928a6d14d2859510e41d864ca8831284326537d8d3e4df2a1fc57f25c916f6673864f046e16f2a1ec6a50ba150ee3168ba8a87318b46105437a3560bd20e7c1cf05ee0da2a1ac50f083150ce8958c0aa863128488d542f89ea13fc5db542d8986145aa15c4d509ca0f842aa51b1a7ee13bc55445f3898635048d884d4859717cc16554298042088aa13c6690dd51ab610a86aca84b0b4414851498d2645220fecd6103fa1d22a11c3c50b7545ce2768329037645caa10c5db0ba618041ea541f895614242b7541d8c02174aa0dc05108d5506627c84ed1789505e1d6846aa82b1fec43986f0a8270ec410d85aca823214c958540f81fa13044df540d8d161a3c552540b8c5a4982a04c19f0165501e1d8846aa80b17b4a01c77510a24ac2a00c4ed187d498e1949262a7ff13e427d8bd8a7fb0b3470853fb85520b6a9fcc68d21d94fde27c84ed14f54fce0fc82b104bd4f861ff85db0c094f2e072810ca75f13e427d84ed178d4eb60f98222a6ab380c2a98d1ca5970c9c1b550ed8afe372a70ac68f01fa38527dcd2cb0d613b2627590ed0aa63ee42698ec8a1db4d5487653a989f613b455653a789f213ec543535589a63c2a670c6cb26a932de05b8ce08337066c65b539980764f829b0c0bd275d31be05b8c6ea58f1b7c963534d8d3e4e9a9a1c37526c11c2e05c870aa4e711fc93945cd89161732631c06b18c54ce601a93a8a65b18a499c515983ae4562878c47921e12d6605d8b58a437037490d4cf98a7a33e2680c0331a01147e262851e90630a7c4184829854220a293ac53927e5480623793ca8a9706ac2a5517f83564eea67ac033275933a629f939899cf177c8bf4cdd8362216a66dc0c924e90a2e064828a844f014c1134951819a4d3240ec6f71039081e03286c900d233a45ff8ce700ce33741038cdb265a33d433d867312a1056e36486cb02b600ac90080af087606a400b4dab807e4d0a395c2b10e5535b66b693f70125097621b8435005a0e2c6d5825ca7ef007c0108259016210d29fac6610a394fce0a7852ea7e3053c296868523314fbe03280671ac135b605180a504b200b421a4957891a0ad405949518b72176c49d48a78912348a3ecc77d27de1f62417c16b01fa24f23eccd6d00ca01a4453882f0d221b9436c80631aba11244a984910fb215e40da81dd112a1b343ae8168914f35b4417869100d2018c45389570ed61f6c225839d1279229e4a88d6d0d22229c6f0d13f1bc125466b68916928b01a44a2912b12a14fbe3ed83ba9243085c13747d99ada20bc49e87d90a1624823ecc06900c6126c1cb84490fb21fb48cf894492af187c4ab4d6d80d2019c6e186911ad94fb63b587db089120be348806900ce20bc30e892d27d735b46e153e9a27e09b2417c82f0d22255c9f3cd6d1ab701a40338dc2905f4f9c6ad8621105e24b29f3c06700c6085c137878327cb1a443664d5b914e20be6ad857f105e202c972c21525c922fe32981b5057e0dba3bec77d117e22d431093e6917f22fc9f488bd00d2018c22487d50fa64f9245fd3e9117a1df4324868d00d2019c6ea88bea7d31df430f93e7858e226a9f2cd5b117d1df645f862927ca226c034806300ce09b43be87d31b854f9630f88bd117e356c2f8882d1076193a9f1c2ab04654f862698106a7bf00a400e8222a7bb))))) (q (q (q (ReplayFast.packedGroup 6 0xbac10e85a88b3b14fc18f950a86c7080486b4083863e14fca5c95070a8a4edc1d883ab07522fbc2ce85a32a1e0d8c1aa8189031e54340a380831c021174a1886790d4e16fc2e2848f29fe435aa87d3b7063e14fca83950b87561444a855431a1ae00a42679430aa1b1d0ca84d4c5062153fe10182550165528ea8494a329fd542e0ea818923fa04daa84cc05183613dc5dd55078dfa2fbaa82c06d004a5362a80c53f0c3a0c7c412817723a2119aa7fcbcf09de30d29dbd4ff0c3a4edc5f986a70a7e1874a3b950100d60224a1890d6aa0730342798bc0aa030c7c3408685099e16b40a58824a9ff1874a7f93b7805a00842c393b6a9ff187429f8dab28ed53f624e84a114ed53ee2798aaca93b298452c949d14ad53e62c086270c2d53d64ec8ab514da29f455982c90942189c83b54ed890a153251dc421147553ae18f94d90312063400f81d9012553760d18188a9b70c4c18a806f2989531e036806f0629435e18f94c5005e052ca6c4fafa1ae154c7d754c585d60bb401754b980da01ac0c654a78d3a2b9a8dac69123692dfe42e87ff25b214745bf84211739527e1648a4aa93b10846d65477a8ee11a2a4dc2a904b1524e08191f7037d522e5988b0d28b721743ff9138a89f0dfc21a543388422f52a18c6950d960bac2c48686a83310849964dad9b5a44aa90fc053243d503e35086290ddd49862c0863323de49829ffc65d064e185c28c824529714fc62fe86c4a7db04e4189532fa6ee1bc24c7c629084245144c78615048a0c9c3308315027244e2979c5a7294e16ba8dec20f05dd3ee689a94be9b6f175c2e98d6d89160f52625c0ad036246b220fd4e5083e0c7c348841b17aa2c625f9c61d289d2fbe34a861d22a52f5642e87ff0ed61fec28d85170272198432e861b24b62e4612294d49477131499749c583ee08724c7c6290c2a196c378441f883e26bc59089c50d221cc43f6898f01fa45f459649c58d22290c4e28c4b01fa35b2179c6910e621dac8d5818705e628ec13747ab830e1eac1a44a3b80e64bca516c0f7036a06224d7c41f135e28ec5ea838b1b66107c20d8a2d298e0e745f74a3b8a7e2cfc20f89af063e28ec0a793f1085a14b43428313064e528499d818901ee45845964a3b8836107c4d7869110ba1ffca168b36946b143c3a04a2d883e106c51d841b298e085c4dfc5f1231926d63428db7253126be3488a2d183a085c4da853927e226bc12e49b5883650cc60949af8a7e28b418f814f27e210b42968c0b048a1a1418983272532528443792270efe0cdc8948b90883f107c4df83910d22106c4da89af14862714a498bf2936b107c4df83910c3a11541d58a35136a506434887310fda0e4494b940f09b526d634886cb136a2efc2508781100e360c61294db037615626c1c4ff0bea3ee251ac6911832522c4e2441f937e0dfc5ea861d295228d41bf843b090e2ffc34a861d22a6115c1d5831f0d22106c20f91bd0df24ffca238d831f7217d45e551bd86fe10ec2438bff0d2a18748a9844f0756106c37e944527da46f451d53ed96f650eca1851bd88ae0e44348841b059246f407b873110ba1fb43ff84db285a13e45e551bd863e4f140da869117c71dd43d3834e883f2efc20f94ec946b26fc1bf8bd50d2228d25eac4390a7209749f84a3598320c7c1c8841b0c3a115422b94a91882130c398885d0fda1ffca2d84d882db06eca6e816c937f5314348841b167e2f544d7cbe30d22106c39887810fda1f744d780fd22fa2c4c8de8a34935f1e0440389af093a26fc2768554a37b127403c844897c728b45f189b5093a01e49f64c3b89da46f25ead4c529362cfc29b861d17aa53ac34886cb0e621fb461d831b2292273407e949c98772cfca62949b0a6e2f54a7586910eea20ec3c0875b10ba44d439887ed0c3a527c65294f522fa26fc5ce81bb02da01cc2358c3b146a124431694f785921942a7ac0fd26fa272aa4fc9cd01fa527aa75c61d0d223094652885d184253a689a937ca9b752645c8549ba98a536c21b8439014a121c0158021011e0434a75949b29d153ae60c8a43138a2fcc07e80791c65536e30e94db08362f5434894f529d6511aa7ad4eb184953ce1939156a86721743ff9432a9e308142c294ef8bba16aaa62d4c529cb14e49f8825d0c3a52a2a62d4e5298a10dc24394e8a9db1a4438b94eca9d32ffc20d869110ba44d4a769447288a53a2a76cc25288a539aa62d4db063e1a54365861d0a7e1bac20d94ed0df23094a628c48a9db106c37e94eb994a53a6348885d226a1ffca73942d26fa311aa73d37d18415396a6d8bd529372ffc348949b086d2f56348861d280636542f38bd509f6513c610549b88f6526c6ca54db8d22106ca6d8c40a9c709a417a54e18bda450e34c914297ab17742fa85e70b4e16145ea54db986613148a7549ba936536a958c69d1aad450e958914310a2198c9ca54df808e023aa6ec6910eba1b32a6dc4f509fe2f1299ed1ab267953668cc8313056609626b2c68b1ac9535e09c94d5864e0c52a69c3f307e20fac87151f18c664c6c8f89260a9a31a443ba54cfa2563032a66c4c51819532e8958a98a7ab4c6c8f894bea60b1a6c34e8c3a90af4f542d648219042215a8e2c39b238a20869828820a993130461651c98a7e47228c5c17b051d45368c5885694771a3c8a68a3a97df) (ReplayFast.packedGroup 6 0xec409c806d181e34ac1d494c50d2221743e9831f177e2cd2695c6910eea1e0443787fd249252fc58f4c0fa8f618746074c418d221e043fe877510de2e9ca5f8b34974f2f549248421160d281e1b1838101062e9c34887810ffa1a942c28b21140e04e459b8a2d8d221cc43f686cd0f1e0c7c2618c410db21b9435f84eb09ae28b446c4c41a95216a416f948690b7020c3528585063e187429f947b17e60ec42d485a706c2051c1d490d7285e07c442d85d2981f528c2d34a079642492459b495d8fb61a14a76853086c7020c1b18c0f0bfa180c2ee83810d221dd441d86290c9a12742508b77171a285a1b1c0830c060c7c30e853f06c20d8c0a78d2b276e408c4ae89930b5a0ea4a6287da92bb14fc04494070e5a062a3edd19912ba0c4a1b1c7db28f6020c301853f063e0d8a3edc38128f6020c29f86030c3a0d8460785fd0bba0c7c09c87db0d060bac10e85ad075253123edc691140e1dd43c0883b0ffa1f6c924943114391f6e34887da971f189ca334b8d859244b432784a127b11f6e42e87d30f021ff43ba883b24921f6c3148b8c940f1a443ba883b171e281c31482cd0c9d2e3e42e87d30eea20ec5df8629171a2e3a4f5c5fd13d5303e04185fd174f1a444f5c77510de4df45a447c18c5a519a20fc7c110710e0620f8691063e2cfc3ba885d10de1f4c31486ef0dea196c19389ea84174edc10583809483020c2ee85fd0c521dd441d886f297e2e9c5208b8d858a193a1d8c53f0c3a0c7c97983ab07620d84a504a2b858e28361668a0c883f020c09c814f083e1be45f78a2b171a04e46074b8d8d221e043fe8b8c883f053c09c8691083e1e043fe8a2b181e2e3260cc1f10bad303e59886910986522a5c6cc0f17ba44e42628c0494571a443c087fd18324924620441f829e107c5c68b310c521a440a787810ffa1b343c18775107651ec09c806d1a82106c575853f145627ca8d1c6290a7e28ae16494a314552e866d58466971b053c09c869126263102515c61d0ca2193c24885dd08ce16a4039820504e1107e3488a2b18322e3420f82c90c524a6c29f861d17412eee41d8839105a44d437786f50cb647ba5d0c6510c9e124423083ab0bf22eea041c083184e50345d08a97154a2afc24e93a910a944be18f90232642360e052854c9adf18a442c4c2781062e84613869116462c5424e885509da2cba6abc3412359314e43786f4984f2e845a04be7890a10d25dcc397233d2e8607d8ac917422ebe19391c697430c7c0a79023062a01bc8e091ac9593053c29c94e50a5d0e0698e83810a6127ae18a82450c2d03ee07d940d13d62adc54d8be7154d27ae07d89eb154a020c54b940d0986454456449eb810603eca0689eb14c22e8452984fb093a52725d0ca8908421e043fe94ca93d72a745f38aa8841752a497982eb05da4c5a07dc08301f62ce4348820b098627ac5d0915116292e86a008c5293d7082c34887810ffa27aca168b1493d752f43c0880718a630048d1944684171a443c087fd184a2f9421094ce81f703ec1058b1909f6355c34e8b248fe31b642d747db977e2e82358c1f32935082e607869117ce309a07dc0830fb603ec5dc40ff8dfe1ecc1d040fb9ade13ec261869107be0c7c3c08731297a1fc43fe91ab10a60e4426b80f701f603fc10589eb02724edc6c182df0d622ebc17749eb89f6130c89c86af0d6244bca789304919f16142d5420b872213ec18f859113d6082c09c93b7225e2ebc358420b919e234427d8d4106ea0e843d986ff041644ba6c1c31f2a0d35be3488b2717cf1a746b74bd9888219425e6c4f117cd2efe8e786330b0247ba5dccb0716421084348831f17a9210696c8c0a8fb721040418a5b257a2ee452c8a5314a2130c3ed842114c12ee652a8841810621023edc3970932135422387db0fdd2ebe10294ee90830c7c5dc8841175e2ce434887810ffa2c545df8bc989f2540a5dfd42d17b12ebe27d94aa90830c7c5dc8b410d2221743e991350f021ff442084fd179a2ebc4c78bc890831a443c087f1161a2bf44208b3097731a4458d8bbf1772360c60a4bbf8d222efc612943317c92efe3488bbea85b1084a165507a76e2094a6c85ad003e1b94a7f5503872e52f2a80ca8915365146551842128a153fe0c4818d018a024aa7dc01f005a0ed2a54d3b7104a16a25dfcd9509fe2eb45dc9433177d528e2c4858721ad528618f93b70c3a169c2d483a9233a435aa20ca9d288229e2a03c53f0c3a0224a03547b8a7e18740108089076251daa18c62928cd50be973821d05d60c4220fc54b083d4ede341858929b14e9e1628348a57b4af454394fb157d4af695e93a709fe29e295eca7f09fa2a72041c31f0106053c69590230a7e18742a680ab085a12242468ff31a4a0ea41d583b10cee1a0434284cd005e46643a182010bb6182a811c0a718953fce23f842d08c134ae30e94a924e90d860358071013e02ac95e435589824a5a041d3b706aa541c04181d506c201b405380a9015634aa1b0c3b107560ea430e94c521ae00a46d4950128f610721aac545276e0eac2df851107620ea45f7853f0c3a0c7c34a86cb0b461bf47f990b706aa0d849d7950d20f208dc81153af80da536a2dfd4a3275e50bca81459d8c5219321b1d4a100bd020e30e93b707520ec418f853f2972020c1b1950717de16741aa83110d06)) (q (ReplayFast.packedGroup 6 0x1a844f7422595760c7c29f868d151e085c55182eb044a3fb41848fd3158e2f543ba861118a52b1e346947916492a8e10b831f0a7e1f6c0e4818901ee2a8a55dc31f15760c9c189831505d6096415482b5149e298454a89ce95772ad4346925a956b1a8452b42f3842e0bca557c68d0ee92a8e34693a2952b18a4164907e950b18a4a0a8a338afe185a4dac57f104718a430b425d9046053c18f89af0d0a466412e90230fb5097629c814f04ba14ba4d7c539029e0c7c6d98531204653b2411c823063e053c542868506260c9c4da8691010626bca3c8a32935f26d4542831f029e1a143ed814f063e2a143429199048a54143488539189614bc20d89af1b96198c10782f2951b1a1453f4823863e053c5428685151a1f6a137c217272609bc3c18822951b053c18f8a850d0a46641229505136a1a4429c8c4b0a5e106c87689ae936b020c5468a9f0d1e1dd44378083029e0c7c55589b515092a3e085808903192a3618f85390d1a053c54286770d021a14265950523320c4c3ed82450e860acc19380af0392312c31f8189031614bca1080f700e6106c5468a4f151e45844eb4a8f85924fa2546caa323e22a8253fc539029e0c7ca8287db0392312c53f4a85829e0c7c6928db3085a408c2a64a7f8a5e29ce22d818a94df1a3c54f4845908a194a536c83d0ca529ae248846294d31dac2bf92908a8f12142a344ad894a12b2520cd411d961852516c21725b9111e210844693d70e6ca5e49d5873629da3f7c421073a4f042f987ef02721feca59919886ab0e741aa47e98d9653648cc80290fd1257665c83dc8fd300b426781fe87631a34a4041fba8aa166a099c2b903f503ee2d380510439020e3f480fb029e04cc0418aa312ba0ec431485dd0bfa180ca208aa11f7220e23f4c13314b61a3c07d814f0fd2020c4ea89eb0761276624e8b888fd303ec0a78133010627545f786f90762177435d85fd0d72180c31c87e909f218a485d49d581f6257618f814f0a722b24811895d1592020c29c86cb063e45240a790230a9a02940ea9320841744dc35740fb81f604cc53040fb82662754557820b145a275407d820b0266180c54d8a8d0d1e18a424e8a0b13b222fc53649d584162754516c3ab28f6187407d831f0c064bcc2d3806d29452786a5286cc93ab04cca80868f09864544529498f890a10da105c20b01f52106163864e870311ec21b420b82660e042ee85fd04161be45f7950110822a3c55e8aaf14fe108455d849b296a20e4326484190822a545428bc91569210652c862910822f24549869f23352106a0c8a7684170e042fe85dd0266082c5f786b910822af45378a9d13b62aec347885b859220fa420c2d50c72210453589d5154629e431484a10592361c708484185aa18e442089e1150a29cc56384f9059218b483e48418c7218a43f484f92242459425091168fd31a3c4e98a6725362e32105c3810bfa1774099831f04162af454e868f1481082e25982d50c7253d442d8a6915122a54347820a870304cc3f483810a7e51ec30e836110822af45378a9d13b62abc34783b110ba1dd436681390ffe20ec3c18d410836468a420c7e9070251ec30e853f063e0d8460783a9026621044ea8aa314f229ac2508629059253145dd865090831fa41c081330d1e210455a89d914fa29b42508629117f0b2475a48418d1e0ec409c931287030e040998a52870304cc18f83808f8313e43e0438190822af454e8381155d2106420885ba8a22f241c08a8490832a6c53e868f09f21e04a158aa68fd304cc18f86f917de210453f8a8f153a2abc1cb91b1157a4f043f787e90ff644d43ff898e9083294c420885b1792514242dd4191509210654d8a7d072e126427c8aa70f8346e48cf438188421a3c5ea4133863e309c09987c10df22fbc1c0814f1082282c8e348418cf2281a1c0cc2702661f041c088bf14161be45f788410272216a420c691145a304c42e87ff108128b634893130d222f2c27c8781285630aa45fc8bf0d220c7c42e91350ffe1f4c516898f163128b6a168a23a81e2c9250bc1d5026d22fe61381330f820e0437c8bef117e2c4a505c50f05ee1cf245fc6f917de0c7c50588bf02722c1c348885d226a18a450b937d17d9285e18f93b70d22217489a8a2d0d2e1bba505c6a5140f0bdc81848bf96161a443c087fd0eea21bc69547c1810604cc1c086f917de180c2fe85dd063e1a443ba883b0f8222fc2cec49d0b3922fe348877510de20ec37c94e7093a19349ec84f905ee22fa3e0c7c115ea12842ce48bf8eea20ec45f922a8f832ecc3e08bfc90b71a44366878f063e4edc8e382df236a0bbc07b82050b5216ac37294ff06c7012c0c6420b8eea20ec1058363142e2e3c5114363859244b432784a10c4e2ec2105c49d27f904ce041831f06c6216c29c814f1592408c1d887db0d0a19e4298807104161b6489786c102661afa42dc3630702020c5038bbf0b0a1a9442d86910eea20ec5d386291882282c5c0849d058e1942620c9f121ae2c2a5d3c6910f021ff418f8ba717aa04e42108a2d160d2efe5038bbf1881471e9db94d9104a007c01683b50b553106348885d0fa61dd4437831f238e2cd434f86330b021bc430b8327048a0c5409c8c40a39f4c5c2d351c797aa1084a5f8b10a1af1274a7b4d2b97aa492421094bf17c12efe503836328f6) (q (ReplayFast.packedGroup 6 0xf7c21e855105b2443c88b910501820de425184270f9a1f8216cc6f70a7a1424a0f8ba3034a076c2a780b1091a0b6483e47e98d4a28e212ec083143a144c12e81dd0fd2051c50dc6f70a7a4564286854f094e15e23f4c08303ba1bdc18f853d0d9651940c5845f0a1a15e212eca1d04ba0c7c346808314361fa434689eb17662f1250dcbb31815097612e8a1c8fd3130c28986f70a7a0c7c255941f174606943ed854f027205c4242851908c6373c401425d863e1fa434b86a50c5228c44f7825d165520860eb8ba28fd3289c2618b7b0afe144c34980830a7a0c7c3f48139028e20843148a4114522de450d8a6b171a164ca5e48218dee14f428484ab283e2e8c35f854f02e217742428b9d10412dee1cd85ef104128e637b8509145b180435f4a27863e28b434b86a50c5228c4513825d181128c651486ef027221bc5f69198945b144c04186f70d260c7c3f481390c5228a45138b8d0bba17bc35f8509176d28a635084c5246e1bba50ec0830a7a28b40ee833716f61a5c3528ba3143a2f2c6158c13188e0e6c2f783c50afa18b46f788270b7528765148ba7146228e450e84c10bbe47125d1c6f70a124c32514cba714512dee0418abd8dee143474d4337863e053c1898335066e26ba521c717281528b6041831f0a7a1b2ca328a7f166e020c365831f0a7a519453f8ba713e126be18f95050106053c8d480b3085a150493a485187362ed2427c1d70af1212609685788d5f3094a618c0086ab30b41aa8bf08c270c7c041853d0d96188ca32460f89562dca179c4c3299909762ef86271719089625784a70165020e1798a2d010609741128c4d292e305a179ca2d010609741128c4d15724ac4617425d810628b45a28a2d01062af434289af05e6290c59982df163a2ca426086990d161abc6a58851109e20b442491350c26183c12e4abd945a020c5d782f30d160c7c5998bb31651290ea4b9462945b28b45bd8a4315792dee5df8a5b145b2eec1798ba305be28b45bd8bfc945b1a34516458b8b164f32613c62905921dfc3774bb3898a1e04a3c87fd064e4fb428c4ba397462ecc6138a439486085ca7082f2984f2e8c5dfcbbf05e52e8e5d98abd1766276c5d18bb3044a2afa5ead2a509cd2ece1798bd517762ecc18f8b7b0d321a3410b925b0e621e0419391ab0ffa0c4c1778139181f199428c4bfda56227ba5d1c62917452fb6122882d14652eee1798bd5044a2eea5eacbc905e52ece1798baf17662f263468d94975f0bcc18f814f175e0c4a5dfc6990afe0b2a5ddc4f527522a625d9c4f509f6300a5bdc4f509f6289a4dad109248d0bce1128083168e0bcc11289fa85e70bcc16f868d145a2eca179c22505e62d34112868d063e21743ff89b5048a2dec59c49b58d1a21743e989b49767089453142f3863e053c8cc824506260c9c29c868d14c61dd4179886f0cbe1bca5d3c6290be22e325d1c5ed17192e761c88462972b1ec438c4b8d8d1a1dd442e948110761f4c327826314652c2e14a927893e752ec398422593e608940418b3a93e708944f98b3e95931a3496e4abb864e2a3a4fcc68d14d63b3a4f9c22513e6089459386a11576085c4fc4abb84222ad44fc4a8f8d42131491b86f28eff15fc437887310361dfc4168715248e09c430a8ac90ca1288e04493c493b301c4059480b8a72053c18f842f151e531226bc80b19cd08961128083063e276426b8a230d222aec6218b0b186d2aee18f8083044a276455d8a2395461be417b81d506d22a7c193868f24b5135e26b89d9844a2e54511868d0df20c7c3ba886f13b24aca585c77510de4acc193885d0ffe1be496c8b0b027201bc8d682a905ee0d9a511c68d0eea21bc18f8b8d14452e560a7831f135e1a1418983270d1a1dd44379299165a2e3e18f814f0d1a21743e99199048a26d24ecc32713b12dfe09c8188958717c499444d78106089455186f9063e053c29c89af097e19dc3428313064e0bdc0ea86c3031213ac28780f70de621bc43a87eb100e135c2aa84a1177929be8b586f293f318a42f886ef24b23ac24ecc2f7255d09768f28616844b0974041822513b22ccc58789f90d22506456149f9863e50cc5a249d9844a09744ec89f914dd2dee1889199064e04e492d865d0a3127e618f8b7b171a27e25bdc68d063e0b245c6877510ba21bc3ff8a61042e45041228b2d16174b64a6b929894df097458549d9863e1a34537868d171a2e744ec86a1098a1dd45bf925b101e21bc09c83270aaa4df43778313062a13cc5d486250cf21a0c3a1941d16f52e36346877510ba21bc3ff87d30afe18a437a93ff0ddd2e0616685f10c9d29ae20d82c90d1a1b343c1827100e644a43b587e7248e18441c88a6b117d08965c0825d044a04e45c68083171e30dc55d8aaa971f1a8496c87fd10ea1e0437786910c522b0a5c6c083188630a455886290d421a4442c4b81844a04e412e868d16161dd442e886f0ffe4b6492485190cba1bbc3148c0a96171a343ba886f164a1a843778629166d2b260398391083629aa537c71714dd2b1e3148b2c94df2e54a078ba2844b020c1128a6f168a2aee3488d6f15471a845944a6f95562b0c35086290dde21bc5378774844b09742a28abb0d1a0c7c29f8225064e0c4c18a82df048a1dac3fd82f3136a27e2112c25d0a8a1a340418aa3044a51e45964aa3a4b6) (ReplayFast.packedGroup 6 0x44261bf8be6a1db0ae411950d78db23292758c48508651fbe31487ef1d6141fe193883b262920f6326883d0b2940c621f864ca04701445d24ea388a63a8a6d3c80f10de369c2aa4fed8dee142435f4a698d1a29a27e9d4db01d600ba7e8c5b90b6a428a0cfc251010506060cf815482ff06040bf47d18ef21f4200cc7c700313ee636384ba9d9f10fc9e34ecb87ba00b41184e9b88e2137c9b34e6d8e7e1cd40834e0d88ea0de41e44def87ee2fda6e7c0db032605026e5c0eb22fd36ce1b983e309a60e7a6caccf51a0a089a34cc413019e158c34c4d0f88f20f3c06c819d1a1d361e9b98adc9adf423c2dc90849acf0c7c1894d5782764b62439c2e10605204e26084e48b7b15f4437887110e6206c40987150b79073e37c81ce9a9714eca0f4d4980664d82427c08d109d2e8e29d8ba29a5f1884a094c638362318a695c0b92671349637b91589a0302dc680477f8a721dfa5fec61f17f92dee3658b7a99c701548fa4ce180a648c2232c0532739118e23286e508c532160ca8b9c98a7010c8df4c4b8eea1cc43d391ab29c60d3a624c68f290931066d58286987f03f49514c2d8376155a615c0812849309e035807108d1305633b867901e9304e18f80a701520d049d740938186024a532c32914c9302e19181dd19f5068e6c781a30352062a604c439002d2ff62c482190b512fc6100825e97db068c0c24bd5805e052ca6d4bcb83461f6a135c24704d52d8e1228b62979301b40379198978f1b740c74bc5a05239b47e84ba580e22e925dfc1b10625279619489e48eff05343bf4bbb8dd64b440c54bb78a9a14ba5d9c0510b4d2d6601b8b5881f71a0c0fa80fa975f06a48e54bab805234ba5d2c37f005d2e7606c8112971f0acc12f4b8d8c22092a5bdc02d00521b248e591fb015e2de69ab80168e271c4c1774b378d22503257dc48907ad2b76194834a903314e4266814d10322f9c29848198a7220642968435029a463a564c2f3299230524f8c9f115e52af61948acc951b0ca456e41fd841e07f2542c20f0e9129fe5c9832916c9218e02588628c87028c05286428d3311fc25a420b8d32082a539c3290de64ae41824a6b95e218cc5774a4b829207240c44a41a7ee2a642798a78947b063c0c681c9239528e60958184946302349814a278d22359a50ec32915a5286e0eb857093f3422482883471f450c06194830093e30ca456f49eb8a7a51924ecc0e701d21a1a4d7c50f0d7d214634c8a3883a7074ca2e484f8a7e338a40cc5390a55202e040818a8eff133429645d98bb220ea309c1b10681129e166883e88a350449cd4337866a321212ac25509d61144041853d0df607742b9877f0af2129c257831f0a9e053c19b818b0ce2022422f8ce088a311442b5c68d2809114612a881909d6020c18f86cb1016114436c86d70c2615942b589af0d0a36ca228c80b010614f418f86cb109e2764342867110a2114437549d9810629fc50e480b969a15fc346831f1672202c16f8bb3165d184e041853d063e053c4ec87db0d0a184a4ecc083063e408c0e68570909f13ac42780829033020c37b831f0a7a1b2ca32915903ae1dfc50d8a8d1031213e29e884e935f020c29e831f0d96053c53f818b0aca114c93a4851829e14c2424d051215e192485d4821814602841a046af890e276219bc14f066e1aba3d5c2ad068109565e4825485b30e74428425584aa0b6433880830a7a0c7c36587ab0c461bac4108b23167252f41ce8b149043020c37d86850a7a0c7c0a78db30a62150c2a0856900e210d40c58d570042028c0494819863e053c53985308f570b7c3d5880b0afe2d32405c68d16720bcc51c914a8f571a14041853d0c27053c298807110150b6630982d901060d5459089af166e130c3d542d9810619e455e808305be206442482d906aa27ac4fc821705be2b221aac53d10410b6652c82d913e2085c1aa8afa93f352f41cd89e893d727ac5284819810619e416f89af13da2c6452a86f71032177435f85090bde2bda40cc2170afe1a347588b1710321a84262870e936b189ca1149af8106212618f853d0d965194342814f0a62116c95047ef9036510a3d5d29707362c0a1aac39b1369095612a861306a91abe04186fb03ba14f418f94d9233253ac0c5801f24ca3814424836e86ab0c7c3d589af06aa0bcc34689f90fde1aba4fccbb317d526be3d58b8f187e130435747ab8d1a0c7c60687ab176630523d5cc25181a1a8418f814f062646641938245150909763c7945e84ab097412a477f863e051c811425584aa0cdc346831f0efe30fc5d98c488eff095404186fb03ba14f43bf82f30f5630345bd860f178d1eae346831f17651dfe19b8ba7147909b63508bd50ddd0956346831f0efe30fc5d58bb31892527c52580830a7a0c7c0a7831329b246641938255048a26bc0e6818b00e61eac136477f810614f418f8a2714821dfc179862913f21a8451849f9946e27e45cf477f810614f418f8ba5147a30b416486a10c522adc10b877f0de20c9c18882451c1a28ca4fcc9f9252e164c5c64a4181060c7c0a7831323320c9c12282b3135e150c93a841b1a921fec439914714731a845974a27810614f46068a2f17261a841088c26943b14f418f814f292a0c4c8cc91a90a82150c91342d98c521bdc29e941f174606942a78489091a121423684ab0a12)))) (q (q (ReplayFast.packedGroup 6 0x6c02f82db0bba282c4b046ab8bba1c4c355487f9cb6395a389c0a9014e027c00d805f0682282c47546ab912223ac35588a306521c4c037889311cd1c4e35588a3065201ac037889f0c3e0a1c14688ad040a0c9417092630e2621fc0b18aa91cee191c74948938592224a451c6ab0bba235405580a9014e01ac037890511fa1b6436e86f7051a153431f8a95114523f62ee88d5013e006c02f850f0bd61afc35288fe91ab01bc0368315195a1b9c36e88d48d571aac46548d5813e006c012805f0a1e08746f946ab80d601bc47e86ab0c3e0c8414648a5813e029c05580a91ece18fc2ea4893848e40aa448c95b015602a4053809f00d6006c037802500da177402f8f670a1e282c1a082db11aa321c49486790d4a24ac18c812f0252061411188a51caa224c2f288909253177404f801b00be143c038806b1fda344c49486be91ab02ac053807100da23547f686bf0db62eda46ac07100da19dc46a85350a6124ae038867700da14cc352806b0bba1b1c8ba892992521b6436d8467184e102c1b04929925625342ef8928929b177c4ac9419129924ae4af894f283224aa689c0ab01524e02685c163037d093e02b80bb049d341e91c83ca99fb1f1c91b4ccb8156029c2a648fd80de01b447e4cad80de01b418e831491fb0c6c18a48a580d601bc14385f112b2229412388fc92b717c44ad4c878156029c2a74c0585b60a1a554c0ab015218fa53dc61d1b510b9630e85a681f30b9407c82f08bcf1a2c2f3883e85970b2c55249d58ce21b8c36f806f00d62f2414686aa8bdb275454842cb873a2a5a00cc0190d260b2c5548a9885974b6416584d30d2a1a4c2f68c39042a1a54349918d187117b600c84fb0bd90b2e34a869305963032499d3530ba5045606c81148033006453d81d725b22c5c269893325b92b1610a8c1e8597301c165914294f700640f092d90d260be454c8aad09a613f453d8d910822368a554d3a915512ae6562821113c5276e55c821113b5166e166859a95ab014456a83b6947f08541078a3e926708548c645bf8cc60bba00cd2d909d61b8436b801909a616fc4998da31b9a04848e88cd30af237f464281950aa648bc3b192d1140124ce96c801909a616fc27586e10dae1c2420884151b2237142bc81210aa63304642819515521cd691780fd0ec62802384c6950d2618322dfc4eb0dc21b5c3498d211a0e10448e885790b7d006600c82cb8d2a301c10a8a988033321c96c8019059634ec694812119620364642873f0e8e1cd43d187091b5631c4019816702051c261ef84150a02154c69842cba5b21fe41ef87091b46048466980d9190a1cfc3a3879f0e6a1f1c3d185010aa637f48e884011b9a377c1b982cb07991c263fc86950086088c0f981e5043e1c0499487088ff31a54021822303e6087c37186df1b561c94146470987be104438481211b2236646c9855308e214049b387bd0ff11c264998935180a154c6e28dd3199600ec1b980d90e12491a00cc6950d26340c6908cf70242087c3808043195a344c111805301b207940f98cfd00ce4ca468585bf0822341c01d8e9b06e60062994c6e30dbe101c4a88dab0519321e96c84eb0dc21b5c2a88579190e4ca4690870119ed4ca60679339083a36ac02f8d2918e200c409080b702ce49fc6584c8789d61b8436b85790aa24b6434a869300724ca499c8dab0c1a368c6438121016e059c93f8cd2a6734b641ef84150a02368c3fc81212446321466953298d2a1a4c69084150c19305e34a8c17042a2a7298ec1dd0ae54c5638d8cf4a60b13ac9aa93051a254c363de87b2a60b154c6fc52f388ba347a619c0bb1c1a11049c74c2f833a2e722f6c6950d261a246028c35185e134c2f68c32a5bb1a5496e8aaa983706c42b949c7938e03f460d4861808a218244cc0f70dc21b8c34994b9113224fa96ec0fd13754b6634a86930bee17c461c42cb8d26134c01d837307464e64606857d0d360b2a6d9c03b1b654b4655480fd18094af626f8ddaa063189c818931aa57303948bf52b3884210e487452b184a60c5a536c61f0b51166e536859a977f06ac5df49b58bd226d2952c2e305e14a8637286e703154a460168025003e0c7ca84527f81b20654a4952798a6a14f40ab52758dca1ba41464093807e024a924c0491c092de65bc837f002d47d6246927e9c8749248fa8e42a4b318742d751a18c5a1a7c8d0524982ce390a923c4df190948de0cb80bf264d48c623e83da9d8f3b1c7f39055046e402a763cec7047a08e47fc4ec79fae08ec7e745ed8bda453272bce571c553b0e010805e9d7738c475d81631d8d395e76181631d6d390e72b81611c8548ae015811aa3f70f8c26989a8a3eb05947ad4c578bee315a8f8c20f04222b128f7d1ef14ba083c4fa51ef842a08444e749c58086271262bc5f10bd6315a7b3cf670165479606e8140a38f0c8c0c551c583fe095a8dfc48526b507e60fc85c3045d46c628981568edb0a643b651ad85461f2a8d4c37908ea0f2a8d1c0a1015e12da077c1af01dd467e0ca936b0221466e8e88578a2d71ed439151678086088c10e91618c3e169a8acc0cf082a12ec6d584b308f611a28a4c6f70af1280605f8a00a26f3ebc86d512f8b0a17f42d4512d83f20ac411644bd819a12f2241c483070a0f72894d40b059a4dda890c2af2666459a63dc3e718f5) (ReplayFast.packedGroup 6 0x137c08b4e57a3a21c04067847f1a5a38ac0e78e2906e60f8c72b8e2d00e202cc71281f91caa386c05e8e1d0242385c0ca84df08ca11e471b82b92961119623283c89caf34b47158e2907c607e472a8e1b017a01a423a8e250242385c0ca84df125534b65b580211cae38d45a889198042254471181f91caa386c05e83851c5a01a41be8e290056073c7178463155211bc6968e310aa60fb425189190fbe40ac3e54e5796d60e14716837d1c520dc47618e2f155211bc6968e2f07de257c72a8e1b1c62154c25187e30f6e4f1c70e87251cad3b0e5b580cf1d85173e0e7829305364b04711435d847208ec70e87251c45079e386928c839f079c1ef81cf1c5e028471281351c6223541f68e2883cf073c71781e708de38b41ae8e2b0b9e38c4305c4050e4d173e0e78e2f1c6606c471381af1c2e069470d81ab244a257c2a98ecf233d079e0f38e27036238ca0f3c1cf1c5e257c30585cf03cd3b3e05080ad068a0d1c16d8e228b9f173c70f8055039e38bc4af8ecf03220a8c91f92690456004c6704ecf80ca4dac70c495f817e4822305c5b106ba38ac0e78e2f1caa386c4af840707fa101471a8e291c62154c305835d1c56120c0e78e2f0b9e387c02a8191015a38b4554837509461f8c3ef87b70f963b3c14e82971c3a388471181f304e609624afc35d1c5602bc1ed460b80d24dda2f3c3e118f10d760f38da92412137c0e78e2f07ce11c42e78e1f00aa064405f855312be1d1c91787c70f460f241e790f10a0a004491f82970bcd073e2e78e1f0142395470d81cf1c6a08e47128e1d026a10740908e3108020d7470b8e2b07731f0c8c9895e86bb073c71a85cf1c3e0f7c2098401081638c47158e290b6e4d1426f81e783ce38ca110c23b1c3d073e2e78e1f18d631a41108e23052e073a110c415015e028405682d7195612ec1dc91a2839f38cc0e781e7835e385a0e7c1ab1c3206c471385cf1c3e08848fc85cf1c3e1c0470e81e7082a02b411582370b623894711835d1956073c305538183fe097a9bbc4831c594dce05e92099caa386a2e7c5cf24114b663a387c7079d173e056822d005a007c11980a100be4dcc96c85cf080238d497b8e36a6e74c1c71580ad045a007c050805f07be08cc2d881911c6e11e471281351c62137c1e787c32326044c912936b835638ca9b0c27305ad4b7605380b3055a4b729adc1ad02354d560ce9218a67311bc1ba8428a6530de41e5515f88023b0c8af52f78c8a38ba96ec6471c4540961ba8ece8563409471782b11c42019c1558e2300a60a4c3e5875f016202b4719854d0aa2159c70d8347038940961558e2305723a4a007c19d00a6003c91f811924d2004c115400f801a003c812524185260aac70f81eb045647e49a751699cae38ba689c6451c69321e0678e2e822f474471480cf00be344c7158c870f86464c08b4d138086387411b8e231c4a03340978e1b047238d40108d1322b638ba689cd1308de01a405f840719ae017c714924100424d7c71b92d91c3e01541528e25026a04847188e170aa60fb40ca9168a5b3101c2e4920707ad4b4600d8071013e029c7168e3500be105471784070fca38aa960c0cd01654af60cb82990f954866033829f247d46f61c2915a87070e0c90c51438c9638d23f2d143017e015c23780690fca388c0fc91bd247e065c0c98e271c66386403686491c6e484463e4cad863e33ea3f2ccad19b249040668da9017e015c23780690aa631ec3ef87e50f961d9414992f7038946f665691bca413326c70b51bd83f2015c034846f017e1f2c3ef837924720f2c2d88d2d017e11bc7188c7b2482192420888d50c8638da8aaccbf240107e61498295052e0a6c7108e1f03f238da8a1c3e71b5140ae0ca811b1c2d3fb62398e369ecf387411e8e229d7700b41ea4eb387aa029402f4e938c9238da73bc6491c5d395e3258e229cab04bc7124e4da95e017a721c3fd11a932b60ca8193195a385a6e9c23b046e38d470e86490e0238ba6d4ce311a5b04d47124d218a4e2ffa689c7271c59330e29184ce99630c7c9e24cada3fa386264dc1211c49321e2dc837308f20f42626d3a70f5246f260bce431d652b66576832915b12b6e577832915b527964f289e6977b2e4c4d280fd14e92ede9208efc95532aa478384431c5d2aa6222843f1c592a5669a8cb11a5a2564647496186e64822476c69511d9257e0ca84df022d256e06c8ce092b3137c00c4955808e04324a7c04f0219253600c89318d26253449884ed09ea2a92498c94d0d2624c460b494d8d2a1a4c4a68c1709e20854626494d8d2a1a4c27684f51589251e26f8cce927f330c6eb8c9b257a0062498c4f1157d24ae08c8465002a0f22494c50d0d7d03ee07d821e920b0ca456b48ff81e2055247ec593177923ae38e88e7a45e1d2a46fc0cd11ab011402f452187de43ea22ac4550a4246fa456c01f005a0eda452c32922ad228e07e91b4913f393475d40a78bee029a355c4ed10a9029e35580ab004e0f74053893f113e1aac45289550d1e228c5f98947126213b446e48a592b6029e35580ab004e029c1ee48a38156009c1ea40a78d4a02ac05480a7013e17745548f670ba616142f888de913f1aac055802711d60f543f483dc912718848aa48918cf21a0c2e8471388ea4b021b0c61d06c20eac61346ab8bba229435580a9013e)) (q (ReplayFast.packedGroup 6 0x2fb2232c37524650e269e88bd0818f003c063827524990e0e051822c845707c41c1422187be1c9a0fcc56322e1073e3109196822f44b495b828e801f0884007822b1c45003e110800f1c6e045c71a80a7039e0e24717848103f10e2608b91428457003c71b81171c6a029c0e782af233e02ca110c1171c6a0334067916883f302cc15c8220801f045c71a800f0b6216cc71592f703cf033c8af400f83f238bc0f38e2b08f2045c71a91d11c520f941b983cb0f8a1c340078e1f019e045c71a928d047608e47108e231c3a0aa49b0400f801e045c71a93e327ba3d9a007c1e71c5611e408b8e3503f238bc8e88e2907ca0dcc1e5923900ae189472a8e1b001e073c2ea822b0236385c95b912d23b606547118e211c4e4dcc90c422b8c4a045c0f385d5225a08aa1aec29b247d08ae08b8e3503f238bc8e88e1d03ce38ac23c8e2907ca0dcc1e587bf24a6033c05381cf1c423d9c0f49353055611ec71682d704c22e320f3c1e708fa38bc0fcc1171a25079e08b8e35014e003c0f38e23047608f470f8e1d008607c4017837d0712459a0f3c1171c6a029c2e78e551c36073c066936325824d4c71082ad1c3e019c0f58e2700aa0d740cb84011c5e08ac4af926921e1045e08b84651c6e079c715840712324d7a0f3c1e71c4607e464d8e17022e38bc72a8e1b12be36a40d0c471032a0f9c26f81a1002224aa232c1e71c46045c73b41a187ce0682158c4070b920a9690383da83cf395470d92d103ce38dc1528e2483cf045c7178e551c36073c76781e71c561f9471642a59caa386c96882a519b2045c7178e551c36101c71587e51c66341c71642a599b238a464d8e17026a38c415284df1c5634b471942a5822e38bc71883ed1caa386c2a9847312be326c70b8195178615c46968e2b0fca0dcc2328e2d090a173a0f3c487132d06860ca84df08c9051623883e11201044623c83e306e6119207ac4b70a7612ea079c0d51d85003e01580f31c5603d470c800f08da11d42e58e32801f482400781451c6e044471981a10e52326c70b82a501ae065408c41459c66003c0d087291936385c15280d70046073c0f38e23028a386c0ca92c1090a38b40348118828b003c71981e71c461ca464d8e170562387c0d082a501e638ac2dc814483cf0ac46e98e1e801f1ca41588e1f01e638ac64d8e17054a079c3a88e370b72003c71382ad1cad079e39482b11c3e03cc7158c9b1c2e035c04b93731c460abc15481131c6e38843a285b903cd1d463948c9b1c2e0a9406b82bb056a389c710819d27051ca664d8e171c4a03cc71584df026a38c2199c4850665172e71683338a4e10ea158cc9b1c2e1ca41558e2326e60adc713819d0561068601181cf016a257c059847f1c5d05160078e271c4a0d44646411181ea3864015802900ce01a47108e2d090e097c0a9843a81eb044407a8e228223044471b8c9b1c2e066403280f31c560a9406b8023039e0abc942814501660354717847119c1051608891f881eb03d49b9833301e638ac01181cf08da11c464340f5a6e6044471b80f51c3e326c70b819901e638ac06b802b01620aec15a8e271c420bfc0d08333028a11d49bb411181ea387c72b8111016203cc71580f51c3e16e464d8e170332035c0e782a9055a3884713924105fe137c41485cb1c6638c43b4895f242a38bc9de8144822304442e5c0f31c5611e419941118046073c05a895f016638bc23f8e3281eb03d4014823081eb00a49108e2701ea38d42e181108667326c70b80650332035c1528ce0822303cc7158e3708f2326c70b819900ca014c15280d70052073c9bc8e2326e608b489692e30162388490a82ff028a144c2a78e3281eb326c07981390bba03d415c872881eb305444885d10d0203d2079c0f3091238ca079c02b07aa03cc3a387bb07be395420083fd080a386c7178e291c62154c815876d1c460ccc7678fec81e7326c70b802b039e31ac63487511c4e044404d81950332386c70c80f101e60f7448a85cb1c5e48d471b83ff25ba38d248ac3331c4600ac6358c6907ba172c74941119936385c06b81108ea3326c70b80d719a90cce64d8e1700a60a9406b802b0ea20abc15582ad055238dc70f8e271c4206740338333247e257c71783d507fe38d42da928d0e1a1d1466a47518046073c9604333a4d2245494641a18ea206843bc81eb10620b1419953778a2610ec716536b8a2610ea643cc8701654a1601181cf016a257c05984811c5d489612f936904b10a961498029045a0a4c01181cf1c3e0a5c71192c11c3e0a948fcce37233f123471950f188e60a9c91f4d079c5238ac1b9847100ae01c41ef895f039e12148788e371caa386c06692c126a64d8c1568e1f1c42389c2dc81971a0e4862878c1cf090a265e15792c08edb1f1c71483df0aa6257c8788e2b00ae11c41b98649079638dc2d88e330a2a265c7108e2700ce065c1a3876ca1e3192c3248e351c6e1704241502b92be12447168aa908de128a767c48b039e0abc960801b014e254471a4117882a045c7194ec3855e4a1272bcdd31c452e361508b8c822f36a4067847f039e045c71a80a701663b0c76782b91cad3b3e7118e350c8e38da761c47f019e073c71a80a726a6395e1ae8e1e822f033c23f8d2d1c56395470d81cf1cae388c96880b326a6320c1578e1f1c4e38dc0cb8c9b1c2e) (q (ReplayFast.packedGroup 6 0x7c489692b7045a476c76d8ee305260ae477980671e1e067423c892b017a3b140978eea8667046419991d10e0604bc3e3c1f10232474495b822d057242d4323904e8e0707c495b822d05723e5a199c23f0232103c1fe91d107be07c489692b7045a4f7414982b90b621c0c3238f53207e445c87f80d900ce137c9dc8475223644341bf83328e073c84839906920ee491c26f8f56847f046405381f100861f1a08cd1d1023208fc3818f508f8f03ac98e4703a3a20484859423f8e064adc3e383df07fa046411f8b9f20aa19248604b9fa7ba16c40f8822d0526476c2388057025e048478c8f4b1e7201a467e93288f8f07c4021822d0162088c21ac37f075610d211fcf470242428a08cc23f081e0ff48e883df03e2046489692b7045a476c9ee82b90f8e3f0409790a28f8f16c40298d0f08e21f1c79284df079e48e47e48edf1dce2e7c77b4fc9985e3ec67d8812f21193c967e4812f21711f1e2388747245e1f1c79284df079d343e786911521b2447426f8d0e9eaf11e496c4f2580a641ec82090dd173f03049aa4119881e0ff48e8811903e244b495b822d23b60a4c15c8b9f1e4a19248914f25817e06540298553034240dc867910b00ce0d1c2399205273d04660ca823f081e0ff48e881f11e1a445487e80d909be44b495b822d207a41d414982b900ce02f408c847922392e7e99c906c847f4cd4092840f07fa47440f8820504524adc11691db27ba047414982b90252057451a823f1eae3d443248f24847f428c5cf9339047e137c85c5339a0ea068483d4b9fa1b2068486e423f868e2e7ca53823ea66b04940948fa6a63b4c5c11153138086088a97bccab01620352979c0e91ec54bae2bc81a50add253e7b1894f0b594b760248222a5a30f1443f52c983d60a7412552a98d2203f49d14997932e0c6268cc487086933462f38d1919a1255e0378956861706a418588fea51b2bf459e83c5164d4a1605080af097549c621f8614a4d70c6c18843838706017a934c1090309498e8608fd12015497e88b864720e5495e19d9086a4a306140c78539175d46568ca934e81ab035425d524da2864d947065241a592090a91ac1ab090a47340159356a46732e42ed4e1b8be2386a8a6c68d229948b602f80cd019e41ca90cc49d0ca545668e89158a413032c20e52078bfe3d7a8fccfe320a208dc80351f78b0a1db28f6c2f9026d0cf637486dd08fa0cf26c7c31d06424b5c6c751e7a2522a828e7c62925b546be5fe91ce949b46bc3b1497b949a25ec07e8ad0a33f467c4bd51afa45e4d3a8cfc32912f9460e1948a4c9b1f363c1434f2b816e01fa78dcf311e36164c7954fc783762b727cbcf971f22191c7e34f978c9619147cb5171a10e411c324908e853f0a8c14f8ff6a2d70814931516981da4d6a685c1931a15457e277942a834302fc0d051578d421bba40cc029103130ae1918c2a84ab164412a514388ea4e5a89fc43f267143c606a8e269c5f1bec71741cf8a76073a2f3c4710bcd39360668e4c85a70354169502d80d64d62751c47b1d45373e243932a982705846e74027804e304a6a5c6f71a95069e0d391ec81930324979502ba7c21832333c68f0ccd2f5618f8bd49033007440c4c138036304a307c53b0c1d292e29c8a4a9fe714dc7f948e38e4e238c2334ab78d161a4455b40c5818a4f0a685c0b71a153fb629d85790db211827eac053033a4aa24b0c3e512c13ea620a841119d13d9e15b82329c4338841834ecf83764eca761c0831d2718848a94be3859a2f8a73fc62d25b539de352944526da1c0c7af4e738c923ea21a7c649069d399630092fc9caf45c423f80a10a9939562c2936d26a2174271ac1d70a7a38d271bc62d0b7a4df271ac50d229120f637d853d0646460c41e4e3382764c42718c53d235d2dfe07b8b7e9c5f14f498e4e2d8c4235f2715c695271928d63008a3498b718a43168c5a9c5314dc30e842f075211a2713c4810975389603c913f04e1388e31687c49c43019c9384e1fa25a08cc15b831099cf4bd46734e1d9fee0bfc7fe45a18b42181a6d0c68f1b4121160dd88449c37085470b4e19806e0e7c8b5807c9c2f1a443b586cd0fce1e3c2df85969ba713d49d04dbd8c524cd24b6c32925310d0e20783b2867f0aec0d8896d067e06c415d848d0a9e053c1a14da9832a06fa19fc18b238e0cfa4b6c5390a7a25b2607c5c321d91a6e1d592588bc3178434d925e86071e4c4008c0f0605119623b84649a5b01cc1328bc4997332e41ea4d13805200b4a7d8a7b076d2a065408d0794ee0e7453c4cd58df64cfa64dca0123ee2652643c0af24d531ae0c5804703110136026804903191c4e034871286db07ac1b68830848f091ca7c4c698b4e161ca3b4bed81ca055a5e8c0470121287650e8ae687134f6c1c441cf8cd219cc0e74bc7806e02dc0b1922d02811dce3489156847f17dc9758773047d2f0e36d846a94630c940c44997a74a0c424afc47b08a610da48cc071090a49422e5c5cb1cfe39941318e72922b12ac8bd49018dd20da241ec6fb064636f2414c621096d1f9621091e70a351f162ef857d10791db630f85ac8ed30c940a5919904ee06123a8c10923ad1d160d8854c8e531884041470d8d1e4c4a2eac6211461173e15d925686bb02f41ae45cb8b9640b41338fd88b9709a41328fd48b931b6c5e3446d8352) (ReplayFast.packedGroup 6 0x26d64da93269f831be47e052cda59a16d42db90a4a59b40042d9900ca4df00841ec5221a59a48841b551dda4de0f6a65cc46b086d17162e28cb8a24749bc94291dd09751ac613986b0a22b11fc2b94c198d0219dc60c507b9e8e448c83d864922294cd62fe92fc97834c1c5e05107a20e194a069c0d3097130de60e84ed186d4afe09292be8b2b1a3c3b587e7073616543309296998b0dbc1b4938b055a3312994c6c90a7238aa6b2c14d005d1a7634e84f51ac9171e5fe821904a6171c10148478722211a98ecdab05212f76037806b051d2f6e5ed8bdca42336ac66c8290953b484454c84f51539483e29381ab241d28261638a08a61b3f2c0688bd2a5b30a3ca368290a57b33a45d285d4a487085410889d08c9b12843265041a44a0c620a8c0ad2081008e011815083b30c840ec4e378d3e38da689c0251a2531ee05f8c7a94f7469453d4e318df638c26eec5391bb920660158818a34b161c8d24cd180ca334251ed243003a056c36a86d30d961b2401f80411479312e3488c4aa567144c959471380ae1c4a494c6f7125116f62f885bc9cef17f473b4e378be238da634c61d18d11da617687689a5b0afc6964d13803e344a95bc0bd257931ee2388c7a9fa7531c7e9528ba98e54220e3c6a3038d41a633b9068a4ef0084045804f28ed497e6bd8188a4a3120425b4f479e8e497a91dc1dd0a7a302c07291c6a46745bc945521f8db21b7414442dd84fa0b72719c4c51c65485e28582138df6084a307c6fb03c2183a908c4fb291d48268238647211d054618e802b003a5424a6d825102a202ca099c671026544cea4b94ac983330648995119a2320a22902c0b1045904b62c585d2824f049c0968368a38b0c9471551a587520b928cbc58526da0df46db51258e2e455a86dc53d0df6469272ac6d921b515d630f919687ef233c1fb84091ebe1b9436c88cf0af244942ba43f79ebe1b9436c88cf0af215cc1fb8e54a34700b48d151af8c3e46ba8d1c02b0042474c30f8b5ea2df028c05884b8a24b229c72a4e27a422389a5e6c4fb17992d7e05385dd262e36242d34b5d96ba13d45af511b87fa04649b65119a9220a3288bd209026d078e05280af03c5443e07e8da0a21b14d4375510b846a49dc1445105826e0104a344d838142360a881c04b031d37a66f4886ea1f310e41d6808b28ed35b61be8d6ca1ef15340d58530a1c70a2496e828ca1c300740439250a1b71b942bc50d1836202ca849c48d055e02ca2e7c1df0b9d1ea63a487a9258541f61bc86369b4f1a2c3ba8da6a0ef14ec2bc5075864a41c6046853f031520f60ee92e9107a38ba55ecabd15c141be14681f725b93d663468f589d0f028c8b74e85a0de3a1c220843f1d093a1e84984451d0d41be74490a708864252836d1cb238d2f4e1928bd28ddb1bb414450698d021a14919506383525372821c1bb2249410605791a3268140fe310946e97a71884046828e978312342a647c5873a1f1216ccbc105b22f4a6eec31f1bb926d609e842a81a303449fd41c78b0226d20e0c4c11b41025e0e38097038140f606e903c8867144c219503d8a26050280ad0e1202a16dc86850378312336c0c24fe990361e1c2df92e49e6f197c9ca47118e223cda7e5c325011a18841484fc9864a187c4f54f699ed23f7a7e0c6a50d853da62dc8fe88c9b189c326480b8afa177c2ca41d983b2202a1b1c04f06c52246343830f238904ce34186790cfe1a142eb813311212d5e250849d16ad3d5e1d582e48fe3180c3f886031eab1afc33a85aa9ea716240f885a89ea34f1429f86e708d528fe020805e93b728fc4ed4f4b9e9605940b18ec49e97003c0b08e5c9e8f1914325907c9e7333cc940853b06c93c9e036940895032a0454f839715213c9676f8da29e333c6474480c11ce93c6605c80bb209d3bde74581671f4d3ace36b86e306dd39ce759801f1ce53b7e2f893d29d033f2c2a991189ce708b405883d49cc30ff48ea452184c639821f2c3e50a413926879910307c2445208cc1f1008604641c14d0f888a00dc1f08373028a4c341d04cfd9d3a43dc22190e299a3018c0348e489917019490f4997932e472a5cfc06700ca3da250dc31d062124ae39f879f074124562f88bfa80ff11bc22084a3191601fa476c3730c6d1c4686684df21b51c0e62c932d188908fe26f8cd082334f7411f81188c6f015c23c923a847f08fc9ee459f9e5a167c78f45a589a600ec1d1423f808608fa2cfc6491e6510d67398f8c866742ec3249050823304640f8824f8086088c2c29166847f07c490b41758c42245208cd3dd03e24c4c1fe8333081e07c4208822d05720a4c05880ad23b64adc89685b10232029c1ef804311da167c98b84350ba208fc0ba86450f8e437c7aa9043220a443c83e819d00a6019c99480c10e2105d61fe84350f8e10442cf85d1288a0eac2d283a723a22de420785b10e0605d467986450c9641c4831824f1d0105d60848819182a153c50d8f9702e605d40ea8636849f41bc793806906f20674127470387fa1c0a3e3c47108e611bc87c423f8666104411f81290f8d08fe208823f18291c0e32586451e4e068483743338822046420791d103e2047c8ed812106664adc116815d05721c0c7cb9171068e413c32290568e0717dc57943338e824f7211fc3df23a20ccc11f8ead07fa3c0c2078f0909be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35940eb808d0a7e0c94092818d0a7e0d84055808d0c3e4c348ac91d1253e05346344d65a34a0ea42c387010ed92dfe055929f261917569c98e291ac902ae05585d50b461c0467448e38d96514c8e640ab8baa02ac192861f03aa475c83880e511c636242d68751875648422eac751015701c404f80ab25d2175442783ab09751d460ea875090bf1a4442e885f0d9a1e440da8b7e860704ec1814add8652023456e87a70f0e1e4c951945910e52b7656e92c3036a0afc8388fcb027245aa9cbc68f29112dfe3c78b7e895b1884256939725794f3625685d4a78f1a44760866323694f0e17b8a348da31a542d686d10d0d336e66d8990a7832a5c1078a24a77b42cc92590ab00fe3a2a792c60d1e494dee9bd91569d63149c7584b95972a01f2868c47f21a143be34690eea76f318c19f53a38ec2485406e814125df144c2a251f182c63a2a4f1cde913c52ae610f8d3b14932ae48f88a489573085455c49f380421b2c6d5805f014a033c8ef8b788d171a2c4f992eea67306c491348e18dee2382999c6a527e14b96128825328f6089495e4f4b8d4a3d2a6c3c5850bfa1a946db91d901620ae41ea944492db361c4b6426b858e09aa542d23d23d2450231ac66325c909ae107826b0c6a2a12644c8211911283e16682c7141d4c8e0658cd694cb2994533529f843608640174c5198a22f92808c05700d211d491f4feb9fd604648084bc38db22f0a921d24314e2083c5075295851e0a4415493d6a237446c46152498dba1b6416a925526c60a3a89dc5fd14d9096e041825a925701ac03884668f530b343d444e5841e3af21e3c4c10d3e13b48ab864d04da21bc43888750fd61fd4403917d09ca155c01d8227078e24aa87ac23719b2412a7cac6951f29336e07e8b22850b1a449d140498092336c92482850ac94116139821e8b8317049274a09859a2822813c0b126653f3689693e3050d2f2e5e593689f8b007499c4f97855a286a7cac61d22753df636d9294997318e42a28cb89ec34c8c2ed4f4b8bfa1b02788ccab26312fee7cb8fc51f9a19247ca470397f61c0a75cc28f01a20a423a8d1a50ea24eca5cfcf4b1ec23d2c94f8eb88b1353ec2c440ff8a8a18e462d8b9f21ea3c447be9045204e00ec06d805503d603fa9d9cbfd005e086c53d45898c3e162410c85aca75f36ac23152e1a3724b8281fc6c90a6e40fa313c62725b54ea6277910ea71b12ac30e83ab250245ea50bc10f142d071e2f481c6a53717ac3169297a53621028bbc55522c7458c9be4bbb8a7e18745dd50ef8d1e1a4454f5081974a119a7acc63918b642026f4ca2f01fa25ba6a6d2970cc23d62544c6a111b2353492d49df842a277a2ccd0ef096515f6346839b0b3105c60b8828c842f085c2be45e387362a222bec5e30af9238e19181d5271919366f49156838f071c32647c18d4618b442c441f8e4e238c23441c7883e071a24cc4990f812afe55f93a91549240636d890097b71a348bb4bcd979a2f6a736c68d1cd94e963148a60a523094c94843ad8e5e118a0bac08b075a05d29d0d3df1ec50ec61d88a60a73b21bc9be539b8a7a075c5b95399808a0eda044c53f0112506a9cbc53f0112505a9cac14b23314cf6095813123ad39b6398933d1cd94e4ea3891caa3ff47fc1b451c9819e47229c7c673284d4e360858a22a19f00b4a144b7fa5462dfc439415183560542809d0cf0b72404a9c5c68d0e6121b63d8886ca70703f4603526d819e12da1c0c6cf0da61b242a2857909560e0400b84a924d9369e3508da6a4bf14f492f50f9804243e2448d29311214ace21e92b2a237104488d50e1864a4382645c19919154dfe350937e978f064c5e35379987e2f7a9bbcd3f25412efe5df854ca6e718346d153719a9a155a624c32318914ca6192932880ff02ec03f51038216440a88ad1150af148ee2d684110b51253e4ec894ea0db077429e923b20d90fde2ff83f6a6db0ebc1d38bd4a6cb17fc4674abd943a2af41e28adaa6c336ac66c8286a6b31ba41485357835602ca9aacfdb1ffa08dc823535191aa032c09b4efb8df63bea602ccab0a521752054c06f00d6027c0548c0498b304bc8cd4c45859a4d425fdcbfb188a108462c4b6d96da2d942768b6886f70dec31b53538be2307a16ec04905b94d461638a1496e317c45b84845859a2112258c4b10af13146a468bf4987b518460f4c23946e01e45f545958bde165226bc4d70e612d9e00f808e8afb0f142be42d9a1a60b62434c68d10d12d7661e8c2309da314227dcb5d09e213ec5b34905920a2baa6afcd5f26830c441a0933f862206a48cc52d189de26da19ec33d07b52b3e567832915c545e637486e708d611a49429127819e1c12886c1e3289143bea3e84688b77467c55e8a1d25a22b6a2cbc0b128e915f62be85bb22f2165a807c629287139262da85b3201d312636493708b331dac62492970fce16621f2c3e529a6443487783e721cd0f9672483e521d60fa4872510d87da0f8c87e50d3a1a6443460f4ad195ca0ca45684c0198023092886c39707362fea869c39907362f925dad127176940d686990350c22437a77dc6c9221939b6346947e98030e746004cb998b642fa5bcc6d30d921b4400b8b79197103560f780d484e301e41384bb781b239b45ce4aa995522edc77d533980560eda5e7c39b0f812ed65da849d179d) (ReplayFast.packedGroup 6 0x118c1b29280851f154c7c291812011095e000847b0971070e9a78f6481e304947c240e78c8a4032003c4451c310006804800701963e140e180c31cce00040b181671eca3b4c078807f80820432000c0011ffe033c80280c31cce001c0e180cb1f0a1d3c5ac8719013a01fc8b4830b0f3a3c7481e8f6480ff033400380cb0baa017403f400782be00047ff81c301963e143a780cf200a02d406680c31ff2399c5ac871f0eca192480693b7270e3ff2000c1c301963e143a785d5019e401405a80cd018601147fc8e6700c6000480388a7081e400402b8471000e039c0958ed3030a00cc21d807b0e321b443e58ffd05360cfc80640e781963e1402280c31cce00048038007081e03340e185d5019e401405a80a1014601fc8b4830b1e3a3d94432837080ff3fe47c28ffd02ba2672003c15f02c6059c7b293cb1da500060618e67019a3fe40e180cb1f0a1d3c2ea80cf200a02d4050855301ce057c0b1828f1eca400c21d88ff08de01fc17d830f0002001c5858ff681cf030c73381c301963e143a780cf200a28043b387bb04ae039c1be837f2002400c2208c7a84af033c80280cb1f0a070c3a78a010ec21c6c2a980c31cce03347fc80b5196e01f412b844106fe400a3a7c197032a3ff48b48f1c81cf030c73381c30cf21a1404f8d451a8e00d40198fcf1da6039c629428f82ce0a3a12bc1c30146027c130826904ca3f3c7fb81f500a2531412b443b83861a0c33c868501463514130826511223fda201c46f20050a3e1478ed286c3400c289846f10da48020e1c0cf200a070c80080cd1ff21924325900d2016101c2e041c38186399c03180cb1f0a03347fc8361200e40240679005016a100c7ff843b087a1104801837f237e3ac42898f6502c6064c0e18c1302823b4c06e867e838711c402b85530e9e02746f1875f0586070a21dc0cf200a11c40658f850186399c1b090072012175463d87e30fc248e43e6871b19ea3b4c21d800907921d4626f867f823a3c7221dc0c31cce032c7c28cf51da602d4050807d0cfe057c0b1851317da3d92201c0cb1f0a030c73380cf200a111463d87e324721edc74d8db31e3a04747694361a012100c80080c31cce10ec7ff80cf200a11141b0443b881e03347fc80cf200a100c8008649087640321b0c0cb1f0a033c80284710baa02d46c1855109461f8438d83608cff02d40508cf500fa450c33f46d1864e0d1c95b815d120d17163258ff888071b4480480cf200a351c6a280a50ea2100c2e28c608ea3192c80546d58c924032369cd1920191b460668ff88bab033c80280a507be175480383ed07ce3ffc39090008cff3b4c14790028bab033c80280a50baa19fc80583ef0da119fe2ea83df0b8219fc80646d19a463ffa357c167193a321233fc0cf200a033433dc6491ff117561ef80cf200a02d480080cd0186032c02b847107c23fe47338f851ffe018c1b8871b0876403414d92e3032a108a21dc0cd1ff2015c067900508e2032c7c280c31cce018c1b88719256e3ff48fa90088847048c78e4371808a0d8421e84411bf6400a1b0ccf502563b4a1a9c2c303890aa62d18ad4851f057c0b18f6501ca4eea124cf53226107466548ca70dd506360c682451ac106ce2e985d709164caa0acc21f05aa3f6207fc6a50d7d025627791c2810b19ec697861f010a169c1d58dab0daa017c46f80a304920a32042c6d30c3e021404a85a304ee0aa204ac6d50cfe19ec339867d0c3e1d4436840858cf634bc36a80ab0c3e0214147809519b2108a042c6d30c3e168c1548701010a02ac19786d501fe36ac0978bf326620d9c1a940ff8232189436486d30b46187c2308bff015619ec3398158810b1b54055832f0c3e03fc042870103a20dac0d983538d9636ac5f9860325f618e44f88dbe836704640d941d18da6168c230832f03a20d4c0d991e083a30aec35741b38d921b4c2d1846117fe19ec339862502b3176c0ac40ff8c3e1b4c2d186c9015e03fc015843b0e02118207fc61f0da6168c61380ab0daa4a7c1b0832f03a21c0407f836b13e62fcc99881598c52056207fc1d106e2056c36485d50366168c21e85911b56047408c83df17e6180c97d80fe8367056c42786cb067606ca427c6c90a8917560508cc720ed07460e886c9025e4bec4f98bf30c0632e21b0c5a30da6187c154c70108d502ae34a8325011a02ac1b091d720e203941548e9311264ca45dd8baf16f602b40578b7904be3c42154c36123ae0c9483880e500da0aa45e9821b04324a7c95e870123490aa62ea86cf06c2475c192907101ca01b4046869505524a7c1d48e29109e4d2c187945324390aa61b091d7064a41c4072806d01563f2c154947b1b121db41d4802f04a624aa154cfcb05520c941b090710baa1b3c0558695029e30149c045d586c2475c192907101ca01b433a85d51f9629ec66c876c925749548e545d58baa0d848eb832520e20394036808d253e0ea4714884f1256514c8e5492b86c2475c192907101ca01b494f91a50d66023471485d50156051c97286fc8bab19d4697867906c2475c192907101ca01b4055808d17a64c6410c929f24aa4af47148cab1f2e472a1b0c0ab011a14fc192861f03920d84a038ce9260624ac1d48b7f031a4c3410c929f029605342ea946b0162323498c4b7f8c3e0d8467483a90a7e24ac0848b7e86c3)) (q (ReplayFast.packedGroup 6 0x3fe49b182ad1c3906fe0238ed301b6064c3a681410a26000438281bf201a070c5ff90008387064c032805708f20d720dfc2af05763fe404c8ffc83070dfc022840b2761050e0da804709d604da04cc0bd270d01fe0008e4300fe02640c88fff0aa240140238ed3080a1c9c801806908de10fc0988f85024602fc6378f1d1cce014c79c815f1b5226643b087cd227e18ac983900c813301fc098807f1f0a101439384231ffe4014801843f08de01a405f8551008e3b4c0008053032a31bc733806b1e72057c6d489990ec20a4c3e680b3227e122c315900c80ff011c7698fff0076401480384d307da01fc78e80d902863e142b881950912326c0b08f65035602620a1c1d702863ffc802900707da011c76984d30e4e400c21f9009175a1584185414383c206d47ff9007008e3b4c2698d43080e402c36385f717c62e4a03fc11f1ffe401480383ed008e3b4c269803b0ae212240d7807f0a7a15e436e81890133153c28985272686400a03fc5711f0a3ffc802900707da011c76984d300fe26a4203900b0d8e17dc4db407f835e011c769800102ce05847338f65007e024467c8dcb061501268fe8f64808f011c02490011a8a351c03f90050132101c80585cd01cd02660249001013204ac0928571091231ca03fc047005601248ad9000808f011c03f40e38b8a402a024c0470286399c02480e31e3901260c18001008e050c73394df0c42026429d812b200e01247ff83e309be2be4255900508c217547b2812501ca45fc2bb4143830604ac80380491ffe0f8c04c8143200a12ac19f41838cfe060c80184750002011c5e88e6700923ffc221803706e604ac80383e30132154426f8c790f7e1f0c3cf87a1074215ac28241838002011c5e88e670286401409590070132154408e8f1d09be40242b38f8502fa4ae47b2417d949a342a0a1c12b200e01247ff83e3008e02642a88471087602ec25187e3023a48e474d8f1c809301243ce900102fa050c8018455201105f63ce90010256401c1f380f0828704ac803847506f2047478e812509be3e141dc83c880930124078d1d1200901263ce90010256401c1f38471092202642a8811d024a3c741098f8509be06840ca80bf0526044c3af939f05861d3a023c1c3013203c4733804906c23ffc023900502fa3e140bb8f65032615440af80bf037e1d8c3b387bb24720fb40c1814320021d442f34143828615b4251843f2005060e023900501e2399c0be8f8502ee3d940c980990aa2057c05f81bf0ec2485428991e50cfd050e2379483200501261b08fff008e40140788e6702fa3e140bb8f65032602642a8815f017e06fc3b387bb0ec2485421e812b200e15c47f683ed18f6128c8008473201a318c6e78ffd1fee0bfc0a1851317fd011e0788e67030602646a28d47008e117c1e6404781e2399c0c18047013235146a3804905160f362b29008809300046a28d472012012423f84b7082a3b1a1b0d1d1200a095c800847101e2399c0be8f85013215440af80bf0256401c1f383cc84af0004721416f887a115c20184a281e303c41b09005013205bc7ff82570256401c0af8551036a15c41b8900107ce11c41e6c67f032a36a426f81130ebd0dc61fe8bf686c305bc132cfff0002102c46a4257816e095a0b7c16f016e03c20b7c16f038704ac803416f8cfe05bc26f9001013200dc0af8551038601f438f87651b52095e0eb8f84838711142219005237a400a0b7c09909d620f401b815f02de1f0c38f81c316b201f48009005087a11f40008401096d05be0af80990aa2464c3b2934f1b523d940b78f8483870dcc1f180370aa23a6c1e683c91c1a401480485b1013611e48018567201a3e1465b826105a63fe413285151fed02661b88361109e3ffc436873d02be095c21e84531cce00dc0958401023a401c8008f1d09be026403e871d245e4d3c804854b1ec902661b883610e7a095c43684531cce213c7ff8401200204ac803811d1e3a137c04c80b726ce3e143e1816f2326070a12bc36104ae21b2448ca9d157d1cf600081251f0a0dc41b08401200204ac803811d1e3a137c20a900b10da11ec42784b90bee1cf42f885eb18722fcc5ae473d946a1cf4362867505ca22442f58c31037626f2448cb9b0bca2e621a9c75f06a521b608e886c81c7038c4aa486d8256401c78e836106e221b426f8401200121b678e9003109e3ffc1b0837107be10048008e0d0f7e1f0c38d9193269e3d94436815f02de05dc7c28e67006e02dc9d5486d86e20f7c1b08401200238343e19193269e3d944278fff10da10f42218cf31ccd21b61b883df249a144c5f681ab2011213e1b0840b06e10d860959007200a0d842a980f08f3b0ff41b84361824a0d847ff812b200e40141b883df1f0a02fc1fe8411023a40048058f1d09be11c40d081950526044c3af939f0c960d143a7d3d71ff1044e3de9223079200540894361a01203c41b08f1d035e31d21b0d0050256401c2a980bf06e20f7c3a7843b0f3a3d9407281ab22fe0d840ab479da00a04ac8038553017e1d3c21d837107be239c3f18c7b0946400423784072006402c24185f7146a2d023a7c195200a04ac803815f14021d8438d8b591cce05dc9d18f648da312242a581ab22aa400a2ead1950bcd10ee000843d088a2f447334371800228fa19fc75115f10c3e000805e8617) (ReplayFast.packedGroup 6 0xa840738c8300da01ac7b28185182e399c43c8443106d039e00a90031fee18447ff80011ff2039c20a87011f9e48343bd813d26ea1192073cff90c8e402a071d1d1011f001c733807d200e401480480152006011c76980e32002023c7ff843f034e039a047d005000240240038e6700d631f480686452016104404740e7887e36ca071c00100d631f480681b1091202cc156867a813b401c1ef83ed07ce3ffc5fb900080fb402403e809d011f001c047409da01201f400081f8800f011c7698167000d023e6d58e6680fb103c209807d082e3ffc80290012016023c7b281ab014e000432586451ff2424c806408f814e00548019005017e011c769803b06f211d402b80690002036c0b080071cce192c322808f1ff240347e782af18fa40947fe87b303361bfc7fb81e504ea0962047c0010c9619147fc900d055e4b3a03ec40509120f54010830e809343dc2a240158092399c03e8f85008e3b4c0b38007002a070c1854049809240043058014809301f47c2808f08a6401421e80471da601247ff8d4301c63d9403280db0326058407380eb201202740388001052602cc0d88ffd053e0a647fc827516ce0962075c0471da601f47c280e31eca05840c980db00ca402404e808f08a6401422c843d00923ffc03880011a8633a40c4831f01ce0a4c05981b11ffa0a9c14f88a12019039e1f0847106e6015c05f803b0f9648fc90587330f6648e408083a1028a083426b40e3813a40240d585270a9d023e047809d890a4022047d00900fa00540238cf30126023c2ae8a310a4e263a047c09319e6402403e80470a9628c429c843680fb04c400a4049802a011c76980491cce01f4003816700ff04c47c2407d86ba0052024c049002a38042068409200a402c24380e68093115ca274015a01203ac0248e6708ae3ffc2299005087a401c0238ed3002a40046d987b30f6e1ef43f18e9b18f63c7408f8f84802b03ac0248e6700fa022c04680471da6401c22b8fff09a600ec229900507da116c21e80151eca036c1c2807f1f9e023c4ca89a90e76101c3da900b0b260e92047d005008e3b4c0b08f85034a023c203895126be1b547fc408f808e3b4c0b08f851f9e401c7ff84d30002402c2d78cdf0b2617dc60f407f81d60124733807d011a114c8028001065e212c071407d808e012473380eb08ae3ffc0008ed3002a3d9406d843d08a6401401f808f02be01f47c29007132a00ec1f684d30e761ed41cf83770e66027420d8d43229e01fa075c0eb00422f9a075d1091ffe12140238ed3002a3d9406d80491cce401c000809102be2654399809d00fa3e1421b851300ff05040cc807e80fb011c7699007002a3d9406d89950e6e064c64d900500fa06bc0a14015a01203ac0af801481d7060c80290070092399c80484850a4e4d747ff80471da603ac78e80d9132a1ccc3de8e9b1a424002075d00901d646420d3c7b70fc631ea0c1c0491cce4024293895e8093401c0238ed3000201cc01980491f0a02dc0b380072012060c7b28527035645743828fff09a6069c78e927f0aa2152a0d3c5271b960cfc0d3831f19f645ba0c1c0491f0a40240238ed302ce001c8038143035e01f439b821280fb1d8c0df404980920e148ad8049008e3b4c00381651eca3484804404980fa012404dc72d201101f680383df009212440c184151ffe402c03e807f823e3c7203ed00106e6011c76984d300ae06d401980630002350c06c84df2012069403e9367268a026c9668b9d176e27fc4ab873f0e8e0b8c7fb879f0f4607a42d285e10a0501f626987c30f421e242804049808e3b4c003815f02ca3d9480480158a4e45fc015876e800f011c769800701b23c7406d8048800f001c0008e43200a01fc003837f002a10f402283b50822402c32286d2802b40148008471000e0054803807f044202ec0238ed30066000403e871d0e4648e439b87bb0206128c63d84ed1f0a40241e7891915f21044805864b259a0abc7fc422187ce0884800407f802a001c80280bb008e3b4c01980012006110403e871d0e6e040c03f83df11a901fe00380471da600cc80290072006110405d807d0e461eec2378001094613b46198e43200100562758007072240140238ed3008a103c0988f8502463c7400a900100fe400c1bf83b9032a4efc63743b9a00a02ec2a890090a963d9424e80471da600cc113c8eb00f901fe2388053017600cc031844106f201f462f871d0e321cdc91787070f62040464282e30852138427185830ccd005600388a72011001e80280471da63ffc5ac871d245e001c1f690070262048c7c282271e39001e8028fff16b21c643d8871d0e6e11140238ed3006601cc1b09007000e134400a810107724004202807f0e4e118c09889a7030a1b4480443b996b21c743db92390e321114031805706e6179c0a283a10dfe1a8c10685df05c62f6a00ac0471da60364211400796b21c7439b80bb0066001c00a810286c32d6438e87370176134c4ca8015000d0d76227830a867f513465881a6838710f420d844f08a6070c7ff8e670e3a1c7c917876506ba0cfc7b2435d808e3b4c275849101b6342c5e38dad269e108a19fd0090356149c9a3430b88f6000420984b68427011c769816101b6401c4ca81831ffd070e0238ed3087a114c67a8e66837f0004382847b008e3b4c3a6866b037e))) (q (q (ReplayFast.packedGroup 6 0x233430e91a50d2206f42d494c525ce53cc188430f95ea0c3c4bf86910eea20ec97d8b05066a17ac58086a512522bf424e833f140e2b8219fc2cd0ca218a458143358eea20ec19a91871c6a0bdc24893fd15c10cd657a8afd0966127490c90b3059a0bdc570430f861e03f457b430f8d221dac3fd873123561dd443792a305ea46d41978acd040a0b7c4f492fb0c3e0c74582830f16050cbe3488731041e50da135c0ab17de27a4566826b16050c3e930912f16010c2e17590e285c71be417b8f4a85bb195499742d3874e230a150c6f9255d0a7e8d293b2851f49043a4428b8c06282a13aceeb0d7a3c22121c215059a090c7f4877084cb1be448242599846270212bc62926f5088616688a484271b2c18f9465010508361ce880b10364e720fcd3a526f503fe2fe80fe83d314ec71641c592f60bd20e1c0fd272d06fe1cb8af8837b2ecc2d441a79ede47c47d3419b8d1e21620ccccdb14c5064e2c385ac831b4b34931418392d6276c0dd924281170c74148921f0116094c017416f84a212b20a2c68f0d2229520a1c31b23bd050635084c109da1a3c46c81c110aa1e0442c925b032e02fc3fb8473054e256c27341038d2a15d2078c31b04a20cd418a40e781fa270a071c53f064a02340c68bd2819318b44c6409da6b604da04dc53b28c9023e30f8ca5225e39dc028930a80ff0fec8ea403d80fe15ac047860d07be18142d88a0f043e0b542088415080e0be47eb9049209e412c01e8d0f028a0dcc73a87bf133e024a047ca0f011e0b5417c9054811f17dc03fc2d5188a087c52482f91fad01f62f889c88097385c1d84047a5f6311200ace81223d002e80f911d0b7243f2003d0210b6e43fa002c0a3055e24ca000c00104ae001c8038005200a000400a9003008e3b4c7ff803b06ea0fb421f84d3073e4d0c3dc85130f42002c203900b0bee141c2a8828e8017011c7698fff002a400c0029005087e001c80384d307da4ebc5d64007800e01fa002c0010802001c04d8f848003001c7c2811f2002001c7c28f1d0016400400a900306f211d478e800500fa0f4400085b10c710006800801520060de423a8f1d000a01f41e880010e7e1f34980842880730c345c74001802a400c8008f1d000a01f470683df06f211d40238ed301b2015c0348001269e30bc8048f651ffa10747e78039009610a43e7870703d234fc7fb404b800201b463e8015009501f60238ed3002a400c1bc847500021efc3e187cd232610a49a78c2f20123d947fe806d18fa012e69f9308800b3c7400a9003200210f40028fff0886399c0238ed301b200548018475000e3e1401f8cf3018a04c40af8f65200e06641f184df132a044c39940059e3a03c421e80471da6036400a900320020de402b80071f0a01a40008441087e399c7ff804b250603147b2819900fa03047fc813104ea09f48038ff71f9e137c00281e913fd01f60cc9001000e3e1400a900300fa48bc808829320120694699848d201a0a6c1508ff904ea3fda03ec199008e3b4c80080071f0a2e74005c4df0262401a003d00900fa0054801800708ea400423790050802002c0d7922b1405002e02381b5026d001e03e9009000e002c04e900480170994064900d00fa401c00383df07c60fc480085c12015001e064900d011e3ff403e9009036a011c00080e70016001c14f80e312ad03ae3da873a801701f48039009002a400c0238ed300a6002c02b8f1d200203ac80283711ffe134c21f810281d7015c8009007008e3b4c6f784011ffe134c48d40e7a01201f40da8047017e02dc05e90051cce3fe403580f301c706bc09b4007a0120324806848d011e3ff40cb807d200e00548018069008e3b4c000923f25c61f2c3db871b0ebe001c733806b007e038c0af816101223d9421e81ab01660abc7fc8347038a15442a9805f200a1cbc20590011b663ffa071c197002a400c03492e30e361f2c3af80071cce48fc3db8999013228042a88ff9200a43c49e7840b2016039c7ff4007832e011c7698167000e340404c81bd04c23fe41a282d28193038c7ff80c91cce474400340c981c63ffc03e9009000235146a380eb07be0274802847f10c6032422e814081d7038c7ff808f1ffa0a9c03e9007201200046a28d4706e2400402b80eb200a11fc43180c908ba102c0a0c3251052159425a40eb832e00548018069000202fc2a9923713321eec0af816f1a3d038e03e9007002a400c0238ed309a6038c029800b00ae3c7480081011cce03ac081843f200a100448d4103802a400c1ba80471da600ec1cf87b30f721ec439c84270206144c0af8161289a3d92080c44318bd038e00a900300d2023c7fe8197054e011c76980e301d6399c05b8443262a4b8a075c3df1b55038e03e9007011e3ff40238ed309a60e4407180bf016e02f48028e671ff200fc9e7828b2016039c3d987bd12c2400420087251f9e16bc47e40e7802a400c1ba80471da6134c01d85a5073e164c21e82dd1f9d038e00a900300d2065c1538375008e3b4c269803b247e4b8c69c87370f6e494c3af839f087a110c733803f19e6024c0af8261013226547fc801324ca2e347fb408f808e3b4c03e900701c63ffc2699009002a400c000808f201a318c63e8e6700da110c62f80db1ec9023e0238ed301c63ffc01d900903620004047847f244e3fdc0da80152006) (ReplayFast.packedGroup 6 0x58607b809d86461be43618679054207541b78137013a0ab406691fd035a007493482d720ea49949e4415589da18b42299177093a38dc1e3413d9f82295452b897114be130441e8a5b09da18b450b826c827703dc7e0813b14aa295c52f8137261e06d452d84ed22c6155a09dc6f901ee45d47e080fd162e2c7c98780e19636038471b8b1c81c3180c2298af681bf297407e898a813b1be404e836881af31f41b540d3858e0b3450940798d9a21a43c785be80eb1d2456b40138d42154409d843d093a0a2c123862d0c5e18c403a88dd1c66496c3ba885d0f021e2427684f306621fcc3c8875b0fba06e46ae80d3002604e417e8163191605546aa84bf098e106c03c842a802704ec24e85510d4210f414582470c5e18c403a88dd24b61e24198885d0f221e043ee81b91aba18b4279875b01a6035c3ba87f309da38cc0af82fb00263554226816b083623b41ba895b09d2058421584bf19ca01e609e8533126e4c9a009c13b093a1544350843d0516091c317863100ea237492d8789066221743c887810fba06e46ae862d09e61d6c06980d70eea1fcc194873102be0bec03b807918da004c06f80e102aa13740b08ce50e5e3dd20b0c72f1e890556274837b0e1d038646e84f30c6218b4350866505ce13a447687131029037e26482e901c1035e0af82fb01ae01e40b18f7b19ca3d3c009cfd519c21de400980df04960c1a06bc43d19e63a9a069c43d02be0bec9398d8301a61534242848901ae058c226839111da33cc67e40d781ae05546728f7720fa3dc20aacf4920fa3d0206bc4df19c23dc406b815481a710f40d581af01a63c4c029895b19c205ac00980df00f23882069c15f02c2058c6458ead17a238ea03ac13b087a127412386310c5e1544350828b01a61514939851300ea06e40db83030a9a06ac0d78ceb19163322181c485091237946e8806900ae0de44da40758aa2034c2a28513027610f49398659093a091c318862f0c5a1a8414585591a22203c408880d03da1d543eb87f5226a12142448d5d0de637946e8833100ae0de421587cf027a48e49179327079601d4279874b09cd034e09d843d093a091c318862f0c5a1544350828b1bee12cc1ef83031a361564069880f08fa11ec4008dd91bd6355c1bc926723510c0e2a884b307be06e40db830f08fa11ec6ec8deb06f201a431b42478d4215448ab885910ea201c2ac8303048d0c3e06784b88607057c9398d831bfe12342a681ab19d605840b18c9f17a23202145c62910b2091c9398bc11bfd091e70792331bed04ee09d868d0d4221640cdc6291c36298209dc13b0336307461b84c1221e29820cdc6a10c5243bc42c413b8516164430e824707be0eac5f983030c0618e47ab86810276066c31683c7164218b429b855127aa0d343e0419b8a6e180c7ab857b0d022fcc31c83ab0c3a1a842a8819b22ae21bc18793370eea0d3620d8e0f1fe60122187cc2122e6282c5d4419b97e6319209dc24705162fcc350830f033604ec6328a288337311c608862903350c3e2a885450516091c5f986390c5a4df4707871686070a2c1238bf307be16441e68b4b0c5a0f1c1e68b22848f0a2c1e682470942114c27982570aaa203c3c383030c3a298461f8749040a44bc61043038f0e298461f8c24848f091c437940f1605091ea6888011aae20b41458303079a0bec1238a6486070f34350929910de21d43c38793105a0c0c403830f185a4dfc53784a1069a299c123ca8714fa1be417b903f1e96274c530824715050d36439816125450c3e94c886f09da13cca688a7885170d34187828a869b1264239834d095a4f0c58844ad85f61a842568acf0de512b64378877155e1ebc7e38b8488e711cc53b8e1b15fd11ce25084f30aaa203c3c38aaf26f22a42171c4f310a90a2e24c815f05160b8c5bb84a109e6095c5c442e385c611ca145c499069a12b45f0828b22e62e1a256c4990d422c1c0a0806700ca29cc9e1890889330f34497814117c90f361e6869c869b0f7c316937d1c6e21c44298dd3078e2f941ef862d1c6e4df44378875100e0f1c43b87af05f612645be8bdf065206ec3018559069a0cec3258db90ee912661458bde88e711cc24c8bb126fa21bc3c38a77187e2eb224cc4730942114c2798555101e1e1c5498c3f17c111ce4d689a708a713cc2294463864a1b948c5445f8c52313a22dc6a514591156276864c82d30b3490c407580ea06e40b443d18d221dcc75e86cd057e08143cd8b630511023e04783d088a712848bb443b8db23ae42e443b18cde0ec2132c6f704c902660cb809888531b244714249981e0922211d11b240d10369ee8fcc88130e5c24c439f85d60e7a201d1a3219d0f462c2913a879f1b2ca4c43cd89ea369a1e4c41124210ee609492be876319f483443a588224d821cfc58d0b8d0dde37b8371a30e14348a48573082a2d44882801d23210d7617b850d10790cfe2fe88ce85430bdc15043358d9227cc604408f8bfa361c8d2808f23a502163678084861f06ec4b6426b863e0c42109caff04261a4497d8775160a21bc2fe937d1601084e1878af704260cd405589e9041e09ac3458b0484d71be41354213861e2bdc109833592fe03f49549397040a0e4492c4213861e2b84166861d015614fc4f482d5041e1ea456683350b0a4bec1098bd71eb10cd618f80ab15c2)) (q (ReplayFast.packedGroup 6 0xc343d59318809f4a440a5817f012a042c03080ab0a7e1ca402780a3033e2f4c811822321f20a82027c14b02fe025408583250d263b0c394812719d24af4044804f0875049e0308729089e472438240618e520184034806300ce4c0c7378cd104a2051c9e691651d41042e0b9809582fe0c94030806500c6019c29c8095029e3774668818b1c82094c12881271032074c0858431231d049e29c8325029e062c21681d2812b025405590ef27ce01940338903144e298204ac53902fe0c94032806300ce06fc10380951c82068c722812703b502560df8095040f01940338ad71636379c34789a282f323bc9f788b082e705e40348173124a4cb4496417f91b602340bf41db865223ca0dfc06500ce23bc51388b082ff234417488e482f3019449389530fca25220b9c06900c6355417487d50ffe251204ac095029e049e032806900c6019c6aa87d50f220ba44818de7122d0256032806900ce24244968dc3265a20d4492879b029e379c4794017812a005c19281268073514ca3591ca802f01a403180670d961b24103801718ee06fc63f4017840e2dec36486cb011a05cc01c825f002e02c421b4173840e01a40338d63246a35a204ac6f700d2018c0338095040e4a4c63b8d63251e461491a878a812b031c3ec826f012a1fa449d85090a7a1bdc034806300ce27ac18f81db095205cc2b9817f02f206ac20a84010a9e149c73793f305f905fe18f87e9012624ec032806300ce3904668872b0a2a38fc72985b90b6a391c1ff8e5082e727ac37b869300ca018c2b3817f02e6393a0edc9eb063e24ec29e86f70d2601940318067229215bc97581db02fe05cc7208cd112ae1cac7298e3f0b72120c723426f86aa025604a88b111360c3c45b40958a1a049c37b806300ce0c7c44e809511ea23c447b84ef06621a9407f86bf11f617741cd826e812b1bdc031806727de1e543cb87f5030e2484183890d1226241c485809501fe24ea183c06300ce0c1a198c31f11e223dc032806312760cf41e28e9f02f23dca187c68f1bc10c1e9f78797030e35da063c0c711d20c0e286809c837f51ac214415b82b6081a093c7d913d5031e18188db11d21f640df88bb013a24e4287891d12820bdc37c869300c6019c2a2840922be24943cc887527de4a6447c83270636454c1b38127111603f40638edc837f02743ec850f05ee13ac37c869300ca01a4031830710121d743cd830f27de0cc41a689350be635d40df915311110d3617b86f9013a143c18388090f364fbc198831b1002203c275806526e22a3a187c30710061fd43f688b9116622dc26294c1012a0c3c45e4331860e200c3fa87ed11ea23dc47884c32982025447d830f9e9624ea183c06500d2350489589348607019403188e90d261be404e8303060e296c2878943123e2c6c3ec83cf189214dc44689271aea46cc5dc43078606027437c8693060e1f641e78c490a6e0c3c442850f11121024441430f8a72221a183c31b013a13ac37c87d9079e14dc1838691061e0bdc5448934861f0274275806500c603f46ba87570fda136c8be850f037f06fc4914307813a22dc45a850f1172102445943038df21a4c18188f5115e01940318e150fb2312444043038df21a4c183830314b50c1e0328067144d0c0e3be88b91892004c43d42fd80d2018c5a78e6885d301a403180671b5e3552173c11900010a86046859919d10a2e837828884e34bb4148426d805e5314958424b8d9a46d43c782e105ea083c5024247a522020a10bcc95192e1baa04ec2f7013907860f892dc839f2abc3b841c7866e0c4a0dcc23301623b2a0b1c0a325e1050e10a820f144104f602a91ac821f0a449bb8286813b027409e86f922ea295c0878a5d0c0629449be88710fea025452a410f9c6e04f204ec09d0df245d466c9323021e335c0a1815c813b1a4409e809d0df21b0c33a8fc122ea07842c886030426058c0e383c503721b9c19185ad103e474c1ec8ee882c71be48ba81e10c0604f4316809d0bba1b0c7e08b170b22084c0b18b0909360e5c84d90950c8649420b1c6750c3a16b4102820d13de073c81f8b27164a12840b1420d8bb221020f0c13d0c5a1a4437c91750bba083410b832103c1085e34881b8841b1a4409e809d03720c848f78ce683c34a5c4fa41b9827a18b437c91750bba1b0c34b81b8838f1be4361813d0c5a1a448ba85dd0d2e0c840dcc86b0eea41fa0b1c4f925c104f67e081b9167a04f437c91751f82058c3018b00827b04f43488fc102762caa0dcc83d027a1be48ba8fc102c6180c58f8b2b098226349d48b0082c704f404e86f922ea17740b182151cd9058e7e08b4282c30b1c138413d9f82297a09dc4a105c5043e66c932306dd03860e38a60813b04f404e816101c203f44c2810f02aa2622087c161027a038407e86f9130a13047e080c9013a1b0c07b917503c24c3c087813b01be180c10984ef04d904ee34b820d13022e8c0e7897f042e259a070c161013a04f437c91750d8619d433c8fc1162e260c09d91fd01c2058c0dbc691042a135a0b1c1e1162e2c7430182131b560ddc1e28e5b0dca1ba44808f7d23aa215c8ee409d827a03dc7e08b1f01fa02744c6413d9f821be436180f714be18b452b91750d2e295409e813b23fa058c3018a5d0b7a455a0b1cfc114be295c528845309de296c0f08dab113d) (q (ReplayFast.packedGroup 6 0x41121a7c62918a909ae29e826a869b1dd43d3904281131b2c044808284d71b2c13542139606084c528943f0fce0eea19ed25325a90cc6a7e8a5a861f0c9456e430792fa03f4527430593a2410c4b2413d89fa04f217ec13500110ba6954898480b32f34628400b978a01642908e74800f001c00542c3857e1aa4448828f09f5019e4ed806684df1c44595826f2029001e00385b50b66405a150c63b1fa5078e18e8e8703c63c9c5e542138426294214dd2fb169509be724901284d70c7ca3242678bfa1a94494425fa36a19946d04187832e0a6404c8765030d089e39288df0b5d08262d19196810b14ec0428102840f2d4c5bc41fd8d2a253a09ec4ff1635000e001813c83b7000c4ff41d38006256a0a0c003028107260018998837f000c90541a780064ee20d1c00319c5067e00186fe830f000c6f1417f80064b8a0bcc0030f9505ce0018706808301046ce416b891a1d120b2d0950b463f820b0cb5715ad056e30280950c0d055e956851682a3165c3a241279a0e0e642f141138c060eac17286750d89042e1078160820f3d2c36c912e81d717ac42040c7848e2f5204ac50f0139022618f89ea80d306ec4f04059978a34b41338fd68083006464a4031870a0e342ed40099b563a2c01880a1014a02d406780cd019642cc82a809500b201a4095811d0082000c7d38f31032a014c85c85531d1602240af81a717da1c9c28990ab08de1104004876125c60b0c9cf40098f9a1c6c21380091e5502260ca8cb7006e1c8484c40698062016404a80cb1f4e033482a80cf1b563a2c77780891dee340438f8765013242340638f31026e065403483451041031e85981232172154c85e8bf70e4e42641f693bc812b428c01880cf216611c40658fa7019a415405a8dab00b2025485c855307ce031c08e8f3109be06840ca811306a5031e7d3855320aa3a2c77780891dee340438f8765059a025a04ac0030062016406790b308e2015c0658fa7019a415405a8dab1d16048c0958f311dde065485e808900d234041a283470e3242343e58cdd05364302044d0551d1601061308269118e4b9c7f34031a17a017c010803116d6428a018c41d1b56235402f801d0042010404a80311dde42647f38da3011242cc06390b902621a642b185c9030a14fc5118ec303561b9c8e5852708d1031e26983e314f2083c10a8a1926de2bfa04aceef21323a2c0af8ef702ca04c408f81a51ede42e4798815722fe144c855844316d6428c1f184df249900c602f8021012a00c41ea90a28063017c0208eef11aa4264018801d1b563a2c1b980c71f4e02dc0758f6f0356055c8bf8513215611d42218b95084d03ae6d58e8b00be235484c80411dde022485980c71f4e02dc04a803101d642e409186991e6210f411340eb89d60f8c7dc92fb1355031e09891fb21710256244847f214642cc044c00311aa42641b9805700be0104777841d1fce00c46d58e8b088a2d641f0871d06c21edc85c83a102463c6c10480d90e0d01d6138931280d336ac0958e8b249631b4777406780ea296a032d0bd0b6e4282031c47f26ad018631489cc809f077429e86fb238e05448364039811a302a00bc2df04d5004634786cc801b4fa489e8dd50e2a2f62001d2fb0006031c4644003801a000c44e400d91561a446f040038022000c030800d16362524032806900c63504404875d1aea296a001c00d00ca01a4033803910661ff44a2800327ea0034034806727f2252a001c00d00c2013c37b803910661ff44a287dd106a1e6c3ae87fb002e056c063806500ce02244878de7000623e4492831d1f29022601c88330ffa1f4c03280690a3a196442e4039801a01a403380391b86251201cc7ff1ab600e449e4061802e01a40338061100a1fec6e1889480c3003400b888b00ca01a428f88888023005c43e800d00ca01a40088d4f0ea61ffc28d88d680230034063806500d2018c458890f0a3620243ae8d7512150036006801100d2019c6e188350f360184063817880c301a40338dc3106a1e6c0328de711890046063800d002e01940318067112a240c48b8de70f321d6c4178a60801b013c00b815b063a022404a8061001a254c29a87d928c9003618e804f002e056c03480671b8618a441a88330ff620b43ae87dd10762344001888d0dee14d47158b81111d000e008800d00060194034806300ce112c89e844907764fe40b5849b074603ac083406182160ba40308884821722544968d4f1a7a3572030c06900ce353c3ac875d0ff6018204ac089063a031c48b8909018e005c027815b00d218a417489110dee14d4715890d12261a842bf93368113031c03480670112245c6e187fb077622c2044c089009e14dc00b815b063a1884a32801700d2019c04a8dbd1b85025644a89530376353c3a9875d0eb644d440b87ad0dde0d3c2ac408980ce195432d88e50c523b02027c96300d2019c9f586911181005e00b88e880731a3c42e4017818e005c01c8083118a00e4033889d00ca02243508a73009d02264868039113a0ca40328067060a1e5c0c380631aed018630d86570d99013e0fe88b0807305fc03180690072018475040398072018c0bf806700c239c201cc04f012a00e4030817f00ca018c7274061812a1512027c09502fe042c03080890a8e013a044c147039241d2027c17f00ca018c727810b009e) (ReplayFast.packedGroup 6 0x4f40b5889901ee082c07180050d2a1b8c34986df1a6a381c20a840714920a4414480c3025e048415a8d17199a06547018c7d017e170c88540d1827a001434a86e30d261b7c2ee82ab058234d400d80d114910b06155816b041604f407182c30816048400c80f7152a0b046e084df19810b0e0b582ab0bba03dc10580e308321b8436b8c5903de048454a42ab82d6082c09e840107fa0aac16180050582349c3258d30858700146bc864b1b890b0634a869309a6164c60f42ab800a0b046c0416b81c60aac0b542c18c9637d200dcd511c0e19b433486931bae175c00d416b826a05aa155c20b01c60aac20a812f025206440f78c8e8557038c00286e10dc61b5c36f8129191e324c11e81d08417001437186df0ff24c746d580e3025204d41058213027a1b843718693031e0aac16082c319ee31c469a816725a20062161c13d0d2a1a4c52442c1800a323c6498269001d0aae1098693145e278c65184ef146d082e09780e2827b038c097813d041603dc15580d780ba038c0908135000a1b8c36b869323da275406b42ab842617ec10582130482038c00286950d2604d46c08e070c121fe42e18d35046e3542120c4f70031082e07186e10d2a1b8c36b86930dbe082c10981290bea18340e8420b81c604a4105813d000a1b8c36b86930242017412080a718fa0dac8f642418c4a1142105c13501c505ae0948ca2827b090409e816b0826038c0948625000a1a5437186d70d2615ac090913323da4b2c105416b81c604d4071813d048205ac1558e0309a64c1458d42ab82521a543498ca3260a0b0452d416b85564c1458d816b14b61a5434982c18d5a0b3a155c0051b0237d46e384110c96381a09ec24101c6084c09e81351c05090607186e10dae04d42b940e3800a35cc07182ab0082368c10b84130481085e0208da3000a35cc6ce81ef04760b9c69440418822364420b8d9d080e364c20a8d99000a35cc37086e30dae1b7c0208d031d66154c58d84d3042e047465d81a109be0b045cb42ab81c60aac6d18e27058617046c942c39b32084c16183e11b210b0e37086950dbe01141d983b706fe2e82155c0e30d26084c1618d9307d60aaa1a8cc851a0a33d2161c0e30d26084c1478d9107e20aae2888d9c851f1a5443040e38d2a038c6cc828f04260aac1f783e91b2221846c942ab851e1a543499372851f038c37086d7051e368c20b80410af10a3e0028d7301c609063258d9881c71a5433686690d2608a420a84011b46038c11484151b4600146b98119047a34a2114c6950d263c920e7c3ed0425037e06f8b1c83231b8436b8b7282d713c400c406388fe018c92f84b882b7177c16740d1a25a0a22037c6291849006e2db8b4a800b01bc0028e4d000a19b4334801b01a236dc010916c8037056c00286950d26493c3048ddf1b561c94677801a82b7001410986950d26056c3048389019a237c02f8dcd00420f646ef83e31c0e04d46d1415b81a2001433686690ba652dc066805f004239ca068c0050e1101be00286950d263b7a00dc2130dc21a5436f8dfd07c237341d98fc51a2601148404005800a006c037802500d64b1c94e4005800a034411485dd057e056c0e7824082b71a4c34a80f3a5f62d1a068c0d106aa001434a815a81a30d5406880050dc219b433480f3080e10542ed92170dc61b5c1b4816b1b3d03ce00282ab06aa034437086950cda19a436b869301e6142c90b8573250e40aa079c005080e03cc0c8835506a2034400285dd0ce2048420a8417025202fc0f7828f152a0d4c93540bf999a345c6fa8d511b62375c65180bf054611c40e9428f857e1a4c0f7889105860a3c5b640f386aa0d4415580d1000a19b433480f30242101c20b92c10252176c246893f1bf234746a98db51c06333c15181a0859f44cc61e42ab86aa001434a866d0cd20aac15782cf02b50d561aa82ab0d261a5437186df007a109408b4355a7ae0abc334866d000a1a543498605059f101c2ed40d1859e323415686710dc61a4c17c8d8d01a20c4417fd2fb13e10b3e1af80050083047c2038417024a32ec6c98d9d09be01020f7c6950d2622444988215226630e2002c0cd0009038e2eb8c56800b0bfc97d80e3000a0d84167835503de18fca5b4355a5f60d8416780e306aa08cca5b848d1c150d5697d80e30cda19a42eb8354800b0bfc97d80e307be1b8434a866d0cd21a4c62b91b70b62175ca5b80050902121c24692171bda376c6fc91a90f7e1e7c1ba81191a6d0dd634a8693204a37242078e03042a30f2002c0e30d261a5462b94b705fe4bec00282cf0c7d0bfe97d837881c74bec1c686e105fe038c200921685ff1a5434983d306e9038e1c680cd000a0b3c0f780e305fd01f634a869300f9038e34a869326a646dc0f78005059e02cc33686690ce21b8c31f85d323b244b499f8b7105c23af495d88a301ee253403e86890d261a548db86cd0f364d4c37180e314960dec3818ac929850bfe059866d0cd218fc2e98e1305fe06c470542ff8d2619c43718dbb225a4cfc6b582d705fe33c40d58e0a85af18a45ba41ef8d2a1a4c1ba40058d2a19b43348693263e07bc16b8361000a315a1c6c0cd06f10dee34a869312290de681392550d2a19b43348693016600141bacc5706a903ce336866901e63d821b0c6950d262ae21aac6930c72316c70943538d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x271a027d2fb009d00e697d803880df4bec03742d7a5f60b5a0ccd2fb0331018697d806084974bec1254259a5f60962221d2fb13c5110697d93c088774bec6f44431a5f62db2216d2fb176910ae97d8bbc88534bec53f42f3a5f60bca213d2fb112d109697d88a8883f4bec6064417a5f62cba209d2fb16d1103e97d8aac88174bec5aa4409a5f62f921ffd2fb16290ff697d8a2487df4bec54b43eda5f62faa1f4d2fb17150f4e97d8bf487a34bec4b743cfa5f629d21e6d2fb14c50f2e97d8aa4878f4bec57943bba5f62c8a1dcd2fb145d0ede97d8a4487534bec50a43a3a5f62d021d0d2fb16b50e6e97d8ade87334bec5b24397a5f627ea1c6d2fb13490e2697d899a87034bec51b437fa5f625e21bdd2fb13810de697d899086eb4bec4db4361a5f62d3212ad2fb04aa2fbc5a341938c3a0ea40c9435d8efe00621a7c62d069d061e05e818680eb36ac3928074868b4e0c4dd41c58e920712103c2c7059a28420b7c2cd13cd052e05286cb040d013618f804d132502360a3814b011a0c94310931904e205ba16ccf5d01510b2e3249052855714ac00c410382e61dda04bc5f9042501ee1cb8212809f2d34a0c8b1480732d9495d8aa4806b0d74081804f007200d497d82d8806b013c081803907661bec1ae81dd0aa20984191815f068a3b7c3068fbb012e1d8438d8dab18163a6405b807b006a0ee47f7404f82061bec974853d0c3e02ac99482ab1b56013a081c1dd0a7a142c717810306ba0b2c2fb85f1168d0b2e2858e2f0a7a077416581038702040a165c3610a7a485c248860f06ba0b2c97d837485974bec5a3821505950dd65a387ef18010d86285883d0a7a485c0ee855102be0d148e8812900b604842008b511e023cfc8738fbb21e6491c95a809686bf13bc109435581fa097a0b6cc4b02d90d4e3d387a5100244d4a398518869b1a4442e42e78d22129a167c2c712cd0a2e3729358800b001414542c5800a4d2a161c00521b50b060028ec2856b001474942ab800a3352115c00504550a3e00289c4850700144494243800a314a120c005196908a600289d8842f00144ae420b800a35f20ffc00503fd07de002828283df00140fb41e9800a1baa0e8c0050d0d072e8f7828480c714dc00c4039800a14f40ee86fb0642188402080391126023483a8efb24ee2dec11192d88033006452c401b8be2006c16693248033386c59980630032072c37b850d1c6a03fc2488b350bd646820e5cb191662050459241918bd2084a0b5c5f10485056e19483d0827b083c1628691150904ee276937e81c70c7c0e5945680334bec00c8b38817f126c1094019817e143437b8a590d22006470d8775166620ec07f91a716690066166801881c315f4109401980322ba206bc39b042502fe4c3801914b22ba4598807d8d220d32031d2fb1671010600281e8803708547f4401980322ce42fb8019156e500a00cc09d0a1a025410982f71662006454d8aa709422f3c558933501c22aca00cc09504262cc400c809d09d6128400d8c2904ae310a00dc09504262cc417b9335164a114c59a40198d222cc404a8213003204ec6014019812a084c04e84eb0b2900160208063003613ac00c86e10d2a19b433486d70d260014097812900fa15e405f84070c0a176c0f78119152902fe002812f0dc2006c27586d7025201f42bc86950d26035c2f882ce80fb0104031801b00321b8434a86e30dae1a4c36f8415080252dc62b8ddf19a625640e8400580c6006434a8693000a105420094b701c5001600c80051b4a35cc3248d988083018c00d84eb0dc21b5c03e84150242047c2bc804080fb0064031801b09d61a5433686690d26048408f8da3042e315c914819080c7018c8e886950d261c2476f82290252084c00d86e10d2a1b8c36b86930dbe37340e883e30482377c8698dab083d018e109801b0d2a1a4c031828f0e123b7c6e683ed1bf9018e00c821300361a543498709296e0e246ef83e71bf9006e34a869300c6006c03e8edf1c0d01f6384801b8032018c70480051b0201f420a801a80fb018c00c8e09000a36043238e0680c7018c00c86950d2601f405f94b701a2315c06bc019000a035a071cc571b45035e7098d850c9237f2068c0cf0ac632ba05fc4170e1101f603186e10d2a1a4c36f8405276a229c39382130ac6118409a92fb21a63642031ce03026a367a00dc6491be90066071813501a2380c071813502520484068820b0032101c49f8415025e1b5c3708573027a1a4c98289471869006600c80d11c15006607180190d2a082c33480d1025e04d436b86e10ae6046409e866d0d26177403184010bae006c0ad8b4a80c7177407180190d2a087c0948005025e0464105813d0cda19a43498c5726a646dc2eb848b07fa02fc03191d700fa03f4648823b192502fe06880050dbe1a5400c821f0dc6010c67f82710dc2118405f8cf281a3038c094812f01ae082a05fc0190086038c67f81f30dbe04bc3718695043e04a43708189000a09c406193df1eba19c4337852b260e02cc15d899680c7006408c86690cda520c2eb401981c604d40b5820b027a1a5434980d1017e006420383fd1a7637342698ac5154900660b580bf003204f444c80f70416038c00286e10d2a1b8c36b86930dbe04bc090805d152a29244988291051215e42558573056a018c67940bf81a2) (ReplayFast.packedGroup 6 0x40a006c0eb04120e5c193868f05920034122831906f20b7c451410b826603ac205838d04120ea4008878302160f3a099c0eb0d1e1cc48d58221071a30fc1e740eb82b60f341dd80eb026621441b0831f01e21a44314826305920ffc20b800d147621ac122814f29a9098e1b0862901d604cc18f83e915ce44f451d886b0ff6053c5c883b082b70f34225839b05fe056c1318c4d072d098e34883a924fa0d820adc3c705fe0e6c1e6832502b6217a0c9ca5b166e0dfc0dd819282db05b40a0837a836306c465f416d81fa05b212ec4191a990956218825e8483438c0f8921e843312d45f3801884130eec18e80310d1e21743e9877510de0f341bc80fd03db46d41b081dd8cc60b7c32f845083b3128452d41cd80520bac8ce81f3267e46c20e3c20f072d062e1c480fd0731056e0ad847b166e21743ff84ab02b62cdc37280eb08f60e6457283290315056e59b86cd0f5e21743c886e501d614fc1f783a107d23af417086e90dca0c04961815b04c60ff20c5d25b0cba062a02cc07b00b1062e8a88360810303ac1b08133166e020409c814f07fe0bcca2d408181d61b94018804d038e020416a8047063e020c953813303160d8417c87db1fae1a0c17682eb0996110498b913d0b564d9482487fb0e2a1774818829a838f0c7c01880eb010604cc37286d903ba071c9508c6b1c0a4e6a0e3c031010606640788139029e0cbc9d2840e81d703ac1b0868f10ba44d4a07841683671a44366825d2621064e52d889111b1020604080e2831702840e68147264104f609e85728103020409980310c45055e1648a8481031b2c161808080f30a142698078827b445426141338db200c412a410fa3a6064a078c031072d03ae01883b901e20a6c31680eb29d220e2078c0f1012e00c41dc8b3700de4a5a078c6cb01c60b0c5728031077203c418f803d05a6230c1d794c5027a0f2a078c6cb004e0b0c04140e38062020a040c03d00630f3401884cc80b31314a5e4031806201641b080ab063e18a41e6861f08d2108434887310f0221748d587fd0fa618548a286610cc6091489c82ef0272081418a92d30dd901c618f8613062900c602c802706c20c7c365814f08f601c471586fd0932126c2b48c6b0316020405982510892466418a826d0d0a19e48fa82b7096a106c01893d50535016618f86cb006a01640a7847b00e238ac66580e3090a12d4342848108fa0c4c94f826d06b60d64043810e81c701c401a847b029e03c40ec8ccb063e02cc0e3833703da038c342868305da0bac18a8c6b04ee12d45d2876c80b300d4977803501560d8418f81330cf21a5c5e4805903660e44104839f05e60d8c9b68421064e055c379420986c20c2414d41b3815600d402c861f11861a9a02cc361085a01641ff807b077504ce05581b30b1202ac01a81b306d60a6c104861f063e1b2c0ea8219220604cc615805e843310b4259836107fe0eec210807b21d20d7490284368267090498585a3026506ce1b5829b006a02ac1b0861f240e230c16985ff0432086c1c8843906c6108488881b3240d0826104836b86c202ac184c3ff08424f52104c6db006a0d84055861f063e0a6c18482190436082421688c305a617fc1c8843906c6108488881b38bfe230c2c280a716be4db422491db03650d8e1e9840907da18a422a4209806a02ac1b0861f0412230c1c8805986c60f4c02c825707d90d8e1798421088e1f543ff85168413086401a8361015612cc0ea922104120eec1ff807b06bb108495990e9086e121c0184309853600d41b080ab0c3e0c7c36591f7240e3d7c1c8842d03aa0ffc1ae82bf05120a441b58087061209021aec5dd088e1f74421865280e311ec0a7831f096e0d7400c80710d020e2c1b143b1946603cc30b85810536186420d857b063e053c23d84d1096a1a14240847d17920ec41b1c61f04da4a7c1b185ac87630c7c0a7868523320c4c1598bc90cee020c4128743093635ec31f83f70761134625b841b0c3112de0a7847b096d133e31689ca88d3102423483ec83830d7c0e040bb88960bc205cc0bb01723b8a266ce1b01e512aea168360833f067c38c419989560c0c0cc44ab81ee12ac605850b1b55132e1e5820f077112ae6058e31006a132c2558092899736ac60540798d1a01e2264c0f3042a0f32251c5eb0be22d0a1fac19108322d0a1efc3df0945084e1fa821287830f0410943c38786084a1dfc3bf04250e4e1c9821287c30f8410944938926084a1f3c3e704250fce1f9821287d70fac10944a18942084a1f1c3e304250fc61f88212878b0f1410944c789e6084a262c4f90425130e289854e897f144c26744378a2610da21cc513087112e628991ca803314b400c44b78a5e006225ac531003105260a48018895b14a400c44a98a460062217c42f0031126e2a080188933150c00c448b8a4e0062241c5250031054e0a98018829f053c00c44818996006223ec4cd003111ee29c801888e714d400c430f8a7e0c3a046c06d0119071e18d81c6816f02dc3574449863e11220edc05303b511be18e8bca88d31a3c892445389821a843ba913d229621bc3fd82df08a1103e514840e88a3208c8f49146889f03f461d44198bde084a1f2c41907ca084a226c40518c1112e170839a88930bb49ca430b863a0c2a171c2e3042505360a6801882db06ec0b64445a5f6)) (q (ReplayFast.packedGroup 6 0x4a6c4f64095801a1bdc30f804104162c845838a3b08e501a625080688103025c040403d8be22112008c00d05ee0042009d3e3000100460068303002202545934011801a00f41818011013a13ac009825f16350256009803d02a62c5a009c00d007a025404e84eb0942004c8dc917c8027003404a8013013a13ac0758b1e807b003401e801301aa0c0c4c48095013a13ac25080e716564dec12b84ce81cf003406a80e7007a0c0c4c481551309039e01e898281ab003404a80970606004c0088691013a13ac07e8b1b0942473c0758c208027003499a8e65007a049c06a80130266056c0ae80e709423f84006933500221a4404e84eb0df2087c1908a8881cf066400880e71635056e70d801082670034732812701aa004c09984a102a605b2099c00d25fa4cd401e809d09d63f849d08274802700340939335007a004410a81330026054e0068011013a13ac12f401396c226c40ad8b1b0026301a099c00d002208540939335007a06640ae813301fa2c6c0098b608267003401e8011042a4cd40cc815d1cca1a440a989c2824f003499a8e65007a0044348809d09d61be418d8127042a04cc0cc815d031203f454489c28313003404e84eb1636128412b8c1c826700440938215026600340088215266a0622099c00d266a04cc40787870fd60034008809d09d60bc4a258b1c8267003473284a106364bf42ee809d09d61be42ad81b506de0afc00886911c21049e00681331cca12840938011013a13ac17a884d0f1904ce0069335026606261818b3a8267049c00892f5001a049c008809d09d604cc0b6c3031635049e00692fd0bba4cd4732803d002202742758199024e2c6c07e89c31372035c0fd9388824f003499a803d0022049c70d815d868a0042093c00d1cca128418d92fd0bba027427586f926fe0c9c1b382bf220d0356006809d02620034181800d0df24a148ff9123064203540ae403d83aa00f2047c69f0d422caa01ec00d007a0c8c37c836f0e4a003419186f906de023c168803d06d202740958dab00be02140c790e1061a118a047c00d0606020c00683230df23312042cdab147100460068095001a0c0c52d82f7002202742758085266a53f4047812700f645dc5494127801a0214181801114b653f417b9335013a13ac0b6408f801a0bdc1818a5b002253f425980971b2e027427587750f92084a042c00d0606296c17b801107660214a7e84b3212902160088127150100f604a800c8023003404a800d010a00f404780110c3a44bc0878d86802343bc5558a9f13ba025c16381c100223842047c00d010a00f404e84eb011e2aac0ad8a5b094207e20adc3030019023e047800c810b003404e84eb02b606240428a5b031603ac595418b801a128404e84eb03f10626006803d013a13ac0c48ac082b7003404e84eb02b62a840c4c0eb0606296a0adc00d02b60c0c52d868f09421aaa0adc68f16564a6c4eb403d801a0254006868d0606296c01e815a82db45dc550415b9532054e25082e2829b053c6b341338c6a2b0a085c00d0d4a1b0436c87410b0a32941fc85d7049250f2082c00d0d4a17f47a5919721ad040e1198231015a343207cd385000103ce276900f217d03c626f8b2a81d712848bb40e3801a027419d8a1d226e2c9a05dc5e515b1020605f93fc80ef131c5044073801a027489b8a1d157a131c84f406f94b6386c4e14069898e3b3a030c7370209013e018891880730f1484e4035805e054c10c4031815a4702008c19903b100361e68011006a0034018818b007100c6104804f001a1a441db8df10061013e1dd8011065e03f41bc400d801a013c19081990d221dd43b586cd10de1fec3c781ed0175013e0068199038e0a1201ac69105c200d4366878f05e200440068199088900d600882e1006a0504451837a806b0dd4009841e806300441dc844322fa0e02008c04f00c203dc0068011006a00c456b8431082607548eb806905ae4dea027c00d00c2004401a8ebd099202ac0ea8323040a187c5ee869101ee013c23d8189031e053403980871b120e8c1ff876d093a211a030c00d002200d40188039a576095401c4011801a0184071808101e2066404b820f05ea08343c7801100dd0186030800d03320e6c27283b9076e05041c0406995ae12741d04061966e092a023cc1b027900f626280d704b90036034800d01d60e341e7842b0d1e1b343c7832f187e0ea4104840a801b03ac034800d079a1a3c1b0877510de00f4314868f1146197c42c403d8712018419486f4801b0d8431480690d1e03ac3ba886f001a455c1bd400d80d21a3c1048775107621bc01e80470c9e025c2ee800d00ee455c1f6403d841200f203bc20901d64e3434d82052552064a034c00d06c203ac5728375081218a403b820907722e9c0798b3710b601a404b938d163500361b0800d15ca18a403b820907720b240758375166e132c712407795ca0e6421482cd05ba0882006c361026600343478629224a104a006c10b0d1e0d84104877510de00348a386a1247a0e02006c10b06c218a434787310fda46ac099832d06560f34104843d01d6003409c80770982096470a837a80ef03ac89e87fb0d1e1dd43d3807702da1a3c45f849f092a4b1407c80fd084e072207cc4d905e2198c938407781d610941e8843b1c2a0a1426c80f9254a4f1c03b9213072a) (q (ReplayFast.packedGroup 6 0x8f476a81191d99015606e8f0d00aa336477181151daa0aa40914115801a335c0518045070608cc2fe88ac8173335c052872080ab003400980dd1e1a09d477e83e31e060ac476a81151dc60a5c6d5800f0172015435b8133025e017c0908ec501460294756819502760e1c1c28f07155204fc4fe8f0e827f328469c84770e3209346958261051e3b3209dc00d01ba3c3413a8efd00be02941f183d51e0504ce00681151dc6037478682751dfa0f8c78182b11daa010c091c2371d99045600680111dfa0374786827507c63c0c4a88021204e0f5206ec0130246045406e8ee30022409c390411580263c0c1f5811481bb004c06e81239dfa0fc408ac1351e1103766b686471e1d029e0068011014e1a942c280dd0ba60abc9eb40dd802212f2053c01101ba3c340538ca127ae12f406682d5204e0abc1568ed517fa3c3c77985b5022a4c5c0118ada822b00348b086830cea085ca1a40dd8022089c30f82d4807b00f406e8b1a8217004400d8ae481bb003471a803a807b00f400c869110a900f601e801880c301f44d8403d8022003401d88d309d62b9434882cd1c362c743ba87a710de0d241938ad126fa0c7c58f858501fe17f436c8f5f1cee32940de837d251607cc5ea403b80fa260a00cc011149e003455a803b14aa018452b937b09821554312880f10221fac3fa84d510260ef400c83c501ae297ca228a5c8033006452a803b001a0e44009850f07ca1aec301803c80c313b452b403d8072154452e803d073a25c41608a528033003401d801901a63bcc0308a410216180c30080dd0276134c5558e231655042e00880130aa2436402e812f1f5e00c416d905d047608f47f54061801a004c86a86bd0a1e025c86c40198026048401d80d300320184085801102720c9c19d814f151e2a62085c011035247cc09c83270aa204ec19d859706820bec0a78293056e06c41a98f0b1e9e407481d8a4f022a4e9c0f5833d0e7d0186193803b006e04ec52b4019864e00ec00c803702760c9c06d897503760d2c3d688070ab10066008815f064e034c01d85510676165c17d801903623c2c7a78f7b01b2486c09f937f09da01843a6401980220cec18f855108f6418c3ed868500310406008815081bb00448f38ae481b7004457340d38252004a01dc03b14b502160088a4f2252297a01dc00d1c6a00dc347850d0dee00ec22d807794be298434f863310b100ee006868f0a1a1bdc530803b14be1a9407f892914ba177406b914c8077064431340398022460c527403780fa25ca009c00d002200e401b860100263f8401d8077216900ee0098fe10076003401c80370c061804042834f216902160068011007200dc30080131fc201de890904f046e43b40004037a16600440098fe1047a08e482784bd0001004e0068039006e18043a084050232003401c86010216433c9ef86a5002601b46cd85d70d02090a01bc01323fa003401c80372166180c79690cf0a1e42bc8588c67213a137c31c8ac7216900de00680110072177440e93dd000208ec8279255204e034a009c00d007228d401b90b300264f7400080770476413a03bc00d002200e451a850f006e004c9ee80010d8a19e485982d5224209cc92a90b5062e4b5c2da8adb210d004e0068039006e42cc51a8fe1047a08e4009904e806f003401b8fe10072180c51a8639216a016e1a7803b842a4e9201bc011001a00e43018f5d27be433c02d802f03e2000402a81f3205e079410f826d04c23db42088407212a42741b98077006e05cc3bb883124ad00de0068f6d007201dc14e82610a1e42bc01b803b1d123bac13e811d024a413c7968fa109be0db40d39087216211e463190b480ef037406d8f2d023a3baa02dc05b0071006600c84b5090a1d1201cc03902a601dc0808133020a0f6c84e800100aa048c0958dab026202147968eeb1d123c647d0904f01b200cc0ca829702aa050c1df83c1034d055603b81231e5a04c47d0812b1dd636ac74480390086079410e82611a11050e0df83c303b504ce080800100aa00e403b8ad5219e087c84a83d504c242741b98123025636ac09880431e5a3bac7448fa10446036401d8d0103ca067a080c00d007201dc0f8850d045a02b405880d38a9a42c201cc039209e021600880d305a900e60068011020202140838fe1047a08dc09990b30002081c15880388267003404281071fc20afc11b8001046a3102080c00d010a041c59581911b2e00449fe8ae6810b3f84069800d002201dc2868123025636ac0988f2d1dd63e8406c8183010a04cc1a181010a9642c2080d0951d12429c7428101028617b2099cf51278a01147e288ad0dce2e9498140d381a636ac74440d384c201dc091812b02623cb47758d091f4101de006801101a61a9499986c30db21b746d58075252a003400880d326661a9436186d90dba01d47f088e1215e0b544ed8077209d01d603a821e81a7034c152800102aa04cc7f0415581a60f6c0a9c0a5083904ce09980cd046e413a099c0d324de017a069d09d215e0fac1f1909511aa0044859909519b2413c3218607216a05942d18237000208d41d2862901a5049e01680d481cf0044410805e81ab53141298a1a813b004418e94c5268101f604a8a5500222b9403e8b1a80d30b34034409594aa0034008869115ca2c5c70d8b1d04ce2c7c8948ad1012a) (ReplayFast.packedGroup 6 0x2d40e081150295014e7a18e9f1e0a41ac0298167068e061c24b81a68133073c1f385530131058612586e924f2089a04cc3270052007c0ed8a5b048e043458d819702c202647708347024502660cb80b701fa30bc73c92b50131058679d8e391d5653ec21e8c6e8297052c7578e3d1e860584791414b80a6068c7fd8ed71cd6052c80c41a3832e0a8c0d18e9f1e0a365424981d283470a8c0cb83e108e207040d181d305523aa411b8ee48403073c1f38fb31f1e3e1c15482371efd07be06180cd019e04dc7528e7b068e06442628122826f033c02a801f02ce04dc0ed90fb245a0f0c02b818683b70d7c2638b1a826f00cc0b38197019a033c0f28137087a53ec0bf8c2f01b2076c91783930ec60264832417f9e9a3d041f18f3c826f065c1a88c6f1e9a3c8426283470321034e069813702fe3eac1f38fac82ff0d4463785531e6904de77a83e71de1034e74683e71d21019e05080a302fe035406180cd019e032c052802d026e04a4033816d27320f54090823501a607041af8294838343ac77f90e520ce3edc74b816180ae052e2388167030d048609090cb21aa0f848634121838243241f190c480cf007c09b812101aa00a409480670142028c0bf80c3019e032c052802d004a0f5c32086071b12052c83b824b1caa09eca7d927908e616b419b843303e609cc0b081c100aa43248fd90c48383073c1f390c282c3437c81a84ce8297028c05280a102fe15341829137046a0a842629100826f007c03380cf01960294050802d005204cc1ea811b036a04dc086827b0a9a0cea033c0d50186033406786d90dba071c0e482710026052c15890ef0d9a1e3c25080668297033c06a81c90026033406180a1014605fc303823302960aa48fc831b26a9052e00f8025005236240e386d90b5a2f0c10283311d7a058206ac2010186033c06580a50142028c01681210492035419083d70c8208cc1f2939929f6344c30e814b20ee1534137414b8492052c052802d0db6070423381ef26d612a413740d58642007c124802d004a0354a6280c3019e032c05280a101460f5c1f2939929f6344c30e82b701121b74374832b20ee119c2a6841b051e025c00a428f967a0c2442e4201819e032c05280a1014600b401481f103da075409d83d50a9a1b6436e867907ca046c9cc8201051e0cea137c26f2036097219dd1df00e60c1219cc6910eea21bc06486ee866f227c43f83e7173d0cae3478691006d0ca637481cd00c50c8e257824a864306d40128029003e162c05280a3005a0f5431f85d08637099426282348633029475d430d80fa26ca184c7d326362cfa183c1c719662bec2b7430583120a6c3888b2681a708d406b8262814f034c0534011802228aa05dc01101750c0e00885ba80e30044038414b8022052a180c011141905be008816e85b3004416c42078022081a17fc01106090a860088abc84d70044150400d84d60032044c0890019078e00881e285f300441834107820e0032089c11300190bde0088a0881ff03fc00642f388b60032178c01122190bbe494800c85db0ddc00642e386e20032132c26500190b8619f800c85bb00443d5409b8136003216dc01124910b5e470800c85ab004450742d39b0e00320acc01102b10b4600890268593004492a42c3802211ba15bc0111abd0ac6999800c855f3d5400642ad80224bda152cf4b001902a600880a8853b00442cb429b8022241214ac01114390a3e0089340850b0044567427b9c6a003213bcfc9001909d63f8800c84e700448cf42679cee0032131c01115b109760088ada84b300444f2425780224f5a12ac0112721093600891208497452400640278022009a124c011104108f64d7800c84732e8c006423580222b42116c01114d5089e00887da844351140064217994a0032109cd4b00190836008943a8413349400641fb9be600320fcd27b001907c6363800c83db1d0400641eb8a1e00320ecc50d001907568ba800c83931aec00641c78dee00320e0c6b5001906fe359800c836b1a9400641b1802225f20d3c0111341067e0088af08333004457141938022232a0c8c01115c9062e0088b828313004419d418380220b6a0bfc011067105ce0088a7082db17f400641658c0200320afc01115dd057600889e682b70044527415580222bb20a9c01105a90546301800c82871af4006413f8d82003209dc6c5001904ce361800c8247004457541118d72003206ec011159502f60088c88814f003402a80a70c060444989800d017a3c1c08880a700261adc6508029005a07bc6618f0a817b00340888055014e180c0218223001a015405384071e0611d405e925302220374130860103ca07cc76d8b8d0c723c3a05ec1231dc6044408c8ed5052e004c0978ec5017a015405384071e06015c0bf819502423ab2091c00d0022044402a80a70c024a2476a80dd04f609cc30191211e1e433c20393d700863c0c156928b0b722b6c77941119d9a0444771800d0022015405386010c0600648908215069e3c3a088c00d1d9a01540538601002609d411b8ed5080e104411a8f031dfa3b6c14a812f02423b1475680bd21da065426f81111e1d0376008800d00aa029c30182d51dc6087c7668011059a490a043c3250506063c0f4808723c5029e008800d1e1a037477180a71e16015492a90270a9a1fa425140dd8476)))) (q (q (ReplayFast.packedGroup 6 0x59c29f8063065204349778179a12e3bb426982350065059e93a86e90dca004c16c81170172446423d817b25de09b484b8639087e03520b0c1330ce619dc0298151044607cc0fa90cf03ee029405c841b00923a14155816103120a148454161814a0c7418b928b02720c9c5478b0881ab06241429170814b188423540a180ba014e08b8dab01aa001c0e381f10c0e187c02982e308e60a2c20e870101420294261805481ab035439288df0266075433a876d0c0d048620e8043001e088a08bc1b503da059409980d5024101ae08b912d02c201ac0da82b10266078490f406b822e0584896806b04623d9c9ee81b921da040c00f921f024e07540b880d321763f8c0b3908882e342947ef908502cf4e9410a826302a236aa069c0d9274a059c7ed821501a636aa0b3c62d04b9036684780d91e65058616482d12059045e896840d036a0ac409986d90dba045c120414b94c2386c1a741378aa63e6c2698ebe824306d40f681650266039e0e3800681cb0f9c1f1801323a2412206cc4df052902de05b807503aa04ec36d8677009212247e880d88183000400380b700ea03041fd80250b720366595845f09da403a060c0c10c9240a4824861125921f4423240c1887e192482440b9817249cc8b78c87224e42a205cc075000e02dc01280b90026030423880e501ce000414b81211b06015c856804f090a03642a681a1035e3cca090c639217d039e0738031057242fa073c0b7046503960098075000e02dc01286490171036603a8fa51f3e00c4242854b0e8a15347ad8f99035e3c5411984df1056000205cd04d20a612146c19273009e015c3a2854d00263e3482b9047035e0a9c0d08f1e80e718b41734025800e412c012801300e602de0b281ec80e745bc67690a5082a191c8514025a096001c3258649214642940b28638800f01d400384b300260fcc1f3800900e64c8c05c80252096154c05f82cd031501ce03a80070966004c1f9800907ce073c84890490b82192403940079b5601d400380e5016e0f9c06c8e570025039639383ac81b30f8c84b40b780ea412c0ed82cd01b5001e03a91d111aa004c05280cb1b060f9c39080250aa6076c0038ad514b647ac7ef4075816e06d40f681330db21b6c03a80d90666456400940d9816e07b40b281b50266035616880cd0e4a36ac16d407580ea033412a4075816e07b42e18001036a04cc36e86d902ca0ac48288075046e3f8a05bd0b71b0600c402b8183217602dc42440d382a20d3a05bcd830062060c66590d11a2a27e411640b5838e15ca04fc3c5213d02662508b3c80e742ec0e7909a80cf154c7d2405780623562022c18904920a7499d8357058605c40f1402d83aa099414a825d046a13b485d909f0b6642e2014c18904dd001e0228dab11aa237c00382b10b4602942a48055002600a42d088d5014a15246d580cb01420f246c78325063a01cc19d829b131204748fe8e58800f00b40ea813b0db219d407385a9043a075436e86d9051a04ec33a85a9040a19e415880a50a9200b4051822f0c86027c02a8bf1244a04e48fe911701ca3d8c9a4829f096e001c0d98330800f001c59581db222501560e385710ade1b9409780538196071c0f88133264610746bf4033832201f489489b2805b003c90140298052412c1f3905080530bdc0ed90b6804b3e8c1f38f9c801f035406680cf019600b40078319004a3f0c7de8f9107c63ed49cc85a3022a3e0411b8f88804b0c64067806701a6003c02a80530066007c05180a101963434014802d004a53140b082fb016a079409b816700ae43549168f4d0e1640e40f98d3f1fe23de44328d4880af014c067806701a6003c02a8167063200cc00f80d50142032c6868029005a0094a628161019a076c02b817f032a036464280b70e7e131462e405782ce004c0e4802d003e0094a628029273253ec2d181151b1210f45f7820306a2094c1678f2080a700b405283d5019e003c06180cb1cba019c17d80d300aa00a4050802d003e0094a6281611d4a076c6868e3b190a1cfc90a866b1c96035474e83e31d2a4e642d181151b12080c0f78d3f1d1d003e05080cb0186033c03380d31a1a00a4016801f004a53140b0831900a60264007805707ce154c0ed8e3914b62c6c0ca87351909034e01480a10196033c016801f004a53140b0810d0492091a029c0990052028406580cf00ce00b400f8025298a058402980570aa6076c1f381cf01aa030c090939929f6168c6c4843d022a4d4410181c917de034c75581671311034e0ca817d06a2034c69f8eb682433cec77c8195016d026602980cf01320924090409980a6015c01480a10196033c033802d003e0094a62816101aa030c06680b5014a028c9cc94fb0b4636240b6843d022a080c31e82530106043404c8ee520be39f4791816719ea34fc4328f6a8133026473182371cd5026604c86491fe9026613484a10601015e06a80cd019600b402b8fbf1f260f847db93990b4604547c182371f15015e01681cf07ce3ecc7c793990b463dfc08a82371f0d014e06580d5019a014c02b81cf07ce3ecc08a820080af035406180cd019602d40168fbf1f263c5c72f805707c211c414c819d1f6e05e49cc94fb0b461c6421e8d2b1f05014e06680c30052028406580cf00ce00b400f8025298a05841938247021a035404c805307c2) (ReplayFast.packedGroup 6 0x54c014905123f20bdc10381b9013d00a6009802300520f9c0e7802d2122318402a402d83e2008c03f90f5022a0002014cfe307ce073c7ef91d51fb9008e01181f102a200a2011c0230006054c01481510226075409d80b90db219d491d841b0232000431c818d040e414c05b90568053000c10f815300520b548f78fd68053000c0a98e37040e3f5c10889de8047000c0a981b900460f748e984071d8d008e244802302a2075409d86d90cea39842d340238006087c8f78fe4800b18a40a5400380a6045c035800305920b4412680cd05ba4d8c00280230052009450d867905d604cc09d82db02a24c4a014c0050006033402982d1022e497420381e703aa012c16d40258002009412e818d02a238dc13140259e5235bc84280f12111008e0028003019a0b4416482dd022e093408e91fd023e046c0c28c17004609cc064908e800b000c066805305a20b249b182dd04ae045c126806b007e09fc1408005216e0094014811d023e47f408d8eed062a00ac1ee802d082a104484b84d3163608d47d7402d831a0974845402980060b24168825704fe0a0400280cd26c60b7408b824d00d600b466c8e61027600a433c8a1a805b014c001827d04ea000c13e8117049a0b24168825704fe0a040028fe500b642fa012c20904260242002c0310986071c16b8473271d000e029806b000a02a40168415082200940e381330ce619e433a8003042608e429d8621013605d48bd811f024a06942308279241e12141018c15098610bc0174003804a071c2a88053005a10540098411080e05440028261006a3c6414582870af24bac2b780cb12ae0124001811f01b1000e009805300d6000402789190f8e3a141ef80030fbd013e0358001022e094412e803904c608547b44049853a4ce2001c003065a066201ac1c7018600fc9cd8090804b014c0168415002610442038151006a013c05c80250836019c061803f0122012402e806f25de11ec25a406f80ea425c797843f00e10176029802d00ce00fc02780c30122012419284150822045c08e811f14621b6c23d805d0265019e029802d02a2013c20380b9083600d403a841500261044002828b00f204748fe811f030a12d460b92ef00ce01ba03cc0b908363a1401281170c7201d42cf807189be2fa470d8a8a809f014c0168411082a0014027828b0149013e029802d0c4201d420a8411080e00140358001022e00fc027807904f2022c038809d014203e459e40a181e64e14595409da5de040403184610a9610bca6d407180ea0624038408b822e18e203cc62100ea045c144831d0c72062408b807181a605c2027c03500ea014c0168415002610440a8800500d6047408f91fd009e19e40df8071062e06249aa829b026e08d2038c6730c42045c13c81e900c6017697790970c724bbc33c91fd00ea01c40d6831300b901c6977867900ea089c02eceed01c6134c0798b1a809f188408b81330d9e1b6c90f846103fe373c027858f03a1013e03a80ed023606bc84b8eed09a62c6c0798b16806b01d4029802d082a104400280a9022e19dc33e86810d0a04cc36c86db0dba0a44061803f006a11847d482c500ba01c402780ef02f1013e03a8c99009e425c77684d3007501c6114810c80bb487c36e86d90d0a0944045825303c609ac0748c98806b001433b81330db21b74148803f0186487c342807500a600b420a80130822101c054806b022e0094048803504a2094c31c804920820b0c14e8867086a167c2a984df164d01268fe80c502ee326201ac02500ea062433b81330c72034c9aa811d01de047c1328ec9046900b6002806b1d8d00160298117000a075409d81f10db21b6c36e86770cf219d401a81e723a2033c8b381f304e201e498c8ea3094a01740248639031200b48454035800a075436e813b0cf219dc36d86d903e2010c02981170096398401a83ab044607cc138931908ae18e402e8189005a4824846405d83e6286c0e68101055500d608b800500963984009804300a6017403c81f304460e9c01a863900e100d60f881d50dba4be409d86770db6045c01a863925de0b2c85f4079827619e40ea86dd0db2045c03591190c7206345958071062e286c09c8abb029d01c6047802d0312362c92d404b83e201d409d867503aa1b64102811707ca169c31c90cf18ce42fc1a793a500f2403a002c04300a6045c0a88407082a104416c90cf27be088c0f9804b0db21b3c36d86dd038e06fc002827100ea030c03884611f524bcc25f84ad095209b40bc4071802601ac08b82610172024425f86390182426c21f90bf01aa00c424180708097010c0298151044607cc2088415080e0284025939b013a1b94374853b22310276029841500860284203841100964e6c2a881330ce619dc0a8822303e607d40f2801327be433c16c826103ee15e4975856f1e32029404e80b309860a4c0b082fb063a0c5c945848b0b9e3a143e383df0fc2494c96a90330c9240a20b0c1810431036684480d92109027616c80b1090a123404e8e8501a9012e099867300a6054411181f300264f7c86782d90bba0814130807502c202c4057829d013a046c02581f7014a02e4012841b1d0a0a1406cce83210608fc794404b853a01d408b92750c72059c01280d900960d3a0b3c45900c64bbc247416180ea014c0a8822303e64f7c867811702c2)) (q (ReplayFast.packedGroup 6 0x19cc13b40418436187c10b826706fa015c1da401197e60b4a001c0110be201040088003009617ac95587a5011e44d48a38b488097000c020804b009f43bc8dd404b836a00447af86d9047a025a001c003009e0042020c0110082012c027c5eb02bd012e020804b000705540da82ef03223d7c17086d90722048c11e84c50942000c06d404b8be20042020c0110be200440208691012e17ac0f5804b047a0bcc33c86750946097453685a913ee1b9c1078156809700442f580410d221b6436e804b0946097458f85a916922cac2bd84528097071c36c8f5f16762c740a0804a8083025c2f885eb03d6297452f8f5f0db20bca008c01102b60044018ca550d1e0b3402e401f85de06d4042401180d2019c01882ef036a004413181b704b90046034832700ce00c41778679038e0044054804126d2286c128801f009e07640048cf304ae0a2c05a404f83b206ac027849b08fe12248d8838f07c9013e0ec81c70166130c0ef8473096249b42bc401f84f608240a68147009d00460338031003e00240128093195a019c018801f02a60bbc34b81b5004a024c029912d0b9600440e580fd0671014e0a9805300d6025200fc1d90a76002401282390646017c036801f00fa014a036c31f1445007e29d815305de06d40ec8009004a08e4191805f003e08c4029806b81fa3b6476882371dcd014e167805280d31a4401882ef0d2e496a033c03103b2071c0fd82af0dca0002032d3a510d500c6033803102a647bc00e8fd88063019c0248145006220fc15f8fcb00c9002e0058a5a80cf0514018806701560196032876b0e2a01a40358169162501ae31484a680d3067c2ce819880cf05140418067033e007402d40678312054c0a282cd00b62a34830403180620cac032c123059a016c59f4031806200ea031ce1b02a900c6031832b006205044c2403181fa00c406d84ed04bd00c601882cd00b62cb2031c32b00c60afc1638a61239e1dd424884a1093a1e9c413886f03d60bfca07806700ca1a6c54540678c5215fc8a68a69072209141f2921f077a0bcc9a68b2a80cb0b340b9406386560176530805b8c5220fa02bc1b5084501562f8817280a725ac0ac404f88fe130a025ce1b16510126314819b168900fe0e38040806f01449d6400198b2000201ac1f9000100960948000804704d4000402183920002009c1430001004603e8968801f00dc0858060801304bc0004007806e386c0304003a3724e22000c00103d6003c0018009000e000400882a50b0a05b401081050db2169c05882b91a460882008c011004612cc00980bf1619008e99e80008023054c10f89db00223f5a010c10723b2041200ec2c702dd003e00480070046000425080130966058c0988dab0256474401a400b893a294a001c001000e00240f5812b026236ac2e48003019a033c009800b0582477c321801309420a6c8b8400b817e128458640039b56061446a805f00420f6400580ad015e4a142368147029200d400984331d0a000a005c05f147a008400e88d5083a36ac2e48185001e0094058803500160c94145818e8017096c0054035a2f24f12005c4b3002602fc0058034804b0f640c2806d016612ec0098f51004a063c192831f017e00d400582b300070a1400140358942287a012c6e508f60a2c04484b8801f0b440a9936308c6021a004c0010256003c0038023012e009401a80090026128401f928d1dd100fe000844d1dd900d60da82a50b0a05b436c86cf03fa3bba012c00f0046025c000802502da0bf2012c0f7000e008c04b80090026128452d8b1b01fa2622004c007001e008c01282ad05e24a1425992310c3a36ac004915923a2033c3808b510dd203d403185ad003a0a748d8868326aa0c4c18140318376113a007c023001e000430383f505f900b652f80fd1319009611982310146480a011c1eb0001003e00081eb0002001c0078111004a296c011841905f900960038025083200b2012c00109d6018406f825e801f06d4003800109d604fc2ee8165001e0094016825f00c100b60168b1b0322006e250801a805b0854014c0d7231900960b2800109d6296c01b802301ae136c3f6938a801f001c0da813f02ca003c52d80370046035c2ee800109d63532011c97702e601a4555400f81be00040038215001e004c06887011fc9003e00084eb0942038458d400783b20002001d08307c24212000c007000207c40a8800f21de1774248800325b50006003800f082a0002001c029022e003c24880030c5a081c6b88e108003001c08b800f03aa04ec36e8679005a0ef40118001006211fc0808cbd00ae2efc0d78024806300a408b800300ca081c8294023804601d401684df022e08cc08180311e5d00b609d867903aa1b7436c8117000600b41038035046608c47b381b91c3e00c47a990cd0176428a01ac02d000200d411d90a2806b045c0f3800e805b00a408b802d001d008e0148117001e000c59582f720aa008c016c1e72095008e01481170b6e16cc00090ed20ad001e0148023000d00a600181528047008c0018153022e00a40168035078a081a01ac00305ed00b607290508053003c08b92312141008e00785670abe0bb2007c003001e06d40f681650266054c073400f8046000c0078153000d003e01180030052107496f91d31756010c007802e8053008c0f886070006) (q (ReplayFast.packedGroup 6 0x5b4005815f0002001c004800302da1a4400580811621000600482cd001e000c0b680130016187429d801102a6043c1838019001a09740c4800080330044004800302da002c1868007005a0cbc4fb4001801e000c009905f20b60f8c00090588023003c0038009000605b4005803f04ba4aaca6887a6801f0024001816d0026002c008825d0312006c59e80190942003a00dc009000605b4005801a80230024001816d0016004400dc1db16550046004800302da002c0088019859a057a008c0090006004c003800b003200441569285197a41e200cc009000605b400580988023000c0b68013007a41cc053815305a20b2407e861f0032444c65f847b1319003e82f82ad21a9002600d801100061774004800f000e005c3488081003a001c34880030bba27d40249296803b005c16680f7000e1a448eb805b17f1006e00880030bba003c00380170d220b34040832f003a1a4402d8bf900360c3c5b7401d8d22016c523400f801e00ea00ac01505e5000600a80008037005415a4019802a082a007c01900c2003c003898b161e01ec0e1400f801e262c007806100360d7c594401b801e01841aa8006801f005400d80030026005c003800920ee124400782150006177406b859a8037000c2ee8007002e0854014801b1635006606b8007042a26fa005c00b003a005a005c015001600640558005003e471401a8334803f001400e800b003202ac0cc81910a7a11ec02c81228033004400c801d02a90066003801f003a0644002801906aa064200fc1b1003b000c2ee8073000d00661af80da801718b40038019003a002c2ee82e6803b001c0088691253627d200cc62d000e1a4400b800b0bba4a5c0ae40178022055200ac0210005004670d800780061774018815a800b05440054003800a000c00580070022386c5a140118d2217ac2538062800b000c00580048007007c001800b043e001c1028011017a1ac450d82df25fd00460058007002a386c166804900222a8c99740158016018c0034011864e002c0da8003043e007c008823d0db2005401b830b143500567ae821f049e010c093401180460482005c01f0d96002c0038003002e00448e9801d00320c9c00a81eb05a5006696f91d3175616140da8205003203ec10b81bd072208ac0968625004a4aac9978f370f4d00960c8812308aa036a00bc017000e1a44013815f247a00944fb4027802e001c3488a42802f001c3488327002e009c015929b02b900ae0c9800b0246064400f80070006081410d92a90362031c0158587235e13140754027802e18b42f582e7000d005e193801f000e1a44001820502be2c7c166802513ee0cbc8a092ff005a091400b4025800e007c3488003040a0c745a48775069a4bfc43787d303b9007e00386910006081400f86cd1d7a1ebc95580dc80331a4436c877510de006416981eb01fd007e0058007053608d400f825909ca0504569401f8016001c70d82630536007c348800301560a1424e804104ba17ac73f401f800e1a4400182052312071200cc08f0de5002e0038003040a0bbc34b800b003214f400f801908e614f400582ef0cf20094193936902721c3401d402585de06d400c853d0066001c3488003040a51e4174401980160bbc34b8673038e001c3488003040a0094013831d1c560064193925a804f0bbc34b801f803e009a012c2ef0ce6071c0fb81d7064a00940c74027838a1e1489a86f2803f08d400f92a904e5007e17781b504ba18b411a8673038e012c13d828304c612443e282848017000c102800b000e007c0e2878f27c9007e005818900060bbc0da804325ce4b7c0a993dd03b2071c29e827b03ae082488a801f093218e415e8225096249b200fc0030412075c29e82ef0086087c33a81d9038e04f40d5802503ae09ec29e81d9038e40dc8cd82e4801707640e380030016007c29e81d7009a011c0a7401f80060bbc0da8327000e081401d801f05ea0be4894802c803f1a5c0da87850f0e44d43d386f1228e4aac106400b80060bbc8e9804325ce087c33a81d9038e4a2c37386e90002169a003c003000e296c0ec800b064e295401c868f004e006617786750cf2087c50d81f3006e459a005c007003e296a003c145156a0194003800314aa00e4347800b005e07ac00c402f8006001c01c8a550d1e009e013801100ed009e193801514be4a6c4e740158b0a03fc36c86dd01f606f4973831080170c9c04b85eb03d6100c52f80ff0b0a2fcc36c86dd037a0104973928a800f001c2f88a5c800f00542a8800b000e062401c8027005e12840f590dd0aa63ec2017c0070072009c00ad0ef0029009e0278054800f43bc00380970033128400ad1cf14c1001e001821f063a188486793df1eba15440f58007006e0144945822304da531412480bd053a06a4922804504e20aec22e8bfb20f6154c00c40078006087c18e90cf000e009c0468ce90922014a003c1eb0006087c86793df1eba001c7b1802f00ae12441f280090086088c63381270c72005476480bd1e8d015e87793a509464b6a029c2bf21de4e9475a402f80064f7c0f586cb219e3d7401781b50486100460c402f85e61b6c0da821f063a1b2c86793df1eba0d941278243233a073425640118006187c10b826706fa00440204027a33a010c013802f17aa04243b4844904920a7499d404b85de) (ReplayFast.packedGroup 0 0x118003002e001c005816b0002000c00a8b4280070014000c0090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34460 : (runProg 6 (evenMask 217) (s34460,get4 s34460 0) p34460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h46 h47 h54 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R Z7590 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),Z5227,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u68 Z1851 68),(R Z5748 u117 117),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2700,Z6688,Z2700,Z2700⟩⟩,⟨⟨Z287,Z4067,Z7732,Z287⟩,⟨Z1118,(R Z5357 u90 90),Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z6081,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),Z6991,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4405 u117 117),(R Z7827 u47 47),(R Z461 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5449 u27 27) u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2264 u12 12),Z6308,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3318,Z7150,Z3318,Z3318⟩⟩,⟨⟨Z693,(R (R Z4955 u27 27) u91 91),Z693,Z693⟩,⟨(R u65 Z1694 65),Z5600,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6518,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,Z7406,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3782,Z7626,(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z5262,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,(R (R Z5779 u106 106) u117 117),Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z6889,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4197,(R (R Z7751 u28 28) u47 47),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R (R Z5377 u90 90) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2047 56),Z6152,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7024 u47 47),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z4499 u117 117),(R Z7850 u47 47),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2323,Z6342,Z2323,Z2323⟩,⟨Z3378,Z7243,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z736 71),Z4984,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1735,Z5627,Z1735,Z1735⟩,⟨Z2598,(R (R Z6560 u28 28) u47 47),Z2598,Z2598⟩,⟨Z3611,(R Z7448 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,Z7683,(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),Z5293,(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z1928,(R Z5819 u117 117),Z1928,Z1928⟩,⟨(R (R Z2876 u120 120) u127 127),Z6920,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4307 u90 90),(R Z7768 u28 28),(R u7 Z344 7)⟩,⟨(R u20 Z1187 20),(R Z5403 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2086 57),Z6202,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3119,Z7073,Z3119,Z3119⟩⟩,⟨⟨Z621,(R Z4591 u107 107),Z621,Z621⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5492 u27 27) u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2429,Z6408,Z2429,Z2429⟩,⟨Z3425,Z7273,Z3425,Z3425⟩⟩,⟨⟨(R Z781 u12 12),(R Z5027 u107 107),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1767,(R Z5670 u106 106),Z1767,Z1767⟩,⟨Z2645,Z6602,Z2645,Z2645⟩,⟨Z3645,Z7472,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z3875,Z7703,Z194⟩,⟨Z1076,(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),Z1076,Z1076⟩,⟨Z1971,Z5906,Z1971,Z1971⟩,⟨(R u57 Z2945 57),(R Z6949 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z410,(R (R Z4352 u27 27) u91 91),Z7796,Z410⟩,⟨(R u57 Z1242 57),(R (R Z5431 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,(R Z6256 u28 28),Z2204,Z2204⟩,⟨(R u126 Z3205 126),Z7121,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z653,Z4704,Z653,Z653⟩,⟨Z1650,(R Z5545 u106 106),Z1650,Z1650⟩,⟨Z2484,Z6468,Z2484,Z2484⟩,⟨Z3470,Z7302,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5204 u90 90) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1819,(R Z5712 u106 106),Z1819,Z1819⟩,⟨Z2668,Z6648,Z2668,Z2668⟩,⟨Z3690,(R Z7526 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R (R Z7594 u28 28) u47 47),(R u1 Z7 1)⟩,⟨(R u20 Z868 20),(R Z5238 u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1855,(R (R Z5756 u106 106) u107 107),Z1855,Z1855⟩,⟨(R Z2716 u84 84),Z6698,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z291,(R Z4087 u107 107),(R Z7737 u28 28),Z291⟩,⟨Z1124,(R (R Z5363 u90 90) u106 106),Z1124,Z1124⟩,⟨(R u71 Z2021 71),Z6100,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2965,(R Z6996 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z467 76),Z4427,(R Z7831 u47 47),(R u76 Z467 76)⟩,⟨Z1484,(R (R (R Z5455 u27 27) u91 91) u107 107),Z1484,Z1484⟩,⟨Z2285,Z6320,Z2285,Z2285⟩,⟨Z3323,Z7163,Z3323,Z3323⟩⟩,⟨⟨Z701,(R (R Z4959 u27 27) u91 91),Z701,Z701⟩,⟨(R u65 Z1701 65),(R Z5604 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6532,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z7418,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R Z7633 u28 28),(R u65 Z31 65)⟩,⟨Z917,(R Z5269 u106 106),Z917,Z917⟩,⟨Z1894,(R Z5790 u107 107),Z1894,Z1894⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6893,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4245,(R (R Z7756 u28 28) u47 47),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5383 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,Z6164,Z2061,Z2061⟩,⟨Z3071,Z7039,Z3071,Z3071⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z4532,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u63 Z1557 63),(R (R (R Z5475 u27 27) u91 91) u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2339,(R Z6362 u28 28),Z2339,Z2339⟩,⟨Z3385,(R Z7248 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),(R Z4992 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z5643 u117 117),Z1744,Z1744⟩,⟨Z2608,Z6572,Z2608,Z2608⟩,⟨Z3616,(R Z7452 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R Z7689 u28 28),(R u65 Z67 65)⟩,⟨Z1044,Z5301,Z1044,Z1044⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5833 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u56 Z2888 56),Z6926,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4319 u27 27) u91 91),Z7777,(R u71 Z364 71)⟩,⟨(R u56 Z1197 56),(R (R Z5413 u90 90) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2099 57),Z6213,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7079 u47 47),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z629,Z4623,Z629,Z629⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5499 u27 27) u91 91) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6416,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3441,Z7278,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z785 76),Z5045,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1787,Z5680,Z1787,Z1787⟩,⟨Z2649,(R Z6618 u47 47),Z2649,Z2649⟩,⟨Z3653,Z7484,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,Z7713,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5341 u90 90),Z1088,Z1088⟩,⟨Z1975,Z6030,Z1975,Z1975⟩,⟨(R u121 Z2949 121),Z6965,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4363 u27 27) u91 91),Z7803,(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),(R (R Z5435 u27 27) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2215 u47 47),Z6272,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u126 Z3209 126),(R Z7130 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4927 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1655,(R Z5557 u107 107),Z1655,Z1655⟩,⟨Z2490,(R Z6484 u47 47),Z2490,Z2490⟩,⟨Z3500,Z7342,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5210 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,(R Z5719 u107 107),Z1824,Z1824⟩,⟨(R u56 Z2672 56),Z6660,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3707,(R Z7530 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,Z7600,(R u1 Z14 1)⟩,⟨(R u20 Z877 20),Z5242,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u68 Z1860 68),(R Z5763 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2735,(R Z6708 u47 47),Z2735,Z2735⟩⟩,⟨⟨Z295,Z4100,(R Z7741 u28 28),Z295⟩,⟨Z1128,(R Z5367 u90 90),Z1128,Z1128⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7005,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4443,(R Z7840 u47 47),(R (R Z514 u12 12) u27 27)⟩,⟨Z1495,(R (R Z5459 u27 27) u91 91),Z1495,Z1495⟩,⟨(R (R Z2289 u106 106) u107 107),Z6329,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3328,(R Z7171 u47 47),Z3328,Z3328⟩⟩,⟨⟨Z705,(R (R Z4964 u27 27) u91 91),Z705,Z705⟩,⟨Z1712,(R (R Z5613 u106 106) u117 117),Z1712,Z1712⟩,⟨Z2560,(R Z6538 u28 28),Z2560,Z2560⟩,⟨Z3589,Z7439,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3806,(R Z7650 u28 28),Z35⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5277 u107 107),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1908,(R Z5797 u107 107),Z1908,Z1908⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6897,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4263 u90 90),(R (R Z7760 u28 28) u47 47),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5391 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,Z6178,Z2074,Z2074⟩,⟨(R (R Z3097 u28 28) u64 64),Z7056,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),Z4548,(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u63 Z1569 63),(R (R Z5481 u27 27) u91 91),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2346,Z6382,Z2346,Z2346⟩,⟨Z3405,(R Z7255 u28 28),Z3405,Z3405⟩⟩,⟨⟨(R u71 Z751 71),(R Z5015 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,Z5658,Z1757,Z1757⟩,⟨Z2613,Z6586,Z2613,Z2613⟩,⟨Z3620,Z7459,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R Z7693 u28 28),(R u65 Z71 65)⟩,⟨Z1051,(R (R (R Z5315 u27 27) u90 90) u91 91),Z1051,Z1051⟩,⟨Z1953,Z5845,Z1953,Z1953⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6930,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4327 u27 27) u91 91),Z7781,(R u71 Z368 71)⟩,⟨Z1222,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1222,Z1222⟩,⟨Z2145,(R Z6224 u47 47),Z2145,Z2145⟩,⟨(R u126 Z3197 126),Z7093,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z637,(R Z4635 u117 117),Z637,Z637⟩,⟨Z1637,Z5516,Z1637,Z1637⟩,⟨Z2454,Z6434,Z2454,Z2454⟩,⟨Z3447,Z7285,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z791 76),(R Z5195 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1791,Z5693,Z1791,Z1791⟩,⟨Z2660,Z6633,Z2660,Z2660⟩,⟨Z3668,(R Z7502 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,Z7722,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5346 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z6046,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),(R Z6979 u47 47),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4375,(R Z7812 u47 47),(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5439 u27 27) u91 91) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2245,Z6286,Z2245,Z2245⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7138,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z680,(R (R (R Z4937 u27 27) u90 90) u91 91),Z680,Z680⟩,⟨Z1659,Z5575,Z1659,Z1659⟩,⟨Z2502,(R Z6493 u28 28),Z2502,Z2502⟩,⟨Z3509,Z7378,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5214 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,Z5730,Z1832,Z1832⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6668,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3713,Z7557,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,Z7614,(R u1 Z18 1)⟩,⟨Z897,(R Z5248 u106 106),Z897,Z897⟩,⟨Z1865,(R (R Z5770 u106 106) u117 117),Z1865,Z1865⟩,⟨(R (R Z2743 u54 54) u61 61),Z6885,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4116,(R Z7746 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,Z6136,Z2041,Z2041⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7014,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z519 u27 27),Z4469,(R Z7846 u47 47),(R Z519 u27 27)⟩,⟨Z1499,(R (R (R Z5465 u27 27) u91 91) u106 106),Z1499,Z1499⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6336,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3372,Z7200,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),(R Z4975 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,(R Z5619 u107 107),Z1724,Z1724⟩,⟨(R Z2585 u54 54),(R Z6550 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3595,(R Z7444 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,Z7678,(R u1 Z43 1)⟩,⟨(R u20 Z974 20),Z5287,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1922 u117 117),(R Z5805 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6910,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4279 u90 90) u107 107),(R Z7764 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5397 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),Z6192,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3114,Z7063,Z3114,Z3114⟩⟩,⟨⟨Z599,(R Z4559 u106 106),Z599,Z599⟩,⟨(R Z1600 u91 91),(R (R Z5486 u27 27) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 Z2384 126),(R Z6392 u47 47),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3417,Z7263,Z3417,Z3417⟩⟩,⟨⟨Z773,(R Z5022 u107 107),Z773,Z773⟩,⟨(R Z1763 u106 106),(R Z5664 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2632,Z6593,Z2632,Z2632⟩,⟨Z3637,(R Z7465 u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3866,Z7697,(R u76 (R u68 Z178 68) 76)⟩,⟨(R Z1072 u117 117),(R (R (R Z5319 u27 27) u90 90) u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1959,(R Z5858 u117 117),Z1959,Z1959⟩,⟨(R u57 Z2936 57),Z6937,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4340 u27 27) u91 91),Z7789,(R u1 Z389 1)⟩,⟨(R Z1232 u120 120),(R (R Z5425 u27 27) u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2161 u46 46),Z6240,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3201 126),Z7105,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z649,(R Z4680 u117 117),Z649,Z649⟩,⟨Z1641,(R Z5538 u117 117),Z1641,Z1641⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6448,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3455,Z7295,Z3455,Z3455⟩⟩,⟨⟨Z798,(R Z5200 u90 90),Z798,Z798⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5703 u117 117),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2664,(R Z6641 u47 47),Z2664,Z2664⟩,⟨Z3674,Z7520,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z267,Z3898,(R Z7727 u47 47),Z267⟩,⟨Z1110,(R (R Z5353 u90 90) u106 106),Z1110,Z1110⟩,⟨(R u7 Z1996 7),(R Z6064 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6985,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z446,Z4391,Z7822,Z446⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5445 u27 27) u91 91) u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2253,Z6296,Z2253,Z2253⟩,⟨(R u126 Z3303 126),Z7145,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z686,(R Z4950 u90 90),Z686,Z686⟩,⟨(R u1 Z1672 1),(R Z5589 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2506,Z6502,Z2506,Z2506⟩,⟨Z3524,Z7388,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1846,(R Z5739 u117 117),Z1846,Z1846⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6678 u47 47),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3725,(R Z7578 u28 28),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z7591 u28 28),(R u1 Z4 1)⟩,⟨Z859,(R Z5231 u117 117),Z859,Z859⟩,⟨Z1852,(R (R Z5753 u106 106) u107 107),Z1852,Z1852⟩,⟨Z2706,(R Z6690 u47 47),Z2706,Z2706⟩⟩,⟨⟨Z288,Z4075,(R Z7733 u28 28),Z288⟩,⟨Z1119,(R Z5358 u90 90),Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z6084,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R Z6992 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4407 u117 117),Z7828,(R Z462 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5450 u27 27) u91 91) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2266 u12 12),(R Z6310 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3319,Z7153,Z3319,Z3319⟩⟩,⟨⟨Z695,(R (R (R Z4956 u27 27) u91 91) u106 106),Z695,Z695⟩,⟨(R u65 Z1695 65),Z5601,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2525 57),(R Z6524 u47 47),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3534,Z7407,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R Z7627 u47 47),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5263,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1885,(R Z5781 u106 106),Z1885,Z1885⟩,⟨(R (R Z2821 u117 117) u120 120),Z6890,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4200,(R Z7752 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,Z6154,Z2052,Z2052⟩,⟨(R u57 Z3032 57),Z7025,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z4519 u107 107),Z7851,(R u76 (R u68 Z581 68) 76)⟩,⟨(R u126 Z1542 126),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2332,Z6348,Z2332,Z2332⟩,⟨Z3380,Z7244,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z739 71),(R Z4987 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1736,(R Z5628 u117 117),Z1736,Z1736⟩,⟨Z2602,(R Z6562 u28 28),Z2602,Z2602⟩,⟨Z3613,(R Z7449 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3831,Z7684,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5294 u117 117),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1931,(R Z5824 u117 117),Z1931,Z1931⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6922 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4308 u90 90),Z7769,(R u71 (R u68 Z361 68) 71)⟩,⟨(R u56 Z1191 56),(R (R Z5404 u90 90) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2089 57),Z6206,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3120,Z7075,Z3120,Z3120⟩⟩,⟨⟨Z623,(R Z4595 u107 107),Z623,Z623⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5494 u27 27) u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2431,(R Z6409 u28 28),Z2431,Z2431⟩,⟨Z3427,Z7274,Z3427,Z3427⟩⟩,⟨⟨Z782,Z5036,Z782,Z782⟩,⟨Z1770,(R Z5673 u107 107),Z1770,Z1770⟩,⟨Z2646,Z6608,Z2646,Z2646⟩,⟨Z3647,Z7479,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,Z7704,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R (R (R Z5325 u27 27) u90 90) u91 91),Z1077,Z1077⟩,⟨Z1972,Z5910,Z1972,Z1972⟩,⟨(R u57 Z2946 57),Z6955,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4353 u27 27) u91 91) u117 117),Z7798,(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),(R (R Z5432 u27 27) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2209,Z6260,Z2209,Z2209⟩,⟨(R u126 Z3206 126),Z7123,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z654,(R Z4715 u117 117),Z654,Z654⟩,⟨Z1651,(R (R Z5547 u106 106) u117 117),Z1651,Z1651⟩,⟨Z2485,Z6472,Z2485,Z2485⟩,⟨Z3471,Z7303,Z3471,Z3471⟩⟩,⟨⟨Z808,(R Z5206 u90 90),Z808,Z808⟩,⟨Z1820,(R (R Z5713 u106 106) u117 117),Z1820,Z1820⟩,⟨Z2669,Z6652,Z2669,Z2669⟩,⟨Z3691,(R Z7527 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R Z7595 u28 28),(R u1 Z9 1)⟩,⟨Z869,Z5239,Z869,Z869⟩,⟨(R u68 Z1857 68),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6702 u47 47),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z292,Z4091,(R (R Z7738 u28 28) u47 47),Z292⟩,⟨Z1125,(R (R Z5364 u90 90) u107 107),Z1125,Z1125⟩,⟨(R u71 Z2022 71),Z6108,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6999 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4431 u106 106),Z7832,(R u76 Z477 76)⟩,⟨Z1485,(R (R Z5456 u27 27) u91 91),Z1485,Z1485⟩,⟨(R u76 Z2286 76),Z6322,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3325,(R Z7164 u47 47),Z3325,Z3325⟩⟩,⟨⟨Z702,(R (R Z4960 u27 27) u91 91),Z702,Z702⟩,⟨(R u65 Z1703 65),Z5606,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6533 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z7419,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z7634,(R u65 Z32 65)⟩,⟨(R Z943 u27 27),(R Z5270 u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1897,(R (R Z5792 u107 107) u117 117),Z1897,Z1897⟩,⟨(R u56 Z2829 56),Z6894,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4255 u27 27) u90 90) u91 91),(R Z7757 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R (R Z5384 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,Z6168,Z2067,Z2067⟩,⟨(R Z3092 u64 64),Z7046,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z4536,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u63 Z1562 63),(R (R (R Z5476 u27 27) u91 91) u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2342,Z6368,Z2342,Z2342⟩,⟨Z3386,(R Z7249 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),Z5000,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,(R Z5648 u117 117),Z1750,Z1750⟩,⟨Z2610,Z6576,Z2610,Z2610⟩,⟨Z3617,Z7454,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R Z7690 u28 28),(R u65 Z68 65)⟩,⟨Z1046,(R Z5308 u117 117),Z1046,Z1046⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5839 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u56 Z2897 56),Z6927,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4320 u27 27) u91 91),Z7778,(R u71 (R u68 Z365 68) 71)⟩,⟨(R u20 Z1199 20),(R (R Z5418 u27 27) u91 91),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2126 121),Z6214,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7088,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z631,Z4627,Z631,Z631⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5501 u27 27) u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),Z6424,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3443,Z7281,Z3443,Z3443⟩⟩,⟨⟨Z787,(R Z5047 u117 117),Z787,Z787⟩,⟨Z1788,(R Z5683 u117 117),Z1788,Z1788⟩,⟨Z2651,(R Z6620 u47 47),Z2651,Z2651⟩,⟨Z3661,(R Z7486 u47 47),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,Z7714,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5342 u90 90) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1976,Z6032,Z1976,Z1976⟩,⟨(R u121 Z2950 121),Z6967,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4364 u27 27) u91 91),Z7808,(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R Z5436 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6273,Z2242,Z2242⟩,⟨(R u126 Z3210 126),(R Z7132 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4931,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1656,(R Z5562 u117 117),Z1656,Z1656⟩,⟨Z2495,Z6486,Z2495,Z2495⟩,⟨Z3501,Z7349,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5211 u27 27) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,(R Z5723 u107 107),Z1826,Z1826⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6661 u47 47),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3708,Z7534,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,Z7603,(R u1 Z15 1)⟩,⟨(R u20 Z878 20),(R Z5243 u117 117),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u68 Z1862 68),(R (R Z5764 u106 106) u117 117),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2738,Z6710,Z2738,Z2738⟩⟩,⟨⟨Z296,Z4104,(R Z7742 u28 28),Z296⟩,⟨Z1129,(R Z5368 u90 90),Z1129,Z1129⟩,⟨Z2031,Z6126,Z2031,Z2031⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7008,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4447,(R Z7843 u47 47),(R Z515 u12 12)⟩,⟨Z1496,(R (R (R Z5460 u27 27) u91 91) u117 117),Z1496,Z1496⟩,⟨Z2295,Z6330,Z2295,Z2295⟩,⟨Z3333,Z7183,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),Z4966,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1713,(R Z5615 u106 106),Z1713,Z1713⟩,⟨Z2576,(R Z6542 u28 28),Z2576,Z2576⟩,⟨Z3591,Z7440,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3808,(R Z7651 u28 28),(R u1 Z40 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z5279 u107 107),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1919,(R (R Z5798 u107 107) u117 117),Z1919,Z1919⟩,⟨(R u63 Z2836 63),(R Z6898 u47 47),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4267 u90 90),(R Z7761 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1169 71),(R Z5392 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u120 120),Z6180,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3102,(R Z7058 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4553 u106 106) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1574 u27 27),(R (R Z5482 u27 27) u91 91),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2347,Z6384,Z2347,Z2347⟩,⟨Z3412,(R Z7256 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z754,(R Z5016 u106 106),Z754,Z754⟩,⟨(R Z1759 u106 106),(R Z5659 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2619,Z6588,Z2619,Z2619⟩,⟨Z3632,Z7461,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R (R Z7694 u28 28) u47 47),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R (R (R Z5316 u27 27) u90 90) u91 91),Z1054,Z1054⟩,⟨Z1954,(R Z5848 u117 117),Z1954,Z1954⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6931,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4332 u27 27) u91 91) u106 106),Z7783,(R u71 Z369 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5422 u27 27) u91 91) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2151,Z6226,Z2151,Z2151⟩,⟨(R u126 Z3198 126),(R Z7097 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z644,(R Z4659 u117 117),Z644,Z644⟩,⟨Z1638,(R Z5517 u117 117),Z1638,Z1638⟩,⟨Z2472,(R Z6438 u47 47),Z2472,Z2472⟩,⟨Z3451,Z7286,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z795 76),(R Z5196 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1797,Z5696,Z1797,Z1797⟩,⟨Z2661,Z6634,Z2661,Z2661⟩,⟨Z3670,(R Z7509 u47 47),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z247,Z3884,Z7723,Z247⟩,⟨Z1103,(R (R Z5348 u90 90) u117 117),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z6048,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z6980,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4379,Z7813,(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),(R (R Z5441 u27 27) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2247,Z6288,Z2247,Z2247⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7140,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z681,(R (R Z4942 u90 90) u106 106),Z681,Z681⟩,⟨(R u1 Z1663 1),(R Z5577 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2503,(R Z6494 u28 28),Z2503,Z2503⟩,⟨Z3512,Z7379,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5215 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,(R Z5734 u117 117),Z1835,Z1835⟩,⟨(R u20 Z2681 20),Z6672,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3718,(R Z7561 u47 47),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R Z7615 u47 47),(R u65 Z20 65)⟩,⟨Z909,(R Z5249 u107 107),Z909,Z909⟩,⟨Z1871,(R Z5772 u106 106),Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),Z6886,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4191 u90 90),(R Z7747 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z5374 u90 90) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2042 56),Z6142,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3020 57),Z7016,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z4473 u106 106),(R Z7847 u47 47),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u126 Z1530 126),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z6337 u47 47),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3373,(R Z7205 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),Z4977,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R Z5620 u107 107),Z1726,Z1726⟩,⟨(R Z2586 u54 54),(R Z6552 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3596,(R Z7445 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R Z7679 u47 47),(R u1 Z44 1)⟩,⟨(R u20 Z977 20),(R Z5288 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1923 u117 117),(R (R Z5807 u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6912,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4283 u90 90),(R Z7765 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z5398 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),(R Z6194 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3115,Z7064,Z3115,Z3115⟩⟩,⟨⟨Z609,(R Z4571 u106 106),Z609,Z609⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5488 u27 27) u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u126 Z2388 126),Z6394,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3420,Z7265,Z3420,Z3420⟩⟩,⟨⟨Z774,(R Z5023 u107 107),Z774,Z774⟩,⟨(R Z1764 u106 106),(R Z5665 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2634,Z6594,Z2634,Z2634⟩,⟨Z3641,Z7466,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3868,Z7698,(R u76 (R u68 Z182 68) 76)⟩,⟨(R Z1073 u117 117),(R (R (R Z5320 u27 27) u90 90) u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1960,(R Z5864 u117 117),Z1960,Z1960⟩,⟨(R u57 Z2939 57),Z6939,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4343 u27 27) u91 91),(R Z7791 u47 47),(R u1 Z392 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5426 u27 27) u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2162 u46 46),Z6244,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3202 126),Z7113,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z650,Z4688,Z650,Z650⟩,⟨Z1642,Z5540,Z1642,Z1642⟩,⟨(R (R Z2480 u46 46) u64 64),Z6452,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3456,(R Z7297 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z799,(R Z5201 u90 90),Z799,Z799⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z5708 u106 106) u107 107),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2665,(R Z6642 u47 47),Z2665,Z2665⟩,⟨Z3675,(R Z7522 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z268,(R Z4059 u90 90),Z7728,Z268⟩,⟨Z1113,(R (R Z5354 u90 90) u107 107),Z1113,Z1113⟩,⟨(R u71 Z2007 71),Z6068,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2958 121),Z6987,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z450,Z4399,Z7823,Z450⟩,⟨Z1447,(R (R Z5446 u27 27) u91 91),Z1447,Z1447⟩,⟨Z2254,Z6300,Z2254,Z2254⟩,⟨(R u126 Z3306 126),Z7146,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z687,(R (R Z4952 u27 27) u91 91),Z687,Z687⟩,⟨(R u1 Z1675 1),(R Z5594 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,Z6508,Z2507,Z2507⟩,⟨Z3525,(R Z7389 u47 47),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5220 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1847,Z5741,Z1847,Z1847⟩,⟨(R u20 Z2686 20),(R Z6680 u47 47),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3729,Z7584,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R Z7592 u28 28),(R u1 Z5 1)⟩,⟨Z864,Z5233,Z864,Z864⟩,⟨(R u68 Z1853 68),(R (R Z5754 u106 106) u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6692 u47 47),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z289,Z4079,(R Z7734 u28 28),Z289⟩,⟨Z1121,(R (R Z5359 u90 90) u117 117),Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R Z6092 u47 47),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z6993 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z463 u12 12),(R Z4408 u117 117),Z7829,(R Z463 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5452 u27 27) u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2267 u12 12),Z6316,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3320,Z7154,Z3320,Z3320⟩⟩,⟨⟨Z699,(R (R (R Z4957 u27 27) u91 91) u107 107),Z699,Z699⟩,⟨(R u65 Z1698 65),Z5602,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z6526,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z7413 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R Z7630 u47 47),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),Z5266,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1888,(R (R Z5784 u106 106) u117 117),Z1888,Z1888⟩,⟨Z2825,(R Z6891 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),Z4232,(R Z7753 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R (R Z5380 u90 90) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,(R Z6160 u47 47),Z2057,Z2057⟩,⟨(R u121 Z3046 121),Z7027,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z4523,(R Z7852 u47 47),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u126 Z1546 126),(R (R (R Z5473 u27 27) u91 91) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2334,Z6356,Z2334,Z2334⟩,⟨Z3382,Z7246,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),Z4989,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1738,Z5630,Z1738,Z1738⟩,⟨Z2605,(R Z6566 u28 28),Z2605,Z2605⟩,⟨Z3614,(R (R Z7450 u28 28) u47 47),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3832,(R Z7686 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z5296,Z1023,Z1023⟩,⟨Z1937,Z5826,Z1937,Z1937⟩,⟨(R u56 Z2884 56),Z6923,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4315 u27 27) u91 91),Z7771,(R u71 Z362 71)⟩,⟨(R u20 Z1193 20),(R Z5406 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2095 57),Z6208,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3121,Z7077,Z3121,Z3121⟩⟩,⟨⟨Z625,(R (R Z4607 u107 107) u117 117),Z625,Z625⟩,⟨Z1606,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1606,Z1606⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6410 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3428,(R Z7275 u47 47),Z3428,Z3428⟩⟩,⟨⟨(R Z783 u12 12),(R Z5038 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1773,(R (R Z5676 u107 107) u117 117),Z1773,Z1773⟩,⟨Z2647,Z6610,Z2647,Z2647⟩,⟨Z3649,Z7481,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,Z7707,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z5328 u90 90),Z1079,Z1079⟩,⟨Z1973,Z5930,Z1973,Z1973⟩,⟨(R u57 Z2947 57),Z6957,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4355 u27 27) u91 91) u117 117),Z7799,(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z5433 u27 27) u91 91) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2210 u47 47),Z6264,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 Z3207 126),Z7124,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z657,(R Z4921 u90 90),Z657,Z657⟩,⟨Z1653,(R Z5549 u106 106),Z1653,Z1653⟩,⟨Z2488,Z6476,Z2488,Z2488⟩,⟨Z3472,(R Z7322 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z811,(R (R Z5208 u27 27) u91 91),Z811,Z811⟩,⟨Z1821,(R Z5715 u106 106),Z1821,Z1821⟩,⟨(R u20 Z2670 20),Z6653,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3692,(R (R Z7528 u28 28) u47 47),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R Z7596 u28 28),(R u1 Z12 1)⟩,⟨Z873,Z5240,Z873,Z873⟩,⟨Z1858,(R (R Z5759 u106 106) u107 107),Z1858,Z1858⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6704 u47 47),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z293,Z4095,(R Z7739 u28 28),Z293⟩,⟨Z1126,(R Z5365 u90 90),Z1126,Z1126⟩,⟨(R u71 Z2023 71),Z6112,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7002,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4435 u107 107),Z7836,(R (R Z491 u90 90) u106 106)⟩,⟨Z1487,(R (R Z5457 u27 27) u91 91),Z1487,Z1487⟩,⟨(R u76 Z2287 76),Z6324,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3326,Z7165,Z3326,Z3326⟩⟩,⟨⟨Z703,(R (R Z4961 u27 27) u91 91),Z703,Z703⟩,⟨(R u65 Z1704 65),(R Z5610 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6534 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,(R Z7434 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,Z7641,(R u65 Z33 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5273 u106 106) u117 117),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1899,(R Z5794 u107 107),Z1899,Z1899⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6895,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4256 u27 27) u90 90) u91 91),(R Z7758 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z5388 u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,Z6174,Z2069,Z2069⟩,⟨(R (R Z3093 u28 28) u64 64),Z7048,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4539 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u63 Z1563 63),(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2344,Z6374,Z2344,Z2344⟩,⟨Z3388,(R Z7252 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),Z5007,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1751,(R Z5653 u106 106),Z1751,Z1751⟩,⟨Z2611,Z6580,Z2611,Z2611⟩,⟨Z3618,Z7457,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7691 u28 28),(R u65 Z69 65)⟩,⟨Z1047,(R (R (R Z5313 u27 27) u90 90) u91 91),Z1047,Z1047⟩,⟨(R (R Z1950 u46 46) u54 54),Z5841,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6928,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4324 u27 27) u91 91),(R Z7779 u47 47),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5419 u27 27) u91 91),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 Z2128 121),Z6218,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7090,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z632,Z4628,Z632,Z632⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5504 u27 27) u91 91) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6428,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3445,Z7283,Z3445,Z3445⟩⟩,⟨⟨Z788,(R Z5052 u117 117),Z788,Z788⟩,⟨Z1789,(R Z5689 u117 117),Z1789,Z1789⟩,⟨Z2656,Z6622,Z2656,Z2656⟩,⟨Z3663,Z7488,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,Z7716,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5344 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1977,Z6040,Z1977,Z1977⟩,⟨(R u121 Z2951 121),(R Z6972 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4369,(R Z7809 u47 47),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z5437 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,Z6276,Z2243,Z2243⟩,⟨(R u63 Z3229 63),(R (R Z7134 u28 28) u47 47),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4933 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1657,Z5570,Z1657,Z1657⟩,⟨Z2500,Z6488,Z2500,Z2500⟩,⟨Z3503,(R Z7357 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1829,Z5727,Z1829,Z1829⟩,⟨(R u56 Z2677 56),(R Z6662 u47 47),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3710,(R Z7536 u47 47),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,Z7604,(R u1 Z16 1)⟩,⟨(R u20 Z879 20),Z5245,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u68 Z1863 68),(R Z5766 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6712,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z298,(R Z4107 u117 117),(R Z7743 u28 28),Z298⟩,⟨(R u7 Z1132 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2033 56),(R Z6130 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7011,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4453 u117 117),Z7844,(R (R Z517 u12 12) u27 27)⟩,⟨Z1497,(R (R Z5462 u27 27) u91 91),Z1497,Z1497⟩,⟨Z2313,Z6332,Z2313,Z2313⟩,⟨Z3335,(R Z7192 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z710 7),Z4968,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1717,(R Z5617 u107 107),Z1717,Z1717⟩,⟨(R Z2581 u54 54),(R Z6548 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3593,Z7442,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3809,Z7656,(R u1 Z41 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5281 u107 107) u117 117),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1920 u117 117),(R Z5800 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2837,Z6899,Z2837,Z2837⟩⟩,⟨⟨Z334,(R Z4271 u90 90),(R Z7762 u28 28),Z334⟩,⟨(R u71 Z1171 71),(R (R Z5393 u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2078,Z6184,Z2078,Z2078⟩,⟨Z3104,Z7059,Z3104,Z3104⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z4555 u106 106) u107 107),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1581,(R (R Z5483 u27 27) u91 91),Z1581,Z1581⟩,⟨(R u126 Z2377 126),Z6386,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,Z7261,Z3413,Z3413⟩⟩,⟨⟨Z758,(R (R Z5017 u106 106) u117 117),Z758,Z758⟩,⟨(R Z1760 u106 106),Z5661,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2620,(R Z6590 u47 47),Z2620,Z2620⟩,⟨Z3633,Z7463,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R Z7695 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),Z1060,Z1060⟩,⟨Z1955,(R Z5853 u117 117),Z1955,Z1955⟩,⟨(R u57 Z2933 57),Z6934,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4336 u27 27) u91 91) u107 107),Z7787,(R u71 Z370 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5423 u27 27) u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2157 u46 46),Z6232,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3199 126),Z7102,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z646,Z4668,Z646,Z646⟩,⟨Z1639,Z5519,Z1639,Z1639⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6440 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3452,Z7289,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5198 u90 90) u106 106),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5698 u117 117),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2662,Z6636,Z2662,Z2662⟩,⟨Z3671,Z7510,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z262,Z3885,Z7725,Z262⟩,⟨Z1105,(R Z5350 u90 90),Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z6052,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R Z6982 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,(R Z4383 u106 106),(R Z7816 u47 47),Z436⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5443 u27 27) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2248,Z6292,Z2248,Z2248⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7141,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z682,(R (R Z4943 u90 90) u107 107),Z682,Z682⟩,⟨(R u1 Z1666 1),(R Z5582 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2504,(R Z6496 u28 28),Z2504,Z2504⟩,⟨Z3519,(R Z7380 u47 47),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5216 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1844 u4 4),Z5736,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u56 Z2683 56),Z6674,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3719,Z7563,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R Z7624 u47 47),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5250,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1873,(R (R Z5775 u106 106) u117 117),Z1873,Z1873⟩,⟨(R u126 Z2815 126),Z6887,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4195 u27 27) u91 91),(R Z7749 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z5375 u90 90) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2044 56),Z6148,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3021 57),Z7017,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z4483,Z7848,(R u76 (R u68 Z574 68) 76)⟩,⟨(R u126 Z1535 126),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6338 u47 47),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,(R Z7217 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),Z4979,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R (R Z5621 u107 107) u117 117),Z1729,Z1729⟩,⟨Z2589,(R Z6554 u28 28),Z2589,Z2589⟩,⟨Z3608,(R Z7446 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,Z7680,(R u1 Z45 1)⟩,⟨(R u20 Z983 20),Z5290,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1924,(R Z5809 u107 107),Z1924,Z1924⟩,⟨(R (R Z2874 u117 117) u120 120),Z6913,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4291 u90 90),(R (R Z7766 u28 28) u47 47),(R u7 Z342 7)⟩,⟨Z1177,(R (R Z5399 u90 90) u117 117),Z1177,Z1177⟩,⟨(R Z2082 u120 120),(R Z6196 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3117,Z7070,Z3117,Z3117⟩⟩,⟨⟨Z615,(R (R Z4575 u106 106) u117 117),Z615,Z615⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5489 u27 27) u91 91),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u126 Z2390 126),Z6400,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3422,Z7267,Z3422,Z3422⟩⟩,⟨⟨(R Z779 u12 12),(R Z5024 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1765,(R Z5666 u106 106),Z1765,Z1765⟩,⟨Z2635,Z6596,Z2635,Z2635⟩,⟨Z3642,Z7469,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3873,Z7700,(R u76 (R u68 Z185 68) 76)⟩,⟨(R Z1074 u117 117),(R (R (R Z5321 u27 27) u90 90) u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1963,Z5878,Z1963,Z1963⟩,⟨(R u57 Z2940 57),Z6941,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4344 u27 27) u91 91),Z7792,(R u1 Z398 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5427 u27 27) u91 91) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2191,Z6248,Z2191,Z2191⟩,⟨(R u126 Z3203 126),(R Z7115 u47 47),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z651,(R Z4695 u117 117),Z651,Z651⟩,⟨Z1643,(R (R Z5542 u106 106) u107 107),Z1643,Z1643⟩,⟨Z2481,(R Z6456 u28 28),Z2481,Z2481⟩,⟨Z3458,Z7298,Z3458,Z3458⟩⟩,⟨⟨Z800,(R Z5202 u90 90),Z800,Z800⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5710 u106 106),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2666,(R Z6644 u47 47),Z2666,Z2666⟩,⟨Z3677,(R Z7523 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4063 u27 27) u91 91),Z7729,Z269⟩,⟨Z1114,(R Z5355 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z6076,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2959 121),Z6988,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z459,Z4400,Z7825,Z459⟩,⟨Z1459,(R (R Z5447 u27 27) u91 91),Z1459,Z1459⟩,⟨Z2256,Z6302,Z2256,Z2256⟩,⟨(R (R Z3315 u120 120) u127 127),Z7147,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z689,(R (R Z4953 u27 27) u91 91),Z689,Z689⟩,⟨(R u65 Z1689 65),(R Z5598 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6512,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,(R Z7396 u47 47),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z853 65),Z5222,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u68 Z1848 68),(R Z5743 u117 117),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2694,Z6682,Z2694,Z2694⟩,⟨Z3732,(R Z7588 u28 28),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R Z7593 u28 28),(R u1 Z6 1)⟩,⟨(R u20 Z866 20),(R Z5237 u106 106),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u68 Z1854 68),(R (R Z5755 u106 106) u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6694,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z290,(R Z4083 u106 106),(R Z7736 u28 28),Z290⟩,⟨Z1123,(R Z5361 u90 90),Z1123,Z1123⟩,⟨(R u71 Z2019 71),Z6094,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),(R Z6995 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4423,(R Z7830 u47 47),(R Z464 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5454 u27 27) u91 91) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2268 u12 12),Z6318,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3321,Z7158,Z3321,Z3321⟩⟩,⟨⟨Z700,(R (R Z4958 u27 27) u91 91),Z700,Z700⟩,⟨(R u65 Z1700 65),Z5603,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6529,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z7416,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R Z7631 u47 47),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5268 u106 106) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,(R Z5789 u107 107),Z1893,Z1893⟩,⟨(R u56 Z2826 56),Z6892,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4239 u117 117),(R Z7754 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,Z6162,Z2058,Z2058⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7028 u47 47),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z585 76),Z4527,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1553,(R (R (R Z5474 u27 27) u91 91) u107 107),Z1553,Z1553⟩,⟨Z2336,Z6358,Z2336,Z2336⟩,⟨Z3384,Z7247,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),Z4991,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,Z5633,Z1741,Z1741⟩,⟨Z2607,(R Z6568 u28 28),Z2607,Z2607⟩,⟨Z3615,(R Z7451 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R Z7688 u28 28),(R u65 Z66 65)⟩,⟨Z1032,(R Z5299 u117 117),Z1032,Z1032⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5828 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u56 Z2885 56),Z6925,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4316 u27 27) u91 91),Z7772,(R u71 Z363 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5408 u90 90) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2097 57),Z6212,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3123,Z7078,Z3123,Z3123⟩⟩,⟨⟨Z628,(R Z4616 u107 107),Z628,Z628⟩,⟨Z1614,(R (R Z5497 u27 27) u91 91),Z1614,Z1614⟩,⟨(R Z2449 u107 107),(R Z6412 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3430,Z7276,Z3430,Z3430⟩⟩,⟨⟨(R Z784 u12 12),Z5040,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1779,(R Z5678 u107 107),Z1779,Z1779⟩,⟨Z2648,Z6614,Z2648,Z2648⟩,⟨Z3651,Z7482,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,Z7708,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5340 u90 90),Z1082,Z1082⟩,⟨Z1974,(R Z5942 u47 47),Z1974,Z1974⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6961 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4356 u27 27) u91 91) u117 117),Z7801,(R u65 Z421 65)⟩,⟨(R u57 Z1253 57),(R (R (R Z5434 u27 27) u91 91) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2212 u47 47),Z6268,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 Z3208 126),Z7126,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z663,(R (R Z4922 u27 27) u91 91),Z663,Z663⟩,⟨Z1654,(R Z5552 u107 107),Z1654,Z1654⟩,⟨Z2489,Z6480,Z2489,Z2489⟩,⟨Z3475,(R Z7333 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5209 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,(R Z5718 u107 107),Z1823,Z1823⟩,⟨(R u56 Z2671 56),Z6656,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3696,(R Z7529 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,Z7598,(R u1 Z13 1)⟩,⟨(R u20 Z875 20),Z5241,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u68 Z1859 68),(R Z5761 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2731,(R Z6705 u47 47),Z2731,Z2731⟩⟩,⟨⟨Z294,Z4099,(R Z7740 u28 28),Z294⟩,⟨Z1127,(R Z5366 u90 90),Z1127,Z1127⟩,⟨Z2024,Z6114,Z2024,Z2024⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7004,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z493,Z4439,Z7839,Z493⟩,⟨Z1490,(R (R Z5458 u27 27) u91 91),Z1490,Z1490⟩,⟨(R u76 Z2288 76),Z6328,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3327,Z7166,Z3327,Z3327⟩⟩,⟨⟨Z704,(R (R (R Z4962 u27 27) u91 91) u117 117),Z704,Z704⟩,⟨Z1706,(R Z5612 u106 106),Z1706,Z1706⟩,⟨(R Z2556 u117 117),(R Z6536 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3570,Z7437,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3805,(R Z7647 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5275 u106 106),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1902,(R Z5796 u107 107),Z1902,Z1902⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6896,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4259 u90 90),(R Z7759 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5390 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z6176,Z2071,Z2071⟩,⟨(R (R Z3094 u28 28) u64 64),Z7049,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z4547,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u63 Z1568 63),(R (R (R Z5479 u27 27) u91 91) u107 107),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2345,Z6380,Z2345,Z2345⟩,⟨Z3390,(R (R Z7254 u28 28) u47 47),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R Z5008 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,Z5656,Z1754,Z1754⟩,⟨Z2612,Z6584,Z2612,Z2612⟩,⟨Z3619,(R Z7458 u47 47),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R Z7692 u28 28),(R u65 Z70 65)⟩,⟨Z1049,(R (R (R Z5314 u27 27) u90 90) u91 91),Z1049,Z1049⟩,⟨Z1951,(R Z5843 u117 117),Z1951,Z1951⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z6929 u47 47),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4325 u27 27) u91 91),Z7780,(R u71 (R u68 Z367 68) 71)⟩,⟨Z1210,(R (R Z5420 u27 27) u91 91),Z1210,Z1210⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6222 u47 47),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3195 126),Z7091,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z635,Z4632,Z635,Z635⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5513,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6432,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3446,(R Z7284 u47 47),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5193 u27 27) u90 90) u91 91),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1790,Z5691,Z1790,Z1790⟩,⟨Z2658,Z6632,Z2658,Z2658⟩,⟨Z3665,(R Z7491 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,Z7717,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5345 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6044,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z6976,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4371,Z7810,(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5438 u27 27) u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2244,(R Z6284 u47 47),Z2244,Z2244⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7135 u28 28),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z679,Z4935,Z679,Z679⟩,⟨Z1658,(R Z5573 u117 117),Z1658,Z1658⟩,⟨Z2501,Z6492,Z2501,Z2501⟩,⟨Z3505,(R Z7360 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1830,(R Z5728 u117 117),Z1830,Z1830⟩,⟨(R u56 Z2678 56),(R Z6664 u47 47),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3712,Z7544,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3764,Z7613,(R u1 Z17 1)⟩,⟨Z882,Z5247,Z882,Z882⟩,⟨(R u68 Z1864 68),(R Z5768 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6884,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4113,(R (R Z7745 u28 28) u47 47),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5371 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2038 56),(R Z6132 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3018,Z7012,Z3018,Z3018⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4455 u117 117),Z7845,(R (R Z518 u12 12) u27 27)⟩,⟨Z1498,(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),Z1498,Z1498⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6334,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3341,Z7198,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z713 7),Z4971,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,(R Z5618 u107 107),Z1723,Z1723⟩,⟨(R Z2582 u54 54),(R Z6549 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3594,Z7443,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,Z7671,(R u1 Z42 1)⟩,⟨(R u20 Z971 20),(R Z5283 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1921 u117 117),(R (R Z5803 u107 107) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u63 Z2839 63),Z6900,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4275 u90 90) u106 106),(R (R Z7763 u28 28) u47 47),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5395 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),Z6188,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3106,Z7061,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z595 76),(R Z4557 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1582,(R (R (R Z5484 u27 27) u91 91) u117 117),Z1582,Z1582⟩,⟨(R u126 Z2382 126),(R Z6390 u47 47),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3415,(R Z7262 u47 47),Z3415,Z3415⟩⟩,⟨⟨Z762,(R Z5019 u106 106),Z762,Z762⟩,⟨(R Z1762 u106 106),(R (R Z5663 u106 106) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2623,(R Z6592 u47 47),Z2623,Z2623⟩,⟨Z3635,Z7464,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R Z7696 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),Z1070,Z1070⟩,⟨Z1957,Z5855,Z1957,Z1957⟩,⟨(R u57 Z2935 57),(R Z6936 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z387,(R (R Z4339 u27 27) u91 91),(R Z7788 u47 47),Z387⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5424 u27 27) u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2159 u46 46),Z6236,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3200 126),Z7103,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z647,(R Z4679 u117 117),Z647,Z647⟩,⟨Z1640,Z5521,Z1640,Z1640⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6444,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3454,Z7292,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5199 u90 90) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1814 u67 67),Z5700,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2663,Z6638,Z2663,Z2663⟩,⟨Z3672,(R Z7512 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z265,Z3886,Z7726,Z265⟩,⟨Z1108,(R Z5352 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z6056,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z6983,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,(R Z4387 u107 107),Z7818,Z440⟩,⟨(R u76 Z1439 76),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2250,Z6294,Z2250,Z2250⟩,⟨(R u126 Z3302 126),Z7143,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z683,(R Z4946 u90 90),Z683,Z683⟩,⟨(R u1 Z1668 1),Z5587,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2505,Z6500,Z2505,Z2505⟩,⟨Z3521,Z7383,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5217 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1845,Z5738,Z1845,Z1845⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6677 u47 47),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3722,(R Z7568 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z7625,(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5261,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1876,(R Z5777 u106 106),Z1876,Z1876⟩,⟨(R u126 Z2816 126),Z6888,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4196 u27 27) u91 91),(R Z7750 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R Z5376 u90 90) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2046 56),Z6149,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7018,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z4487,(R Z7849 u47 47),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u126 Z1536 126),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6340 u47 47),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3376,(R Z7238 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),Z4983,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1734,(R Z5623 u107 107),Z1734,Z1734⟩,⟨Z2596,(R (R Z6558 u28 28) u47 47),Z2596,Z2596⟩,⟨Z3610,(R Z7447 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3829,Z7681,(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z5292,(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨Z1925,(R (R Z5812 u107 107) u117 117),Z1925,Z1925⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6919,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4299 u90 90) u117 117),(R (R Z7767 u28 28) u47 47),(R u7 Z343 7)⟩,⟨Z1182,(R Z5401 u90 90),Z1182,Z1182⟩,⟨Z2083,Z6200,Z2083,Z2083⟩,⟨Z3118,(R Z7072 u28 28),Z3118,Z3118⟩⟩,⟨⟨Z620,(R Z4584 u106 106),Z620,Z620⟩,⟨(R Z1603 u127 127),(R (R (R Z5490 u27 27) u91 91) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2394 126),Z6404,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3424,Z7270,Z3424,Z3424⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5025 u107 107) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1766,(R (R Z5668 u106 106) u117 117),Z1766,Z1766⟩,⟨Z2644,Z6600,Z2644,Z2644⟩,⟨Z3644,Z7470,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3874,Z7701,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1075 u117 117),(R (R (R Z5322 u27 27) u90 90) u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1966,Z5898,Z1966,Z1966⟩,⟨(R u57 Z2941 57),Z6942,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4348 u27 27) u91 91),Z7793,(R u1 Z401 1)⟩,⟨Z1235,(R (R Z5429 u27 27) u91 91),Z1235,Z1235⟩,⟨Z2198,Z6252,Z2198,Z2198⟩,⟨(R u126 Z3204 126),Z7116,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z652,(R Z4696 u117 117),Z652,Z652⟩,⟨Z1649,(R Z5544 u106 106),Z1649,Z1649⟩,⟨Z2482,Z6460,Z2482,Z2482⟩,⟨Z3469,Z7300,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z802 76),(R Z5203 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1818,(R Z5711 u106 106),Z1818,Z1818⟩,⟨(R u56 Z2667 56),Z6646,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3689,(R Z7524 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4064 u27 27) u91 91),(R Z7731 u47 47),Z270⟩,⟨Z1116,(R Z5356 u90 90),Z1116,Z1116⟩,⟨(R u71 Z2012 71),Z6080,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),Z6990,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z460,Z4404,Z7826,Z460⟩,⟨Z1461,(R (R Z5448 u27 27) u91 91),Z1461,Z1461⟩,⟨Z2259,Z6304,Z2259,Z2259⟩,⟨Z3317,Z7148,Z3317,Z3317⟩⟩,⟨⟨Z692,(R (R Z4954 u27 27) u91 91),Z692,Z692⟩,⟨(R u65 Z1692 65),(R Z5599 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6516,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,Z7404,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z854 65),Z5224,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1850,Z5745,Z1850,Z1850⟩,⟨Z2695,Z6685,Z2695,Z2695⟩,⟨Z3733,(R Z7589 u28 28),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34460 ok34460)
