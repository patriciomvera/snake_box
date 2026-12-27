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
private def s33849 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 8560199068592405823526) (lf 57349)) (node (lf 6778429477) (lf 1008900880973856812) (lf 6778429477) (lf 6778429477)) (node (lf 13490512069) (lf 1117015860944044116) (lf 13490512069) (lf 13490512069)) (node (lf 1630361895557480490) (lf 7305631306099873546252) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112709673787525) (lf 1008900883859898412) (lf 936859785516154954) (lf 112709673787525)) (node (lf 8707709976289488486564) (lf 1116998268757737524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 1103473178103300116) (lf 7449731143) (lf 7449731143)) (node (lf 136905775456441) (lf 8559982885914686996500) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801122323) (lf 109960491778120) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 102260353433658) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 1103509462792863776) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 936849887629803542) (lf 3162391) (lf 3162391))) (node (node (lf 8117288054694580748428) (lf 774704901304713244) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033746499) (lf 8486421118188385828936) (lf 5033746499) (lf 5033746499)) (node (lf 13134604255219359170596) (lf 1044939575007182910) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3342663) (lf 972878685319921696) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 3375485) (lf 8781505956480817807402) (lf 1335435)) (node (lf 15436464295) (lf 8486367059599694495788) (lf 15436464295) (lf 15436464295)) (node (lf 58829979639883) (lf 1035953265466703958) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 7231889365801174908940) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647185) (lf 9328820276) (lf 7969930293024530235454) (lf 647185)) (node (lf 11879702699) (lf 112157300195380) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 1130494776001740822) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105589) (lf 8781397857995132813332) (lf 2105589) (lf 2105589))) (node (node (lf 1515671) (lf 9328836692) (lf 1515671) (lf 1515671)) (node (lf 9224218816401005428890) (lf 9150611983537613340730) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020867820241050) (lf 138001058676774) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3178785) (lf 8781587010278994346006) (lf 3178785) (lf 3178785))) (node (node (lf 10805829787) (lf 7084387479601361141788) (lf 10805829787) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 8265123239698251857992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616103) (lf 1130522267282505802) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260753) (lf 8560262115688654241824) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1613957) (lf 837755296490422283) (lf 7969849220534656024624) (lf 1613957)) (node (lf 90068884532267569981440010) (lf 1008900880974118956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 9150612004428334268512) (lf 44535388921869) (lf 44535388921869)) (node (lf 1666395640378834994) (lf 972878683977744396) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1187857) (lf 102260353220619) (lf 8781587036667273412678) (lf 1187857)) (node (lf 401453) (lf 1026940568519524404) (lf 401453) (lf 401453)) (node (lf 6107603027) (lf 1130534358420930582) (lf 6107603027) (lf 6107603027)) (node (lf 141303889002688) (lf 7305793440084505690132) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85232590957989897410068490) (lf 7114244107) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341807) (lf 8486421113790339317824) (lf 4228341807) (lf 4228341807)) (node (lf 12913153246644708950046) (lf 1130534359763107882) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3391797) (lf 8560036932408750424090) (lf 3391797) (lf 3391797))) (node (node (lf 106113677910173) (lf 8486403079600620503068) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 1117004865827668044) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 6272559594774731063308) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473755) (lf 936849888569327652) (lf 3473755) (lf 3473755)))) (node (node (node (lf 221195) (lf 85769020735499) (lf 882809992917844030) (lf 221195)) (node (lf 1351106279510458380) (lf 9150620983040286703660) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130306155323533) (lf 1130493675819008012) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056518695862450) (lf 8560199054298754662412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027202705) (lf 981890277923356683) (lf 14027202705) (lf 14027202705)) (node (lf 3557187603) (lf 864793388674187322) (lf 3557187603) (lf 3557187603)) (node (lf 48934106587159) (lf 1130494776672829472) (lf 48934106587159) (lf 48934106587159)) (node (lf 3383707) (lf 828752501456273430) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 1026943869671735392) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 8486484164185122619456) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746396616225063072) (lf 134703329247300) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3375425) (lf 7969732118148251156512) (lf 3375425) (lf 3375425))) (node (node (lf 11208532131) (lf 981870487788011548) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1035940071595622476) (lf 1646665) (lf 1646665)) (node (lf 860233) (lf 7969669056758351577100) (lf 860233) (lf 860233)) (node (lf 3359079) (lf 8781442903887011250214) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 155655) (lf 3424627) (lf 8781587019075087368230) (lf 155655)) (node (lf 125905692565637) (lf 7084387488397454164012) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013061) (lf 126450951569492) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307430383788) (lf 8781370831999322030092) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112710479093893) (lf 94565113888779) (lf 1071971072872398928) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 981894675969933364) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730831) (lf 138001058529300) (lf 16040730831) (lf 16040730831)) (node (lf 9445854497302812360920) (lf 7305631310497920057364) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10182981046450943836164) (lf 112159514869836) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414164371814629402) (lf 981886979388653626) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12691900407449987481672) (lf 1130500274499485732) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326231) (lf 7305766419586253045782) (lf 3326231) (lf 3326231))) (node (node (lf 8117414157133615890572) (lf 8043555121041219354652) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161600707) (lf 981894675970031688) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 1103490773510832196) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 7969849211738563002400) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 3473789) (lf 8781587021274110623786) (lf 1597603)) (node (lf 7046832167) (lf 900814489246040108) (lf 7046832167) (lf 7046832167)) (node (lf 99740291233317385855918090) (lf 1117019159478976598) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449747505) (lf 8781415867995595816972) (lf 7449747505) (lf 7449747505))) (node (node (lf 81605370723245044590002182) (lf 123154631229492) (lf 8781695118660283990078) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 123151745450036) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556937) (lf 138001058545686) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007277) (lf 7674638249566820237332) (lf 2007277) (lf 2007277))) (node (node (lf 1515669) (lf 123154631229524) (lf 1515669) (lf 1515669)) (node (lf 12685107357) (lf 7527172407557188288576) (lf 12685107357) (lf 12685107357)) (node (lf 15101305051) (lf 1130514568285077542) (lf 15101305051) (lf 15101305051)) (node (lf 3326241) (lf 6125039693076896153626) (lf 3326241) (lf 3326241))) (node (node (lf 12819095707) (lf 837755299711893532) (lf 12819095707) (lf 12819095707)) (node (lf 125907571876035) (lf 8486511190180933402696) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208364209916567371814) (lf 1103509466014089296) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3424597) (lf 8560036937906308562980) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 918820095219302428) (lf 7969876242132420296752) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 1008900880974135340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104460) (lf 1035953265735155812) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007251) (lf 7453340366678639755276) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 1008908577555300359) (lf 8781623067663315697738) (lf 3288604689)) (node (lf 401425) (lf 1026943867054456884) (lf 401425) (lf 401425)) (node (lf 6107586627) (lf 765696606900404250) (lf 6107586627) (lf 6107586627)) (node (lf 3219847) (lf 7674737328758622568468) (lf 3219847) (lf 3219847))) (node (node (lf 120407060603027) (lf 1008926169741606923) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405471) (lf 1026926274868314176) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510223393) (lf 1103489672657010736) (lf 6510223393) (lf 6510223393)) (node (lf 3522869) (lf 7969786158045244817434) (lf 3522869) (lf 3522869))) (node (node (lf 10805813393) (lf 85767679016988) (lf 10805813393) (lf 10805813393)) (node (lf 56630687899719) (lf 1117004865827684428) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274597) (lf 7231790286609372577804) (lf 7047274597) (lf 7047274597)) (node (lf 3277151) (lf 8560145024297365651492) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1269899) (lf 94561490010123) (lf 1044939579503476798) (lf 1269899)) (node (lf 97318390292621) (lf 102260353220660) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 134702523580428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958549) (lf 8781695091172493295628) (lf 958549) (lf 958549))) (node (node (lf 1812127763) (lf 105560230330379) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461703204) (lf 8412580091001303466042) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5839151175) (lf 134702523744288) (lf 5839151175) (lf 5839151175)) (node (lf 3260685) (lf 7674593214670058078230) (lf 3260685) (lf 3260685))) (node (node (lf 1279038238836817932) (lf 1117015860944044039) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691323553) (lf 8486511185782886891584) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 134704134553680) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 7674593220167616217120) (lf 3506497) (lf 3506497))) (node (node (lf 11476983971) (lf 1008892085552283676) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 123151745466452) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835899593) (lf 7010456379322219577356) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359083) (lf 909828290939273254) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 8560081977201117233194) (lf 548883)) (node (lf 125355399856260) (lf 9150422824656682041388) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638012101) (lf 1026940568519524438) (lf 15638012101) (lf 15638012101)) (node (lf 7449960495) (lf 8560027917512914272268) (lf 7449960495) (lf 7449960495))) (node (node (lf 7526974222789667537028) (lf 102258474123275) (lf 7305793463174249873470) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 109958276907060) (lf 4228259887) (lf 4228259887)) (node (lf 1071971074416656582) (lf 1103500665894404116) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9445854496202495295672) (lf 828752501322055700) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85771907383428) (lf 1008918476045942860) (lf 85771907383428) (lf 85771907383428)) (node (lf 105016045559963) (lf 8265123232001670463546) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711885001) (lf 1130514568150859812) (lf 16711885001) (lf 16711885001)) (node (lf 3277083) (lf 7674728322658879438870) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 774704904928591900) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 109958277005384) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 1130514570432561222) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342667) (lf 7969876233336327274528) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 882806693846089776) (lf 2483134469)) (node (lf 162734700625958) (lf 900814490588217388) (lf 162734700625958) (lf 162734700625958)) (node (lf 120410416439491) (lf 1008926170412744794) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657385142991847472) (lf 7453277316283856453644) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1695889) (lf 136347495333899) (lf 7969930296323065118788) (lf 1695889)) (node (lf 16040452263) (lf 136347495596084) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322191048) (lf 1103490770423824406) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941693) (lf 891813891221798932) (lf 1941693) (lf 1941693))) (node (node (lf 1777825) (lf 9329000532) (lf 1777825) (lf 1777825)) (node (lf 1564735) (lf 8486403099391829803072) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1130531060959739942) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 7231844337501482516506) (lf 3195179) (lf 3195179))) (node (node (lf 35736342732817) (lf 8043645193033766928412) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907571875973) (lf 9150611991234194735176) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777063) (lf 1071984262515638376) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178841) (lf 8560054952304818077732) (lf 3178841) (lf 3178841)))) (node (node (node (lf 319495) (lf 85771235803164) (lf 8781541988576371720240) (lf 319495)) (node (lf 837765199679471754) (lf 1116987273641639980) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306155323595) (lf 138001460928574) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023635) (lf 7674728317161321299980) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 102261695397899) (lf 8781695128555888640080) (lf 10805715085)) (node (lf 105564995961004) (lf 1035953265466703924) (lf 105564995961004) (lf 105564995961004)) (node (lf 119860928987282) (lf 1130507970409906202) (lf 119860928987282) (lf 119860928987282)) (node (lf 3285391) (lf 8560226080294565445652) (lf 3285391) (lf 3285391))) (node (node (lf 120409073868947) (lf 1035947770391609434) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 981890277923536960) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709890896033) (lf 1103500667773452336) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522871) (lf 7674701303260138422298) (lf 3522871) (lf 3522871))) (node (node (lf 123705863938193) (lf 981870486714236956) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768226848774) (lf 981896876067078220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 860263) (lf 7969660049559096819724) (lf 860263) (lf 860263)) (node (lf 3490145) (lf 8781623046772594769956) (lf 3490145) (lf 3490145)))) (node (node (node (lf 24740957921293) (lf 864785695783780396) (lf 936856486981271620) (lf 24740957921293)) (node (lf 130303739125901) (lf 918839882200645684) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 1103500665357533196) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 7969669061156398088212) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 918844280247222279) (lf 10403111059) (lf 10403111059)) (node (lf 3422871575) (lf 7527172404258653405242) (lf 3422871575) (lf 3422871575)) (node (lf 53332287348821) (lf 1130511269347491872) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 828759098526138390) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638235) (lf 125353654567012) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602264933595545776) (lf 9150611986836148224064) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789635) (lf 130854232694894) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 7674638256163890004000) (lf 3195205) (lf 3195205))) (node (node (lf 15235113123) (lf 1035913683316555804) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 136347495612500) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093896) (lf 7674539165976971395084) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506539) (lf 1071957877524906022) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1044936280029069354) (lf 1204357)) (node (lf 843815) (lf 864785692227010604) (lf 843815) (lf 843815)) (node (lf 8560262142083443769540) (lf 1026943867054456918) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040902862) (lf 7969741114352389636108) (lf 16040902862) (lf 16040902862))) (node (node (lf 139275) (lf 105562444922932) (lf 7969885257028256448574) (lf 139275)) (node (lf 7449468971) (lf 981896874993221684) (lf 7449468971) (lf 7449468971)) (node (lf 5436448841) (lf 1103469879702585366) (lf 5436448841) (lf 5436448841)) (node (lf 2105595) (lf 7305658332095684329492) (lf 2105595) (lf 2105595))) (node (node (lf 1237141) (lf 1117004865827602443) (lf 1237141) (lf 1237141)) (node (lf 102816351084699) (lf 8412724206189379584058) (lf 102816351084699) (lf 102816351084699)) (node (lf 6107521051) (lf 1130496976098770982) (lf 6107521051) (lf 6107521051)) (node (lf 3440925) (lf 8781541974282720559126) (lf 3440925) (lf 3440925))) (node (node (lf 253979) (lf 85767678754844) (lf 253979) (lf 253979)) (node (lf 55530505183301) (lf 1026930672914841672) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 1103509465343000646) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490125) (lf 8560181050895361425440) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 1044936280431722544) (lf 4630814725)) (node (lf 58827831877675) (lf 8412634126500250615852) (lf 58827831877675) (lf 58827831877675)) (node (lf 981896882577490058) (lf 1035947768177016922) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958547) (lf 855785093665898508) (lf 958547) (lf 958547))) (node (node (lf 1433759) (lf 900822189384204346) (lf 8560199086184591867974) (lf 1433759)) (node (lf 4362477615) (lf 126450683002932) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322158224) (lf 1130517865746268182) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 25636487230) (lf 7305766418486741418004) (lf 25636487230) (lf 25636487230))) (node (node (lf 1269787) (lf 119856096297046) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 918839882871832640) (lf 4362592303) (lf 4362592303)) (node (lf 794711) (lf 1130507971483648042) (lf 794711) (lf 794711)) (node (lf 3391789) (lf 8560009910810986151962) (lf 3391789) (lf 3391789))) (node (node (lf 10625756967207516225564) (lf 9150449837458353291292) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412634141899923931268) (lf 981896874993287244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 5682263784414951669772) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342681) (lf 8560081973902582349860) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646737) (lf 1008892084880637963) (lf 8781587024572645507120) (lf 1646737)) (node (lf 24741897609229) (lf 8412724198492798189612) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 1130485979237498892) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056371) (lf 7674737324360576057356) (lf 2056371) (lf 2056371))) (node (node (lf 1450129) (lf 1116994971498381370) (lf 1450129) (lf 1450129)) (node (lf 1466419) (lf 1117019159478976564) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 1130531060154433562) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3416479) (lf 6051225692985136201750) (lf 3416479) (lf 3416479))) (node (node (lf 8043618171440365453450) (lf 1117012562409111559) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 105560230510656) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013430876934635680) (lf 1071953476190060592) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3473723) (lf 8781587012478017601562) (lf 3473723) (lf 3473723))) (node (node (lf 8265006124671624773776) (lf 85769021210652) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035941177416278210) (lf 1008918473831350348) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 860261) (lf 6272568601973985820684) (lf 860261) (lf 860261)) (node (lf 3424613) (lf 8560054953404329705510) (lf 3424613) (lf 3424613)))) (node (node (node (lf 81000833945388945089052676) (lf 94563771711499) (lf 936857586492899398) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 1008911876090232884) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 1130485979774369812) (lf 5302214727) (lf 5302214727)) (node (lf 206716307144808) (lf 7010456383720266088468) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 14161240211) (lf 1008916277022687304) (lf 14161240211) (lf 14161240211)) (node (lf 170427658059798) (lf 8486403096093294919738) (lf 170427658059798) (lf 170427658059798)) (node (lf 66526963769431) (lf 1103496268653133856) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 8781442895090918227990) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230797) (lf 126453166194790) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602263833815416992) (lf 918844280784126024) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1035953273856082082) (lf 1130514569895690302) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162439) (lf 855785095008075808) (lf 3162439) (lf 3162439))) (node (node (lf 29140078338083) (lf 900814488306352172) (lf 29140078338083) (lf 29140078338083)) (node (lf 12101532535098593321028) (lf 1117012562409111636) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 58830516477995) (lf 6272613637970259607564) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408241) (lf 8781505954281794551846) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 90117) (lf 3539313) (lf 8781559997477323096102) (lf 90117)) (node (lf 29140078338053) (lf 1026915279751774252) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027399367) (lf 1035953265466703956) (lf 14027399367) (lf 14027399367)) (node (lf 15906676941) (lf 7674566187574735667212) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479126669) (lf 1026915279751708683) (lf 1044946176573243466) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 918844280247222324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 909391) (lf 1130494775867523092) (lf 909391) (lf 909391)) (node (lf 141303956185305) (lf 6272613642368306118676) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 46732801187861) (lf 1117002668079775816) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 1008908577555513402) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 1130534359092019232) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 972878684648833046) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615939732) (lf 7084324429206577840156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13356277955) (lf 918844282260521032) (lf 13356277955) (lf 13356277955)) (node (lf 13134604253569890156580) (lf 1103509464806129726) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408201) (lf 1044936279357980704) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597579) (lf 3391869) (lf 8560181056392919564330) (lf 1597579)) (node (lf 126455515504802) (lf 864785693569187884) (lf 126455515504802) (lf 126455515504802)) (node (lf 58829979607107) (lf 125351439925334) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 7305676342096147333132) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385031) (lf 5771788299) (lf 8560226103384309628990) (lf 385031)) (node (lf 11879702695) (lf 1117004865827602484) (lf 11879702695) (lf 11879702695)) (node (lf 114912858317001) (lf 1130496975025029142) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105581) (lf 7674611227969055965204) (lf 2105581) (lf 2105581))) (node (node (lf 1777815) (lf 119852807913483) (lf 1777815) (lf 1777815)) (node (lf 9224227823600260169882) (lf 1035930175990972474) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020867820175514) (lf 1130507971215212582) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3211553) (lf 8560262110191096102934) (lf 3211553) (lf 3211553))) (node (node (lf 10805829783) (lf 7527109337371195686940) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115941660810297348) (lf 981894677043822664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 1130531063375659082) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 8781695102167609573408) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 864776894657298443) (lf 8560145030894435418160) (lf 10000375941)) (node (lf 102816082665643) (lf 94565114216492) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 1035951066711900256) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 1044936278015803404) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 102263910219834) (lf 8560262136579375169606) (lf 2214731789)) (node (lf 35737416605713) (lf 1035947767908483124) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704933443) (lf 1130491477735243802) (lf 5704933443) (lf 5704933443)) (node (lf 3162371) (lf 7453367392674450538516) (lf 3162371) (lf 3162371))) (node (node (lf 102815008792731) (lf 9329000534) (lf 102815008792731) (lf 102815008792731)) (node (lf 516143) (lf 105558888316992) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 101166881873968) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 828755800259641370) (lf 3424565) (lf 3424565))) (node (node (lf 123705863954589) (lf 9150485866255372320796) (lf 123705863954589) (lf 123705863954589)) (node (lf 43435608825923) (lf 981896874993303628) (lf 43435608825923) (lf 43435608825923)) (node (lf 9076870068535266164902) (lf 6493920523659648335884) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490139) (lf 972878685588357156) (lf 3490139) (lf 3490139)))) (node (node (node (lf 352267) (lf 85771235967004) (lf 891817192172601406) (lf 352267)) (node (lf 1351104630041640972) (lf 1116987273641803820) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854109071898132676) (lf 1130494775330652172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 8781559983183671934988) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 1008911876090232843) (lf 1204243) (lf 1204243)) (node (lf 483379) (lf 864793388808405050) (lf 483379) (lf 483379)) (node (lf 5973401671) (lf 1103475377931894816) (lf 5973401671) (lf 5973401671)) (node (lf 3178765) (lf 828753600967917590) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 1035951068926492768) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 981890278997311552) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 134703463465030) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 8560027928508030550048) (lf 3408193) (lf 3408193))) (node (node (lf 11476967587) (lf 9150566931048665137180) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 9150621000632472748108) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835916005) (lf 6125012663782550487052) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408231) (lf 855785095410728998) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548871) (lf 3473779) (lf 8781623047872106397734) (lf 548871)) (node (lf 94569074278532) (lf 837764094328520748) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399365) (lf 1117019159478976596) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 828752500785184780) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 94567328989228) (lf 1044953873154637912) (lf 112711552835717)) (node (lf 1433647) (lf 1008916274136809524) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1130507970007253012) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812360888) (lf 7674566191972782178324) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182981059645083369476) (lf 981896874993221643) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1414164371814563866) (lf 1008908577555529786) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136904298930377) (lf 134702523777060) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162395) (lf 7969849206241004863510) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 8264916049926136627228) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 1008916274136907848) (lf 15235342531) (lf 15235342531)) (node (lf 130307766132933) (lf 1103496271069052996) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244363) (lf 8560145022098342395936) (lf 3244363) (lf 3244363)))) (node (node (node (lf 873787397950750852) (lf 3506557) (lf 8560262121186212380714) (lf 873787397950750852)) (node (lf 7046832165) (lf 8043681230626878980140) (lf 7046832165) (lf 7046832165)) (node (lf 99740291233317385788735498) (lf 136347495776342) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047094321) (lf 828759097855049740) (lf 7047094321) (lf 7047094321))) (node (node (lf 1187979) (lf 125351036878859) (lf 7674737355146901635140) (lf 1187979)) (node (lf 12819226795) (lf 125351037141044) (lf 12819226795) (lf 12819226795)) (node (lf 114912724066449) (lf 1130507970141470742) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007261) (lf 7969786154746709934100) (lf 2007261) (lf 2007261))) (node (node (lf 1777813) (lf 125351037141003) (lf 1777813) (lf 1777813)) (node (lf 12953559213) (lf 900825484228100160) (lf 12953559213) (lf 12953559213)) (node (lf 14832853197) (lf 1130517866820010022) (lf 14832853197) (lf 14832853197)) (node (lf 3408169) (lf 6272613645666841002010) (lf 3408169) (lf 3408169))) (node (node (lf 12819095703) (lf 9150422815860589019164) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 1008916274808094792) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208364209916567142438) (lf 1130534362313244752) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 3473749) (lf 8781397866791225835556) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221666949) (lf 85767544340491) (lf 7674737344151785357360) (lf 13221666949)) (node (lf 783720904639398026) (lf 1026915279752052780) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495237412451287052) (lf 9150621013826612281444) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007219) (lf 7674701295563557027852) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 1008908580441292858) (lf 8781695125257353756746) (lf 5436088337)) (node (lf 106114751783085) (lf 1035951066443415604) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586579) (lf 1130496975293464602) (lf 6107586579) (lf 6107586579)) (node (lf 3227907) (lf 7969885233938512265236) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 1008926172627337306) (lf 120409073885339) (lf 120409073885339)) (node (lf 864796144299262110) (lf 1035933474257272896) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332287299617) (lf 1130514568956166192) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 882806692369694746) (lf 3359031) (lf 3359031))) (node (node (lf 12953329821) (lf 1008892084881096732) (lf 12953329821) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 8265123241897275113548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274597) (lf 7305577262904345001996) (lf 7047274597) (lf 7047274597)) (node (lf 3318163) (lf 8560172045895129923620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1400971) (lf 94567328546860) (lf 1071961177267748926) (lf 1400971)) (node (lf 130304007577771) (lf 1008908577555300404) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 1130507969470382092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958517) (lf 5682272796012252938260) (lf 958517) (lf 958517))) (node (node (lf 10403094675) (lf 105562445267008) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703188) (lf 8486367067296275890234) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 47834326425623) (lf 138001058627616) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 8781397859094644441110) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305586188) (lf 1117015860944044043) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115288670369) (lf 1008911876761583680) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459523) (lf 138002669437008) (lf 7181459523) (lf 7181459523)) (node (lf 3522881) (lf 7969741125347505913888) (lf 3522881) (lf 3522881))) (node (node (lf 12013854883) (lf 9150593952646429409308) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 125351037157460) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080093924) (lf 7231817308207136849932) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391851) (lf 936849888703545382) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 855785095679164458) (lf 548899)) (node (lf 125355869642884) (lf 7379562415175108132908) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564335817) (lf 1035947767908483158) (lf 14564335817) (lf 14564335817)) (node (lf 909415) (lf 828753600296828940) (lf 909415) (lf 909415))) (node (node (lf 7527046280383705464964) (lf 102263909990452) (lf 7674728344649111994430) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 1117002666804314164) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 1103509461987557396) (lf 1712209) (lf 1712209)) (node (lf 2056411) (lf 7674584206371291693076) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 112157300195339) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 8486484160886587736122) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354476007624) (lf 1103496268921569316) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293467) (lf 7674737329858134196246) (lf 3293467) (lf 3293467))) (node (node (lf 270367) (lf 9150359765465805717532) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 1117002666804412488) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 1103496271203270726) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375437) (lf 8560172043696106668064) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 891813893100847152) (lf 4630618117)) (node (lf 162734700625956) (lf 9150485875051465343020) (lf 162734700625956) (lf 162734700625956)) (node (lf 8043708269824413548682) (lf 9150593986731289870426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317522141232) (lf 7969786150348663422988) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1302667) (lf 136348770959412) (lf 8560226106682844512324) (lf 1302667)) (node (lf 16040583343) (lf 119852807929908) (lf 16040583343) (lf 16040583343)) (node (lf 8265082710607389065360) (lf 1130512368188047382) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1810621) (lf 936849887495585812) (lf 1810621) (lf 1810621))) (node (node (lf 14564139169) (lf 136347495596043) (lf 14564139169) (lf 14564139169)) (node (lf 4362592315) (lf 900825485704495168) (lf 4362592315) (lf 4362592315)) (node (lf 14832738461) (lf 1130534359494672422) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 7305631313796454940698) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293661) (lf 8265006121918684200988) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 1035937872572366920) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805324288199) (lf 1103512766159634536) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211609) (lf 828759099465662500) (lf 3211609) (lf 3211609)))) (node (node (node (lf 581639) (lf 981870486713761803) (lf 8781560002974881234992) (lf 581639)) (node (lf 1417261) (lf 8265123224305089069100) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 138004682154094) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 7969876222341210996748) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 102263910383674) (lf 8781695132953935151192) (lf 11879456909)) (node (lf 97318457409680) (lf 125351439925300) (lf 97318457409680) (lf 97318457409680)) (node (lf 46734814781461) (lf 1130512368456482842) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293443) (lf 8781587009179482718228) (lf 3293443) (lf 3293443))) (node (node (lf 6862900449933387776138) (lf 119853881704455) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105565935485086) (lf 1008911876090413120) (lf 105565935485086) (lf 105565935485086)) (node (lf 141302345441489) (lf 1130522265537675312) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359035) (lf 7674755346455666966554) (lf 3359035) (lf 3359035))) (node (node (lf 123708011454621) (lf 1008892084881113116) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 9150566957436944203852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032807) (lf 8559955859918876213260) (lf 8121032807) (lf 8121032807)) (node (lf 3514795) (lf 6494019617145101828134) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217707533) (lf 900814492802809900) (lf 972885284000301124) (lf 42334217707533)) (node (lf 97318390243469) (lf 105558753935412) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 1044912087216488460) (lf 5436465223) (lf 5436465223)) (node (lf 16645021926) (lf 6125012668180596998164) (lf 16645021926) (lf 16645021926))) (node (node (lf 12013723795) (lf 109956800512011) (lf 12013723795) (lf 12013723795)) (node (lf 4228177943) (lf 900822185693216826) (lf 4228177943) (lf 4228177943)) (node (lf 48934106603593) (lf 1103490771094913056) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 7674638250666331865110) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682651) (lf 1117018059967332363) (lf 121506840682651) (lf 121506840682651)) (node (lf 9445602264933595545760) (lf 1035933474525855808) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789603) (lf 134706147819630) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 7969786161343779700768) (lf 3227973) (lf 3227973))) (node (node (lf 8338730055520019054755) (lf 9150620974244193681436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745221) (lf 1008926169741606996) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355080077512) (lf 7969687071156861091852) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539307) (lf 7305766428382346068006) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1071957877793341482) (lf 1335429)) (node (lf 11678310562) (lf 8043645201829859950636) (lf 11678310562) (lf 11678310562)) (node (lf 1663051) (lf 1035951066443415638) (lf 1663051) (lf 1663051)) (node (lf 16040902830) (lf 8560036924712169029644) (lf 16040902830) (lf 16040902830))) (node (node (lf 139271) (lf 109960491499572) (lf 8560181067388035842110) (lf 139271)) (node (lf 4228243495) (lf 1008918473160097844) (lf 4228243495) (lf 4228243495)) (node (lf 6510223437) (lf 1130491477466808342) (lf 6510223437) (lf 6510223437)) (node (lf 2056429) (lf 7674593213570546450452) (lf 2056429) (lf 2056429))) (node (node (lf 12416376981) (lf 1117004867103031372) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150620029098) (lf 8486511182484352008250) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558295504352788506) (lf 1130500274633703462) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473693) (lf 8560199059796312801302) (lf 3473693) (lf 3473693))) (node (node (lf 4228112407) (lf 1026906483658752028) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 1035937872303800392) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041038983332) (lf 1130531063107223622) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178833) (lf 7969930276531855818784) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1155205) (lf 774704900767711243) (lf 1071957878195994672) (lf 1155205)) (node (lf 58827831894059) (lf 9150503889449974857772) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982089117834) (lf 9150621008329054142554) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811091) (lf 882806691430170636) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 918836583665713163) (lf 8781560015069509140550) (lf 1695903)) (node (lf 401455) (lf 7114244148) (lf 401455) (lf 401455)) (node (lf 1008921229187940496) (lf 1103500666028621846) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018081) (lf 7674701299961603538964) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738724379) (lf 123151745466379) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 8043699256020504772672) (lf 4228341807) (lf 4228341807)) (node (lf 794655) (lf 1130512369530224682) (lf 794655) (lf 794655)) (node (lf 3457325) (lf 6125057707475405668378) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207516225552) (lf 900805693018800156) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026930679425286276) (lf 1008918473160163404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394310) (lf 5903624713299868942348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359067) (lf 855785095276511268) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13422952580) (lf 1008892087766876188) (lf 8560262124484747264048) (lf 13422952580)) (node (lf 26941055082509) (lf 1008900881645305900) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 1130488178260787212) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859795) (lf 7969885229540465754124) (lf 1859795) (lf 1859795))) (node (node (lf 1712273) (lf 918839882200645643) (lf 1712273) (lf 1712273)) (node (lf 434227) (lf 136347495776308) (lf 434227) (lf 434227)) (node (lf 102762974708232082422267924) (lf 1130534358689366042) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3449251) (lf 7674566193072293806102) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539877081226) (lf 1117012562409111563) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 1116998268757917760) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214430691488) (lf 1130534360165761072) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3506491) (lf 828752502127362080) (lf 3506491) (lf 3506491))) (node (node (lf 1335331) (lf 1116978477548617756) (lf 1335331) (lf 1335331)) (node (lf 126457260597442) (lf 9150593979034708475980) (lf 126457260597442) (lf 126457260597442)) (node (lf 8121032805) (lf 7305586270103599759372) (lf 8121032805) (lf 8121032805)) (node (lf 3457381) (lf 828759099599880230) (lf 3457381) (lf 3457381)))) (node (node (node (lf 81000834017446539126980612) (lf 94567328825388) (lf 972886383511928902) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 1026926274868150324) (lf 103915460010125) (lf 103915460010125)) (node (lf 647243) (lf 1130488178797658132) (lf 647243) (lf 647243)) (node (lf 206716307144792) (lf 7305604288900155785236) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7748434236364146507923) (lf 1026930672914726923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396149972701069334) (lf 9150485882748046737466) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 66526426882121) (lf 1130517866417356832) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 855785094336987158) (lf 3195157) (lf 3195157))) (node (node (lf 88521223348365) (lf 1117019160754192486) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 918844280918343752) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1130517868430622782) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 882806692772347936) (lf 3211591) (lf 3211591))) (node (node (lf 55528894275619) (lf 94563637559340) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912455614661) (lf 1026943867054456916) (lf 114912455614661) (lf 114912455614661)) (node (lf 1630363545429098570) (lf 828750301761896460) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441009) (lf 7453376409769309945894) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 7969930279830390702118) (lf 155653)) (node (lf 55528894341157) (lf 1035922479140732972) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 125351439925332) (lf 14564270279) (lf 14564270279)) (node (lf 15906676909) (lf 7969714092754625363980) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552868493) (lf 1026915282369413164) (lf 972891881070067792) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 109956800512052) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448523) (lf 1103478675661520916) (lf 14027448523) (lf 14027448523)) (node (lf 141303956185273) (lf 828750302298767380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801122309) (lf 112159514853452) (lf 46732801122309) (lf 46732801122309)) (node (lf 32439015923739) (lf 102261695610938) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691792317210438565960) (lf 1130496975964553252) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227927) (lf 1044936278686892054) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615939724) (lf 774704903452196892) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13624713411) (lf 9150503904843137646664) (lf 13624713411) (lf 13624713411)) (node (lf 13134604255219358924836) (lf 1130531062570352702) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3424585) (lf 7305766425083811184672) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1335443) (lf 3416479) (lf 7969930282029413957674) (lf 1335443)) (node (lf 3288653861) (lf 9150449846254446313516) (lf 3288653861) (lf 3288653861)) (node (lf 99739700883462732043010058) (lf 1117018059967332438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449944145) (lf 7453250294686092181516) (lf 7449944145) (lf 7449944145))) (node (node (lf 647199) (lf 119852807651339) (lf 8560262132181328658494) (lf 647199)) (node (lf 12819243183) (lf 5772050484) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573325) (lf 1130500273559961622) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105565) (lf 8560054943508725055508) (lf 2105565) (lf 2105565))) (node (node (lf 1319061) (lf 123151745449991) (lf 1319061) (lf 1319061)) (node (lf 12953559227) (lf 9150620990736868098106) (lf 12953559227) (lf 12953559227)) (node (lf 9224362949183415074970) (lf 1130511269750145062) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 8781623039076013375510) (lf 3244321) (lf 3244321))) (node (node (lf 12819112095) (lf 8043618171436002656284) (lf 12819112095) (lf 12819112095)) (node (lf 97926681115943859833552900) (lf 9150566955237920948296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 61029808136231) (lf 1130534361910591562) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 828753601907441700) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074117765) (lf 900805696709787676) (lf 8781505959779352690736) (lf 11074117765)) (node (lf 102815948431523) (lf 1116987273641623596) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 9150621011627589025888) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 1071957875780075532) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 981886979388424203) (lf 8781623065464292442182) (lf 3288473613)) (node (lf 4362477613) (lf 119853881704500) (lf 4362477613) (lf 4362477613)) (node (lf 5704933395) (lf 1130493676758532122) (lf 5704933395) (lf 5704933395)) (node (lf 3187075) (lf 7674728321559367811092) (lf 3187075) (lf 3187075))) (node (node (lf 120407194837147) (lf 136347495612427) (lf 120407194837147) (lf 120407194837147)) (node (lf 516127) (lf 981890277923520576) (lf 516127) (lf 516127)) (node (lf 6510288977) (lf 134702523875376) (lf 6510288977) (lf 6510288977)) (node (lf 3473717) (lf 7674611231267590848538) (lf 3473717) (lf 3473717))) (node (node (lf 12953329823) (lf 8043699236229295472668) (lf 12953329823) (lf 12953329823)) (node (lf 47833655337027) (lf 1008918473160179788) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 828743704692031500) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539291) (lf 1044936279626416164) (lf 3539291) (lf 3539291)))) (node (node (node (lf 614411) (lf 1116978477548142603) (lf 936853188446388286) (lf 614411)) (node (lf 1351106279510409228) (lf 864793387331960884) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8117504253868195217548) (lf 1130496974353940492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991349) (lf 7969930265536739541004) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 1035933476740448320) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 8043645209526441345082) (lf 12550824099) (lf 12550824099)) (node (lf 5973401623) (lf 1130496975696117792) (lf 5973401623) (lf 5973401623)) (node (lf 3195149) (lf 7010510428015306260502) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 123152416636939) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389089) (lf 9150566950839874437184) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 138002266783818) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 828753601639006240) (lf 3440961) (lf 3440961))) (node (node (lf 12013838499) (lf 8412724189696705167388) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 1117004865827848268) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608659657) (lf 6272586616372495335436) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424615) (lf 882806693175001126) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 155659) (lf 3506547) (lf 8781695105466144456742) (lf 155659)) (node (lf 125355869642914) (lf 8043618180232095678508) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107668906181) (lf 136347495776340) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960551) (lf 7453223273088327909388) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552966797) (lf 1116987273641295883) (lf 1071975470918910040) (lf 112711552966797)) (node (lf 3288719403) (lf 1026930672914726964) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 1103490770289606676) (lf 16040714443) (lf 16040714443)) (node (lf 9445854497302812229816) (lf 7969714097152671875092) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537312403) (lf 981896878281670732) (lf 10537312403) (lf 10537312403)) (node (lf 1414162721943142426) (lf 102261695627322) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101272265) (lf 1130507971080994852) (lf 15101272265) (lf 15101272265)) (node (lf 3195163) (lf 8560145016600784257046) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 8412490002516081475612) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 1026930672914825288) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 1103500669115629636) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260747) (lf 7305793446681575456800) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1089541) (lf 3539325) (lf 8781623050071129653290) (lf 1089541)) (node (lf 1333122667527847972) (lf 8265042159511796252716) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 120410416455883) (lf 8412724223781565628506) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317522337872) (lf 7231916387398939181068) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1302673) (lf 126453166161972) (lf 7969885260326791331908) (lf 1302673)) (node (lf 16040452267) (lf 126450682986548) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556881) (lf 1103489670912180246) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007229) (lf 8560081965106489327636) (lf 2007229) (lf 2007229))) (node (node (lf 14564139157) (lf 126450682986507) (lf 14564139157) (lf 14564139157)) (node (lf 12953559197) (lf 900825484362317888) (lf 12953559197) (lf 12953559197)) (node (lf 14832853149) (lf 1103500667102363686) (lf 14832853149) (lf 14832853149)) (node (lf 3424553) (lf 828750302701420570) (lf 3424553) (lf 3424553))) (node (node (lf 855771900802187414) (lf 864776895999770652) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 125907840344261) (lf 9150593976835685220424) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726957799) (lf 1103509466550960216) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490133) (lf 828755800930730020) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 85771235786780) (lf 7969885249331675054128) (lf 13221798021)) (node (lf 837765199746654346) (lf 1035922479141011500) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1495239061920055308) (lf 1117018059967381604) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056439) (lf 7969849200743446724620) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 1026922978950807610) (lf 8560262142076933308496) (lf 5436219409)) (node (lf 106114751766673) (lf 123152416636980) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 1130500273828397082) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7674755343157132083220) (lf 3252619) (lf 3252619))) (node (node (lf 102815008776339) (lf 1026940568519524363) (lf 102815008776339) (lf 102815008776339)) (node (lf 105565935583406) (lf 105560230494272) (lf 105565935583406) (lf 105565935583406)) (node (lf 1585320401054597152) (lf 936845487368699952) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408183) (lf 936849887898239002) (lf 3408183) (lf 3408183))) (node (node (lf 15100813469) (lf 85769021194268) (lf 15100813469) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 8412697194487219961932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 7453151215494289850380) (lf 8121032807) (lf 8121032807)) (node (lf 3342687) (lf 7969930278730879074340) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1663115) (lf 837764098019508268) (lf 891820490707484740) (lf 1663115)) (node (lf 95119232770189) (lf 1116994970222805044) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1130514566540247052) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2040053) (lf 7305586274501646270484) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 1116998268757737483) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 864793390150582330) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5839052823) (lf 1130507970812559392) (lf 5839052823) (lf 5839052823)) (node (lf 3326221) (lf 828755799991205910) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397525) (lf 1117015862219309152) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197695649) (lf 8486529200181396406336) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181459491) (lf 134704671424600) (lf 7181459491) (lf 7181459491)) (node (lf 3547567) (lf 8781397864592202580000) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 1026906484061798428) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 126450683002964) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108541542600) (lf 7305604284502109274124) (lf 128108541542600) (lf 128108541542600)) (node (lf 3441003) (lf 972878685722574886) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 909828291207708714) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 7527136367765052981292) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 119853881704534) (lf 15638077641) (lf 15638077641)) (node (lf 909359) (lf 7453232280287582666764) (lf 909359) (lf 909359))) (node (node (lf 7527046286980976582794) (lf 105557411659783) (lf 7969876249829001691198) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 112155823800372) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 1130531059751780372) (lf 6510223439) (lf 6510223439)) (node (lf 2056379) (lf 8560027921910960783380) (lf 2056379) (lf 2056379))) (node (node (lf 10256777031044682629126) (lf 112159515033676) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276699) (lf 981886980462428218) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1103500666968145956) (lf 1794139) (lf 1794139)) (node (lf 3326235) (lf 7969885235038023893014) (lf 3326235) (lf 3326235))) (node (node (lf 2080595991) (lf 864776894657495068) (lf 2080595991) (lf 2080595991)) (node (lf 42336097181763) (lf 981894675970048072) (lf 42336097181763) (lf 42336097181763)) (node (lf 9003074085041039229092) (lf 1130517868967493702) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440973) (lf 7674737335355692335136) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 936849889374634032) (lf 2483200005)) (node (lf 1400875) (lf 8043699245025388494892) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1026940568922259546) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 202317119488048) (lf 8560081960708442816524) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1433739) (lf 864793387331960843) (lf 8560262135479863541828) (lf 1433739)) (node (lf 1450033) (lf 123151745466420) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 1130514567211335702) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445858999802391134396) (lf 1044936278552674324) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1777849) (lf 136348770959444) (lf 1777849) (lf 1777849)) (node (lf 4362592315) (lf 9150485886046581620800) (lf 4362592315) (lf 4362592315)) (node (lf 6510305367) (lf 1130500274902138922) (lf 6510305367) (lf 6510305367)) (node (lf 3309867) (lf 7674566195271317061658) (lf 3309867) (lf 3309867))) (node (node (lf 10625612834976808796176) (lf 8412580074508629049372) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026932878649893058) (lf 9150620998433449492552) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805324288167) (lf 1130534363923857512) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227993) (lf 7674638258362913259556) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1187973) (lf 981870490002604060) (lf 7969930285327948841008) (lf 1187973)) (node (lf 26941055131685) (lf 981879283881033772) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 1103463281961631756) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056419) (lf 8560172032700990390284) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 1116994970222804999) (lf 14026940557) (lf 14026940557)) (node (lf 105564995960976) (lf 1117018059967332404) (lf 105564995960976) (lf 105564995960976)) (node (lf 48933972254741) (lf 1130514567479771162) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326211) (lf 8781695095570539806740) (lf 3326211) (lf 3326211))) (node (node (lf 8043492070650799079562) (lf 119853881704459) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015844126878) (lf 1026926274868330560) (lf 105015844126878) (lf 105015844126878)) (node (lf 141302345375905) (lf 1044931878425788464) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391803) (lf 7969930273233320935450) (lf 3391803) (lf 3391803))) (node (node (lf 15101075617) (lf 1026906483659030556) (lf 15101075617) (lf 15101075617)) (node (lf 127007486189767) (lf 8412724216084984234060) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032805) (lf 8781316788803793485836) (lf 8121032805) (lf 8121032805)) (node (lf 3375461) (lf 828755801064947750) (lf 3375461) (lf 3375461)))) (node (node (node (lf 42334217805837) (lf 918828891312324652) (lf 1044942878038360132) (lf 42334217805837)) (node (lf 130304007577765) (lf 105558888153140) (lf 130304007577765) (lf 130304007577765)) (node (lf 663631) (lf 1103509461450686476) (lf 663631) (lf 663631)) (node (lf 2039929) (lf 6272586620770541846548) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 109960491614280) (lf 14161207443) (lf 14161207443)) (node (lf 170428463464486) (lf 900822185827434554) (lf 170428463464486) (lf 170428463464486)) (node (lf 66526426882133) (lf 1130512368859136032) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 7969786155846221561878) (lf 3260687) (lf 3260687))) (node (node (lf 86322065875085) (lf 1117018061242564708) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595480224) (lf 9150620994035402981440) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007363) (lf 138004682702958) (lf 15504007363) (lf 15504007363)) (node (lf 3260741) (lf 8560081971703559094304) (lf 3260741) (lf 3260741))) (node (node (lf 1351717) (lf 1116978477548781596) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 1035947767908483156) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076801099) (lf 8559982881516640485388) (lf 61030076801099) (lf 61030076801099)) (node (lf 3285391) (lf 7969849215037097885734) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 7453340383171314171946) (lf 1597573)) (node (lf 126455515504802) (lf 8265006130714777223212) (lf 126455515504802) (lf 126455515504802)) (node (lf 58829174317131) (lf 123152416637014) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407076245678) (lf 828755799320117260) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253969) (lf 112155286732811) (lf 8781541996272953114686) (lf 253969)) (node (lf 7449468967) (lf 1026932871938015284) (lf 7449468967) (lf 7449468967)) (node (lf 5436448785) (lf 1103472078725873686) (lf 5436448785) (lf 5436448785)) (node (lf 2056413) (lf 7969741118750436147220) (lf 2056413) (lf 2056413))) (node (node (lf 1319063) (lf 5772050439) (lf 1319063) (lf 1319063)) (node (lf 9224227824150620029082) (lf 1008908578226700346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 101166210785318) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 7969930271034297679894) (lf 3490077) (lf 3490077))) (node (node (lf 253975) (lf 1035913683047710748) (lf 253975) (lf 253975)) (node (lf 55531042086981) (lf 109958277021768) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 8560226086891635212320) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1220741) (lf 774704907143184412) (lf 7231979457584931782704) (lf 1220741)) (node (lf 90067113590792198824411146) (lf 94563772039212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1117012562409242714) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 918836587893719098) (lf 7969930297422576746566) (lf 1695919)) (node (lf 4362477615) (lf 136347495612468) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 1130522263792844822) (lf 1728595) (lf 1728595)) (node (lf 17249018049) (lf 7969849205141493235732) (lf 17249018049) (lf 17249018049))) (node (node (lf 85231410240267290920763402) (lf 123154631229526) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341791) (lf 8265060184905422045248) (lf 4228341791) (lf 4228341791)) (node (lf 745559) (lf 1130514568553513002) (lf 745559) (lf 745559)) (node (lf 3522861) (lf 828753601236353050) (lf 3522861) (lf 3522861))) (node (node (lf 10625756967207516209168) (lf 900805693153017884) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1026932878448541828) (lf 1035940071327039564) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394278) (lf 6051198665889813790732) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391835) (lf 891813892295540772) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 1026906486276390940) (lf 8781623053369664536624) (lf 1138699)) (node (lf 11068262641749675245580) (lf 9150593961442522431532) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724033677) (lf 1130491476795719692) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 8560181039900245147660) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 105558888153095) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 7379562422871689527354) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 1103472079396962336) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3482023) (lf 7969714098252183502870) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 1117012563684425818) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 8265123235300205346880) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214430625952) (lf 134702926594110) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3522875) (lf 7305649331493499338784) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 8265123215508996046876) (lf 2885984291) (lf 2885984291)) (node (lf 126457663258823) (lf 8486529206778466173004) (lf 126457663258823) (lf 126457663258823)) (node (lf 8121032777) (lf 7453160222693544607756) (lf 8121032777) (lf 8121032777)) (node (lf 3506533) (lf 7453277330577507614758) (lf 3506533) (lf 3506533)))) (node (node (node (lf 81000834017453136398098442) (lf 981879286095626284) (lf 1044943977549987910) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 1035933474257109044) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 1130491477332590612) (lf 7449731147) (lf 7449731147)) (node (lf 141303956300009) (lf 7674539170375017906196) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1220629) (lf 1035937874786959432) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 8043699252721969889338) (lf 16711688377) (lf 16711688377)) (node (lf 53332287332425) (lf 1103500666699710496) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227925) (lf 882806692101259286) (lf 3227925) (lf 3227925))) (node (node (lf 103914654638221) (lf 136347495776267) (lf 103914654638221) (lf 103914654638221)) (node (lf 4765294659) (lf 8043699260418551283784) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1103500668712976446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 891813892027105312) (lf 3227975) (lf 3227975))) (node (node (lf 3557138469) (lf 94563771777068) (lf 3557138469) (lf 3557138469)) (node (lf 119310502125765) (lf 1035951066443415636) (lf 119310502125765) (lf 119310502125765)) (node (lf 1630363545429098538) (lf 7010483400919983849484) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457393) (lf 7674737338654227218470) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 8560226090190170095654) (lf 548869)) (node (lf 125905692565667) (lf 1116987273641361452) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012103) (lf 1117018059967332436) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 8560009903114404757516) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293049477) (lf 1035922481624170540) (lf 1044949475108126800) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 109956934729780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448519) (lf 134702523645972) (lf 14027448519) (lf 14027448519)) (node (lf 136904835801273) (lf 7010483405318030360596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10182836931262867980292) (lf 112155958018059) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414164371814629418) (lf 1116994970223018042) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12691900407449987498056) (lf 1103478676735262756) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3277079) (lf 1071957876451164182) (lf 3277079) (lf 3277079))) (node (node (lf 8117414155484147122316) (lf 774704903586414620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624729795) (lf 109956934828104) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425541) (lf 1130534361105285182) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162443) (lf 7674701306558673305632) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 3441021) (lf 8560226092389193351210) (lf 1597587)) (node (lf 7046750245) (lf 7527172396562072010796) (lf 7046750245) (lf 7046750245)) (node (lf 99740291179273090748661770) (lf 126450951569494) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449944113) (lf 8560054939110678544396) (lf 7449944113) (lf 7449944113))) (node (node (lf 647215) (lf 119856096297012) (lf 8781623061066245931070) (lf 647215)) (node (lf 16040468655) (lf 119852807913524) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573321) (lf 134702523662358) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105533) (lf 828759098391920660) (lf 2105533) (lf 2105533))) (node (node (lf 12416458901) (lf 123151745449995) (lf 12416458901) (lf 12416458901)) (node (lf 12685107373) (lf 1116994970223198266) (lf 12685107373) (lf 12685107373)) (node (lf 1126020317460381850) (lf 1130512369261789222) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277089) (lf 8781695096670051434518) (lf 3277089) (lf 3277089))) (node (node (lf 10671579287) (lf 8264979100320919928860) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115943860034904068) (lf 8412724213885960978504) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13208364209916567371846) (lf 1103500669920936016) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3391829) (lf 7969741127546529169444) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 918820090991050763) (lf 7674728336952530599984) (lf 13221601413)) (node (lf 102816082649251) (lf 981879282807259180) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920104516) (lf 1117015860944126048) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007267) (lf 7305766414088694906892) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 981886982677020730) (lf 8781695123058330501190) (lf 5435957261)) (node (lf 532529) (lf 1117012562409111604) (lf 532529) (lf 532529)) (node (lf 6107619411) (lf 1130494776270176282) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 7969876226739257507860) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558611) (lf 136348770959446) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 1008911876090396736) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510288929) (lf 1130507971886301232) (lf 6510288929) (lf 6510288929)) (node (lf 3506485) (lf 7674638252865355120666) (lf 3506485) (lf 3506485))) (node (node (lf 15100813471) (lf 9150503880653881835548) (lf 15100813471) (lf 15100813471)) (node (lf 47834058006599) (lf 1026932871938097228) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 7010429357724455305228) (lf 1908841) (lf 1908841)) (node (lf 3211615) (lf 1071957877390688292) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1155211) (lf 1116978478823964700) (lf 972881985465417790) (lf 1155211)) (node (lf 97318390292645) (lf 900822184887795764) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 1130500272888872972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958565) (lf 8560262104693537964044) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 105560230330375) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 8265006138411358617658) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1130500274231050272) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 7305658333195195957270) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305635340) (lf 123154631311456) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197744825) (lf 8412724209487914467392) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181475939) (lf 114361558278224) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 7305658338692754096160) (lf 3473729) (lf 3473729))) (node (node (lf 15235063971) (lf 8486511165991677591580) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 119852807929940) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 828747003226963980) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457383) (lf 891813892429758502) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 828759099868315690) (lf 548875)) (node (lf 1026915284114751620) (lf 8264979109117012951084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 1008926169741606998) (lf 14564270277) (lf 14564270277)) (node (lf 909419) (lf 7969732107153134878732) (lf 909419) (lf 909419))) (node (node (lf 6346382602072256233604) (lf 1116987274916986924) (lf 1071984267011932264) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 1035937872303685684) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 1130517865612050452) (lf 16040714439) (lf 16040714439)) (node (lf 9187586568371679461560) (lf 8560009907512451268628) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537312389) (lf 1008918473160097803) (lf 10537312389) (lf 10537312389)) (node (lf 105016045559979) (lf 1116994970223034426) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711950553) (lf 1103490771363348516) (lf 16711950553) (lf 16711950553)) (node (lf 3244315) (lf 7305793441184017317910) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 8486276978811053899804) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 1035937872303784008) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 1103509465208782916) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293515) (lf 7674728328156437577760) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 855785096081817648) (lf 1409392645)) (node (lf 162734700544036) (lf 8486403088396713525292) (lf 162734700544036) (lf 162734700544036)) (node (lf 120410282221763) (lf 8486511200076538052698) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317522337840) (lf 7305703363693911605260) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1433745) (lf 7113965579) (lf 8560181070686570725444) (lf 1433745)) (node (lf 12819226791) (lf 7114227764) (lf 12819226791) (lf 12819226791)) (node (lf 123709085524113) (lf 1130511268676403222) (lf 123709085524113) (lf 123709085524113)) (node (lf 1941725) (lf 855785094202769428) (lf 1941725) (lf 1941725))) (node (node (lf 1515681) (lf 7114227723) (lf 1515681) (lf 1515681)) (node (lf 12684992669) (lf 8265042170506912530496) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 1130522264866586662) (lf 15101305037) (lf 15101305037)) (node (lf 3457321) (lf 7010483408616565243930) (lf 3457321) (lf 3457321))) (node (node (lf 1318945) (lf 864776896133988380) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 8486529204579442917448) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777095) (lf 1103512765085892696) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539285) (lf 7453250307880231714852) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 85767678558219) (lf 8560181059691454447664) (lf 188423)) (node (lf 837764100167843978) (lf 94565114232876) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 1117019159479009382) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 7453367388276404027404) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 1035930178205564986) (lf 8781623070961850581072) (lf 1187981)) (node (lf 864788446912544912) (lf 1117015860944044084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 138001058578458) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 7969930269934786052116) (lf 3260675) (lf 3260675))) (node (node (lf 120409073901723) (lf 1026940571136852058) (lf 120409073901723) (lf 120409073901723)) (node (lf 105565935583390) (lf 1116998268757901376) (lf 105565935583390) (lf 105565935583390)) (node (lf 123709890961617) (lf 1130517867491098672) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424567) (lf 1044936278955327514) (lf 3424567) (lf 3424567))) (node (node (lf 106113677893777) (lf 1116978477548601372) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217821732469624815622) (lf 8486484170782192386124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274569) (lf 7674512144379207122956) (lf 7047274569) (lf 7047274569)) (node (lf 3408225) (lf 8560262117887677497380) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155085) (lf 864785690750451723) (lf 909834889216999492) (lf 1155085)) (node (lf 103915460059277) (lf 900825483422728244) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 1130517865075179532) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 7674521155976508391444) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1116998270033264704) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461588500) (lf 9150449853951027707962) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1777753) (lf 1103489671583268896) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 7453250300183650320406) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 125351439925259) (lf 88521223397517) (lf 88521223397517)) (node (lf 7121298999747529801888) (lf 1026926275271098432) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023779) (lf 134705745166440) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 7305703374689027883040) (lf 3178821) (lf 3178821))) (node (node (lf 12013887651) (lf 9150611967044938924060) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 7114244180) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117020816129425608) (lf 7453178237092054122508) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457387) (lf 1044936279760633894) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 936849888971980842) (lf 1138821)) (node (lf 319523) (lf 864785692092792876) (lf 319523) (lf 319523)) (node (lf 15638143177) (lf 1117012562409111638) (lf 15638143177) (lf 15638143177)) (node (lf 7449960551) (lf 7674593209172499939340) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046286980775231620) (lf 105557411659787) (lf 7674737351848366751806) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 112155958018100) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 1130488178931875862) (lf 53331750395977) (lf 53331750395977)) (node (lf 3113076) (lf 828753600833699860) (lf 3113076) (lf 3113076))) (node (node (lf 10604437650) (lf 1117004865827602439) (lf 10604437650) (lf 10604437650)) (node (lf 105015911211163) (lf 9150566947541339553850) (lf 105015911211163) (lf 105015911211163)) (node (lf 6107586635) (lf 1103509463061299236) (lf 6107586635) (lf 6107586635)) (node (lf 3375389) (lf 8560181045397803286550) (lf 3375389) (lf 3375389))) (node (node (lf 4228112411) (lf 900805692213329948) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 1008916274136924232) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003056068993060733092) (lf 1103500669249847366) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457357) (lf 7969885240535582031904) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 3473791) (lf 972878686393663536) (lf 4630683653)) (node (lf 25841543503907) (lf 8265060173910305767468) (lf 25841543503907) (lf 25841543503907)) (node (lf 981897982156300426) (lf 9150612001129799385178) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958563) (lf 8781442889593360089100) (lf 958563) (lf 958563))) (node (node (lf 1695883) (lf 864793392365174842) (lf 8781695121958818873412) (lf 1695883)) (node (lf 35737416622125) (lf 125351037157428) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229322190992) (lf 1103496267982045206) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 909375) (lf 1071957876316946452) (lf 909375) (lf 909375))) (node (node (lf 972878685320429716) (lf 119852807929867) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 532543) (lf 918839882737614912) (lf 532543) (lf 532543)) (node (lf 794715) (lf 138001058709546) (lf 794715) (lf 794715)) (node (lf 3375405) (lf 7969714100451206758426) (lf 3375405) (lf 3375405))) (node (node (lf 10625756950164884652048) (lf 8486367050803601473564) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 918844288368394372) (lf 1117002666804592712) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 5534689831825006821388) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277145) (lf 7969786163542802956324) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646725) (lf 1008892084880637959) (lf 8560226095687728234544) (lf 1646725)) (node (lf 26941055131661) (lf 9150566939844758159404) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 1130484879725854732) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 7453376395475658784780) (lf 2056403) (lf 2056403))) (node (node (lf 1319057) (lf 1116994970222805003) (lf 1319057) (lf 1319057)) (node (lf 105564995944592) (lf 126450951569460) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544308436063486623812) (lf 1130517866014703642) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3350935) (lf 5903651740395191353366) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539944263818) (lf 119856096428122) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581121) (lf 1035933474257289280) (lf 1581121) (lf 1581121)) (node (lf 1153045214430691536) (lf 1103509463866605616) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3440955) (lf 8560226083593100328986) (lf 3440955) (lf 3440955))) (node (node (lf 123708011454609) (lf 1035913683047989276) (lf 123708011454609) (lf 123708011454609)) (node (lf 113263121064130) (lf 8486511192379956658252) (lf 113263121064130) (lf 113263121064130)) (node (lf 7047258185) (lf 5682272791614206427148) (lf 7047258185) (lf 7047258185)) (node (lf 3391845) (lf 7453250308979743342630) (lf 3391845) (lf 3391845)))) (node (node (node (lf 80999653353768227677749252) (lf 94567328809004) (lf 1071964475802632260) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 981890277923356724) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 1130534357749841932) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988130267224) (lf 828747003763834900) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013756563) (lf 1008916274136809483) (lf 12013756563) (lf 12013756563)) (node (lf 170428463464470) (lf 8265042167208377647162) (lf 170428463464470) (lf 170428463464470)) (node (lf 53332287348809) (lf 1130514567882424352) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 8560081966206000955414) (lf 3326223) (lf 3326223))) (node (node (lf 103914386186381) (lf 126450951569419) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933327044768) (lf 1116998268758081600) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 1130512370872401982) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 8781442900588476366880) (lf 3342661) (lf 3342661))) (node (node (lf 6778298403) (lf 864785690750517292) (lf 6778298403) (lf 6778298403)) (node (lf 12101532535098593321030) (lf 119853881704532) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 61030076604459) (lf 8781343810401557757964) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375473) (lf 8560145025396877279270) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 7969849217236121141290) (lf 1204363)) (node (lf 15436406946) (lf 8412580083304722071596) (lf 15436406946) (lf 15436406946)) (node (lf 58829979623499) (lf 1117015860944044118) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040706222) (lf 7010528436916257636364) (lf 16040706222) (lf 16040706222))) (node (node (lf 385041) (lf 112159514787892) (lf 7969903271426765963326) (lf 385041)) (node (lf 7449600047) (lf 1035940071326974004) (lf 7449600047) (lf 7449600047)) (node (lf 6510223433) (lf 1130493676490096662) (lf 6510223433) (lf 6510223433)) (node (lf 2056381) (lf 8560036929110215540756) (lf 2056381) (lf 2056381))) (node (node (lf 12416458903) (lf 5772050443) (lf 12416458903) (lf 12416458903)) (node (lf 9224227824150619963546) (lf 9150593969139103825978) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020867820241098) (lf 134702523793446) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3522845) (lf 8560226081394077073430) (lf 3522845) (lf 3522845))) (node (node (lf 516127) (lf 1116978477548339228) (lf 516127) (lf 516127)) (node (lf 97926090784102505085681668) (lf 1117002666804428872) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616135) (lf 1130517869235929162) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 8781587015776552484896) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1351813) (lf 85771235524636) (lf 7305766433879904206896) (lf 1351813)) (node (lf 90068884478223274941366282) (lf 981879282807242796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 1026943867457142880) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 936849886958714892) (lf 679987) (lf 679987))) (node (node (lf 927837191354318986) (lf 102260219002891) (lf 8560226107782356140102) (lf 927837191354318986)) (node (lf 4362477613) (lf 1008926169741606964) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 1103509462121775126) (lf 5839167571) (lf 5839167571)) (node (lf 17248821441) (lf 8560145015501272629268) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590831888008332066826) (lf 126453166162006) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516155) (lf 8412634137495366893632) (lf 516155) (lf 516155)) (node (lf 712783) (lf 1130517867088445482) (lf 712783) (lf 712783)) (node (lf 3375413) (lf 7674593216869081333786) (lf 3375413) (lf 3375413))) (node (node (lf 10805829789) (lf 8412616103305648078876) (lf 10805829789) (lf 10805829789)) (node (lf 1026932878649892996) (lf 112157300260940) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8781695141208057757862) (lf 6124985642184786214924) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440987) (lf 909828290805055524) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106507) (lf 1035913685531148316) (lf 8781695110963702595632) (lf 106507)) (node (lf 1351106279510458404) (lf 9150611975841031946284) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121510062301325) (lf 1103472078054785036) (lf 121510062301325) (lf 121510062301325)) (node (lf 1728691) (lf 7969903243938975268876) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 105558888153099) (lf 14027071633) (lf 14027071633)) (node (lf 3557187619) (lf 7527136375461634375738) (lf 3557187619) (lf 3557187619)) (node (lf 12544308436063486509076) (lf 1130493677161185312) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3547567) (lf 8560009908611962896406) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 1026943867054456839) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047604256) (lf 8412697187890150195264) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214162190496) (lf 138001461477438) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3350935) (lf 7674584212968361459744) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 8486484144393913319452) (lf 2886000675) (lf 2886000675)) (node (lf 126457663250626) (lf 9150611993433217990732) (lf 126457663250626) (lf 126457663250626)) (node (lf 991337) (lf 7674521151578461880332) (lf 991337) (lf 991337)) (node (lf 3539301) (lf 7969786164642314584102) (lf 3539301) (lf 3539301)))) (node (node (node (lf 81000834017453136196747268) (lf 1008900880973791243) (lf 1071965575314260038) (lf 81000834017453136196747268)) (node (lf 6936768500368374268044) (lf 105560230330420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 647239) (lf 1103472078591655956) (lf 647239) (lf 647239)) (node (lf 136905775456473) (lf 7969687075554907602964) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29139004465171) (lf 109958276907019) (lf 29139004465171) (lf 29139004465171)) (node (lf 16644571321) (lf 8265060181606887161914) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769429) (lf 1130522264463933472) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326229) (lf 891813891356016662) (lf 3326229) (lf 3326229))) (node (node (lf 6936696433977169445004) (lf 136348770959466) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033730115) (lf 8265060189303468556360) (lf 5033730115) (lf 5033730115)) (node (lf 13134604255219359170628) (lf 1130522266477199422) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3260743) (lf 936849888300892192) (lf 3260743) (lf 3260743))) (node (node (lf 6778363941) (lf 981879282806980652) (lf 6778363941) (lf 6778363941)) (node (lf 128106595147973) (lf 123152416637012) (lf 128106595147973) (lf 128106595147973)) (node (lf 1630363545428901930) (lf 7231844329804901122060) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3482023) (lf 7969885243834116915238) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p33849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4776668821319551e9e41287a6a3b719ac16e82eaa3b3094469c51d78d261a5458a8537163947562de85c1091e187a8e9c2dd05d147466bc847d1b0d084e0d38212a39f01a4349869501d605d40ac51cd85c60cfc18451cb8912187a8e4cccb0bee33528e3c489017d47160d48354a387033c8d451c18566187a63dc0eb22fd316e8e08c7b18ae057c62d4c7b82ca058463d51c198fa330c0b18c5c9a0b19ac68251bf8d2a0bf41a651bd88de187a682c2dd22a931866828c6118c946ee05d80bd06a9341612d82571a0946e6064812f19c145561749155061146de418875298c3095463046e5903e1b92879c6410d2e43cc40251b5a1c21f528d9c58122f719048bd87d4a363011404751af903e1cc28d6c1d306f146ae377881d0dc546a6033803b011d469e34a860f1645469634f869d023a468e08c8182a3431a7c34e803b007a061a64fc485193d364623e84811b211b5e3c080a90dae1bda8c0c6f3015145de1be917381520f343798d27901e1df2684c05100a6349a64fc0670d2645da636c38109da0f4a4c4c02504a1084e0349172801745b4005821323011b36669913319a91b2601f91148d8b01b424280be84271e3410982af0d3e1a7434a86930d9a0d5410d80b30176062c0d4802903b607840c2843b193e1b146738ccd18ce342469a8d4b02c2146412c89888d8b013c66f91a10d8a1b2412a825718c11b161498cf718da3354064816109061b128d0c69f0d3a06143498c651a0a332c6728d3d04b6058428c8988993f06ac0598213193e328a005c2af22ca002a8c0c69f0d321a548c081a506f20d328cfc80f0e094676382880f0de5463e20185ba99bf01840318cca8e03207438046c5809e1b12005c00b08530abc10d400b8d3e1a6c1578067233a0a048b6869d0d26006c012802922fe460405680bb03160694049808f0876060c21e815d001606ac8cf400b804a45fc0ed869f0d360abc8ce828100c60a648d0804f0016337c6668d4b01d2120c28c85f70852463c09f47118fea1c4266fc2550d9204a46b246c98532018c349847d0bee295411f87310d921bc405480c90a32330a005cd09198a337c68880e90192002a8c0c2af2301468634f869b055e4674140869506aa327e012917f00521a4c05d81ab0876329464f8c97196a09542fb851914a9467e6518ce51a6a332c69e80c905260184074800b89061464005519d8d2a07a4128519b840230628ccc16f2311465e2f28210a32b207c386478d8d3e1a6c34a8285051201ac155878ca3270a243c6c1e304a11de640e87788da3207c378400b827e1c3438886c90da21bc43c680a9001610928c8c1a50d2a0a941b48350a31f1c443fa878ca31b1c840db518b836a45c605491710e41462634a8693230f01a40ab51858d3e1a6434a834d23070d5415283788d9b1a540d2836506a11b1607480a90dde1bc437986c50d921b34390870d0e0a06dc09f85350229460634a8354a2ff06a43a8517d8e461bee40f86faa2f720c440242138d2a01ac1095179819636aa8bbc453086d1fae41287eaa2e71a54349917284270aac126420d841a006c109517580d245ce078815aa2e32074377516f9b3a44cc6d2516d866220ba8b5c0ad22d302bc1aa5167855e45960f0821a8ffb18bc36ec6dd0ff9458e34d86550c8a00fc0208598a2c30e0c1ed515f803a00a41054c5380824402417cc5310431ae4370c82f0dc2204641086968ea31a54349834f80d2056a1a6c34f01720d3236fc6df0ea11b6618487530eaa1b8436c873f10221d341748679044e0bd28aad1550ea507b60f581ed0cc1073e1968533039d4576041846ca2b7204c3a0c8250e8145660f3802aa2af1d843a5c8310e951d0e16390f88db71d0c1ae86db0ec94556418873ea2a70bac891c69722461d0a8a8c61307924302404c8090c811eee38c87a9902a1ea238bc7bb10621c5a8a7c7a5229b20c43dd514b83a615828a4c695063a0c7c172824aa28f20543a15145804a009c2bc51438a66020c0e88184839f073c0418184a2830cb435a513f8552092a25dc4c109960e7c00a876f103a1b0a258c4b1016212ea89ec33705e944ee33484f3097e135a89cc019004e0eda89bc1e503c644c289ac31d226201ac0f182ab049544161c39104a26701b4245838708751a4635d869086431a541938320a2631a54190512f86561ad2896c77f22571fd43835129816e00aa893c6670b0a449634b87d92247205441341e783ca079c330512189160f5a88fc6890ce20f7a88ec0ef09a1446e35e8690a23319c434751178a5e11b288ac41500b5444e3368690a22302e40ec510f8be617b4338868d0d321982886c0d900b5442e208805aa21303741b582d4a20f0a9c310510580da122c21945558aaa154435a43fb890e0fec881c38307b143ee24390faa203036c205805aa1ff121c20183d8a1fb121c20183d6a1f7100c25c50f98d2e0d6c41188250ec543de299832f0d6943d629986b4a1e720c441050f1883e17fa877c6650cf2160440987d7904a1f5a876c25f21d71a5c39d87ff105143a630390e78a5e1ad2872c41f0a3512be25384af017d438e35c881121c320c441740f981f2055286fc65b0ca217042dd90dd8562086a33dc6650cf5436e1628634844707a41548222a1b30b1412f50d7843208b233bc6650ced435624c849f17b5) (ReplayFast.packedGroup 6 0x48dc6da840300b600f401d91a118b6278258ad23f06061a4c34a8519162a33042fb8d3385e634ca589cc77194610ac5898d79105e17dc8b1c51924d92c4e5918b13221334a41798cb4962731dc6518b130855268619b89a096270c0c5898519234531de5918c7699472c8c6518cd1198e325e1798c9699472c8c63b91090782123c8aa82a70d3a1a4c34d80d9017e019c2348ca31af248dc6bd926718d5328e34986950606231c46988bd2472107c6515109a2aa0a9c66f8d09241e11bc8b18d791a4635dc6558d7b070213b428c8d5f04320f4c92c910924d1458e8aa830322de458c8d1d22d03aa2c228b7c69d0d3215745849163a4721464651c2f31a5131de69c8d1905e6328a591c11d247649ec2158b2307821a4c63b8d7919da48dc41785f71b6a100c8d2927f13c205846354db599da1a7434986990aba35ec2a48c3098ef10ac35b830307821a4c34a8d0322de367420191a524fe26940b08c769b3b1a7434c8db49647047432686550b8a1a7c34e86951b3a35e46918d77105e496c2d285f7164604ec8d189f09b3b48fc589c6b70c9a19542e280d90d3a1a646ce85191626458c6dac55d1b561a4c34a83030d6e2c442a48d0296271a4c34a83030d6e2c4c69985a31b69458e20a85ed22c6016a93dc11d24f6483a941c519161149a66bd80cb19d948ee934923aa4ff00ec8865269823a455469f82a701b2332c69e869d0d261a64672927b017e157428c9268a4e749cc14b82951a4549ce9398d38a4f749ec93f52818a32359293fc0b124fb0a9c16a527b8d321a7c0908372a4f30a941aa527588de11e49118d76a4630d640da4cc1a4ea33026adcd4b1a6a17dc6ad5225a44a48c469a52778bee34fa93ac5f7194549ce14d8d18a4e3056c937c02523d92626034898902b549b6691882f0d26195432685c51aee169461c480390061db43b58360a45b0cdc916526b9af6121c6bb52698a92252a933c4411219108e1c08422a4c71a4c93152659862305629c8c1496131a4c34a8b110a722c22931cc150c2e0f4211dc4930d3a1a640d785490aba08ea1a0cced052e339211dc6930d2a2c44618823b068234e292dc82f1a461a4c32a864d0782496a930c0e124b9497e40f8788a4bb01ac15080be886f01b421b4c639a324844631525b8b8a16943078c38a4b31dec3be881f101e1e2437984250152110414a925798d6484469c519d8152467408a525581a64942929c693087701b421d5251854602fa637cc6f242234fa911c2b12445493e151861ea49b02c405e82d2a4970ac430f524985220a6c68d521185424842923c59d043d469e3078613234e04ec4f8524581620b52921c0a90de6203c3be83cd0b3a186a920c48d0c3d48d634a806b055a09440148693091a10ea6c3c2ad0c3d327e3498cab1b0e35ec63584ed193e48d460a523f8d6e369291eccb31a7635dc0748303028148ee90f8d388def1bdc05452398a3232d28b7c51922dd4726660847d1969090612091c8a2df1a4c8b752378d2635dc89985191af148d62fb8d78a39334e414c8d869a8302b405c82d288571b648e48cda884717dc2154241852e3502009c297060600440098141084609026c8cd911b3a11e46d252338dde02a2918d225052234e2366c69308f611fc366522f8d2611ec23f8d79226635da274c4e921e5201e41288070c8148b63498695067e2b92915c53d15c548a61c183b6a44f02ec05c861ea3b302e4059869503b6077c8ec5225852e0a346a352238b72188a6a0c29f1a8148861ab82d4a43f1adc6a0521d88f602a290dd19f0e1d2bb619b8aec8da3005405486d10d8d48663e58734a413078c9045217817a12e23b9c80f0ee548560f182848f031d7c3c0521386c60b52908c0670d2a09a4126520f854e187a8d5d1ab015148360f1820aa4171bc4054478d80d61e32904c69500d6099c12751d58caa19348ea423d860608f2903c2a506a147e605c91f8a40b018c11e52038e5e205a33cc6650cf14806152828082af01a434f869d0d261a5415182cf015a034c0ab91ff8ea203ac0c451fd857e0d823c6c6950f191d564128754a3f7467c39251f9815a0b528f3c69d0d32479a8fbc0dd05a947d63d1875f0dd947ce24391f187060f5a375c7350f961baa8f7c2a305a946c603380d304e646c23c6c1e90552094236cc78d067e1b628f6c2a3043547ae33c91e18d2e204c4128822a3331d14397c7ff0e5d464600c803b031205628c2c69f0d3204940948372a2ab0a9c8e54b0d8546459236cc6d90f1b1a4c34a878d16292c164d4810316091e3629e8b0c8ea719ac16e81fd22a91b668f0869505c61d4c0fa86d9069a31448aa8a7e8db31d4c36c8d5f230a333c0d2919122fe466401280190f1a082a8c2d1850352333a8f2c5e30b791b6634982fd23ca1b648f447bd80d21a4c34a815b02ae1a7c34e8025003203ac3de820aa3cf151c272855b18391ef613981888eaf20943de475385c6479c8f5866b06121d4c3ab8831102a1cfc3a782e905ea080410c91e50c8a195434d91ef23da1a4c61c853d184d47be3498c350a7a308a8f6c5e30b2947ae34991e9958a14f455d51e78cca1b648f38679102620943aa91cca3cf191432a869b0b8e176c2ca8ad28db3199417186d8a3c30b8c8f051e58d26478e61e853d18554786184875310621d848efc2c706b5)) (q (ReplayFast.packedGroup 6 0x14c05486f50fea1f2469c8c510d321a7434986951af6157428c85491b6a2c442a085f9060a13a2009c6990d3e08ec1ba81ad0f1a004c6a58cf71a7a0d641818ae4802706b411d86990d3e0dd4009870d0efa0c0c37880db0f1a016c209878a91930784108478b8d320c0c34e8c6d0ab6475c6ad85f706b2340a3bec78d243d1cc6238847d1b551c360d6823b0d321a7c1ba878d0026325c4e24013835a0ac48e580128de31a74349869b0d2a00f401d91a10082316c23589a51352107c4d14013835a31bc158823b0d321a7c1ba81970f1a489466f924b016e02c405d8a0d138a2324673803b15fa1bc4379881f101e1c34398877d0026186c3c68c6f119216742d8878b07c2016a3c5c423079a36543158d9a8f1345e4681442388f211c46ca434187d645ca11dc1ad0f1a337c3498199068235e469c8ced01b211ec28c823b105e09042fb89531b6a45bc2498d7708461e2c3c4880f103e1df437880a9018631ac64f803b00b6048c1f08d7f09c6498a11dc47b19da1e348aa8c6f1af649a46bb823b0a92014c05486f50fea1f242a084ed09c632ac0918d7e868306b43c683411a7a0c0c91f8cf70d3a1a4c34c869522aa15746cf8549162214f45854341835a0d0406c82a30f1a1a7c34d8b0d16123174667c28705a5317606c82a30caa193401d805b082a100c2dd82209613325c90f4341835a0a8c06c82d50f1a45541a08ccf18de23245848c5c86830a5c1a08d3f0a3208ea667c2a323792c2634c869d0aba1e346678b091a7d333e3c680cb16123392464c6990d3a157434a80531a76365467a83030a922322637c48f244531760cc878d19be02a4378881f0e621bbc40e879b0d3e2c3406c915505461e3466f869d0d36187c16980b704a60a1c037803b00b646141f0818323da02440ed843d047a31bc6728549094106b60d68c5d0d9b04bc66741ad835a31746688cc72492333466180c919aa01940c880510d9a02a4377881d0e420d6468c80db044a08a466286c919b1346666180c919ae15240dd4c5d98ba367462e81ad1af20184676818d1a3247448c98d5f1a8e33b40648d2300a20a3c05486f1103e1cc44178d3301b610548d1805b1a72005c69a51a3851e1a7c34e81df0bee08fc129825718d62c4c8d45193905e351c6c2c6271b0934d606d869f0d361a5420a86c900b6006c01d8289049d34ce4178d470c5235ea698c2ad0c4534a601f805a9a33182c628882095db1a541818aec98bb31746988da49a1b330469985f705e63462636c6930d2a343262ecc6d18ba48fa688c06b0d3e1a6c34a9193049931b66888da5035a31b4688cd350d2a0ab4035825103c606b462e8d291a9608946884ce78d3a1a4c34c869519ce033c28c80bf091215746a7854916ba0cd458851638806016a69ac1ad1a6234d46d2c12f1ac934d669e83031a961a7c34c837519ee0d64572c6930d2a48ac5724d31835a31b462e4c678d3e1a64097837098cb1bd40544c5d835a146434c869f06ea48b2506c69f0d3a1a6c142818518ca0c0c63385190d261a545728a0d06b2095c62e4c678d261a546738c6702c214644d24c658d2634d46328ce502c20d6428c89b09a1b14645724c6d8a3204bc34f869906e248b257ec9df1a9e33ec064921c93bf11c405480cd0196339a4e2c6990d3a15743498d3519ca34fc1ac85190a922d720d6c9c5035a334491386b719b506b64e280b901661a544ef8afd1a4606b469c920904a2343465182271b0906b657e8c6d105e27146bc89df0bee34c40d64da3870610041ec41ad835a36760978d5e9a6302b40d1916e95db17dc5764d0986e60b5264bc5190d6e3672636d22713893166286856096130c0c94149df80c2271405d8d09241e364457e8d791a4620bc6bb91d9070216944ef8cab01d231642fb8d3924ae482468680311611316605d920f22c52c4e094818293bf348c05d920f105e35dc2d2864d0caa171434f869d0d26068c676851924da17dc69c9257242205840c289de95fb271457e80bb241e48fa57ecafd138a06b428c81c524592bf64e2869f0d32068c09083730a3248b24e2c9c5198e334462c8c96938b271434a8b1300d60a841288afd105e036405f8c6d0782328c93586251b0931b6589823515fa495c9048d0d0062348c02889c523a220bc6bc80610d2a01ac150825103b635dc1c085a518b232ac0748b09802a1b1c40f877b18d92bf64e28695162601ac150825124222c246318c5919462bf46d18da50c4a367a57ecafd1a660bcc69586251a61328e06c801b18ef101c02d4c6381c2121c05f4b09938a48fc34a8b1300d60a8412889c501b202fc248801b0a32016c257833f1611316634a8b1300d60a845918250938b1a54589806b054209444e28cd1198e2c8c64b49c596263164247869b0d3a48448aa84690d2a01ac1508251046a1a4c4e28d791af6495c6bb8b230882146465584ed17853166150861e938b2c4c03582a10d2a094459191090c9a483c058869b0d3a48448aa84690d2a01ac1508251003608d434f86930caa2bf428c922d0c36016c2e0918508220bcc0c38c831a4a318c6958163088a271257ec69b0d3a11a43498695247232e462c8441067e2bf2591c025022d2c568d5807a96272c4c0cc819f19a12c4e5918ca3085631dc5898b151af220bc06c85f71abe04bc8b7c3c10d26) (ReplayFast.packedGroup 6 0x65e0cb86d8835b14e452341978d26469c3098c3882b71d7c3c841578dc602a640e870a802702a46b280130152357a009c0130152055c0d081390db2065c3c686930d2a01a40ad802504360ac41de41978026084c054830482af004c0ab80a90426357c18281970f1a48920cbc01302ae02a40d6842b0272084c36c86990d3e0dc4034869d0d261a6c34a922d08420c143c6823b0ea2056405c80ad043607841408093031204ac0cb864519d508ee21582130caa193401280eb0436087c09b80af0562016c20b823a835b004c21580a904261a7434d8241015a016c27491cf035a04da274c69d0d3611a4880846a8483004c21580a9042601a434f869d0d261a6c34a918902b603ac0c48137019e016c0d6c413081e118a054c12f02ae004c09c80a90f1a48940d691dd1af233b46a3804f031e04a403280c91916039409a8d7f08f609020d6c6990d3e055c1ba801304261a740d68d4b19ee32d41ac81351b42156c272854716a506b60ab80a90f1a489434c869f06ea004c2158129026a065c027819b035a02e4056805b07c211ec3228c7d19fe039427284e88c8b1a6434e855b033619140648359009e019403486930d2a17e40ac815d2315191634a8d5309ca151c5a98335161517e6012821a835b004c0ab869f0f1a48940cb819b009e10ac034869d0d261a548c4815b0312038c067805b07c217e40d6864509d3045438387f50dea1dfc2749101080633c467a837f079519162728cfe8bf311bc05f82b10e62100c6c841ad802646240ae81570f1a48940cb819b009e01940d680c906b2462a0d6c0130d261a54034815b004a055c3c68d5321ba356c8f3419780ca055c3c692250d321a7c1ba80130426326c6528359035a065c23c91c918de32ca0d6c78d00a6239c6598c6f198102a60ab8013042604e40d680a923ba35e46918ced1a8e063c094806501920a3c64580e5026a35fc917824189ca4672054c0130426442400982130d321a7c0ab8375245a492409c86d9035a01942108135032e066c12080ad018217e405442418026055c32686990d3e0dd491681390db2108409a842b0c8a016c12084150d120bfa120c213035a49240328197033613a4379880f0e0a09040cd8213035a01a4349869502b2038c179811509ca34ba2fcd1890483057412044e980ca277c0548d4f019233ea120c19b0dde207439082f31a3633848dc9230832f084c64d8ca5032203241ac80a90dde207439081bb0a8e32f20abc197002601a4349869502ae06849384157832e004c0ab8d7902721e3469c86d923da17dc012882f0ea202ec9254157832e0a8c3c680130d3e1a6434d824106e6055c58684e1850e0bc606982d48483065c15180130caa19348f68221003600940148751015a016c12090fd22aa10542dd42418026065c8f680250ea2084c09c86d9015a04d40c580bb0d2a01a434981590d3a1a642ae824119ee32d46d0854709ca0cfc585424182ba0a8c3c68213249e0904660804f05aa0d5c270873100ca0bc48c544e199ca17dc68142f18f12032c93b41978026065c6ce8213025e0c120cbc013032e35e4034869f0d3a1a4c34a82f124220a84128802502b206240948d5e85e30194676813923ba063c6918213035a1b649398d390bee17e441791551af649a423880a90de6203c3828d5f031e31440948135191635fc072811505e2138487943bd9a6e17dc6ba419780260364034869f0d3a1a4c34a819724220a84128802502b206248c282d4832f004c0cb83bc885700f4034869f0d3a1a4c34a9190877b084c09c86d91a1a44220cbc2a70026084c034869f0d3a1a4c34a8197242209440128159031204a4182c3bd1951065e153801301b21a7c34c8197060a34221dec2f31a410c16109910901b20a9c18282d301b200ec02d81350252455415382130c3e186c05d91d52312104404683bd08560bcc695843f1a4910ae34c869d0ac20bcc6958c831a5e349426a8bbb0a963382211c20121dd0ef634c869d0ac232e464d8c79197a32bc2a584d5087e2eea182c0d9054e1a7c34d8cce832f065c00941ad809e014465041978f7a02ec9074013835a1e34009842b032e0ac48b28ccd0562331430d822b0b6233620cbc01319aa06b43c6842b18de334c1c0847905623344665829719be45541828cd719b20fac0cb86cd1985065e02981910196490a009c1971abe04bc00941978026065c09792812459065e009819718cd08ee20285ba838b078486e419780260ef411d812f1aea065c5768d64832f004c0978d65035a004c3c6823b0d3e2c3434d8423050e00ec08e80dd23da076c151822100b6019c0e581c50122494421e846f07aa065a211c0dd05460b4a1dec0131b4a06b46379155002603741518423047613a401d811d077a10f48f681db05aa065e0098297032e06b43c68cdf039646a4129823d0e6a1f2c389878f0a3248f41c0842489d30374151878d0d3e1a6c5868cce877b195432283050d362c342ca8c6f22aa037402d813123da106401483bc860b0a8c2d8861a847706b4009878d025e34da009c1ad0f1a337c34f869b0476004c6bc8d471a720c1441785f709d2036c378805b007a00fc01d91a10502318462d89908de320bc6a384151b0913a60098d79035a1e3466f823b1a660c1615891cb24ea33b40c68d4701921e349128c6f1aee))) (q (q (ReplayFast.packedGroup 6 0x464600d805aa31b069c0788116a31717f48c4c331046a0c6a8c2c27905af034c04942d185ae02bc1685179a28e1d92810c2390c1e40828b9c533011a06228b7c55b0aba143425a51558bbe176456a513f86f206ac93c513585fa1af40ea837306f20a941668355017644d42878690a26b075435e867f0ab615642978415096944862b28580a23f12fc27884d8a23716a488cc7770fa944562b291b2a217143c298855aa2131af435a51018c1e1ae287dc7911a8d25de1558352925b019403189771a8e1e4449690e98cd21c1a6dac0d5096d36ae35e8da585fa1a326d0c71f02d1367e2bf87b70fd90efe3358706876b0ed400e83be9b3b1c1c36e86349b371fcc39e90d89b2b03540494d91808e115c6c2c385076d35fe344864f0b2935ee16d874905d135e63cc870c9aef12fc3d384d69aeb0cd41854d6580be018c6864d5f8296061a6adc8110efa17fa69dcd3b1a8d354e35f85569a9f0b6c19b82f69a971c1c3c886009a8f183c2ff4d3f83a60dca69ec52d1a7134ee3be87929a73052c2904d378ae600aa69ac799103219ea699c7a909b134be15583509a570b1c31a4d258ae615c40154d1b8c9e166268cc3270d6907460e881c3017d343616282609a13040c0b44d0389ea339267fc7910e0d33ee096818299ef204416e91b7061933d68f0867699e30b741864ced83c6092a675c06500be3382673c06500c63362672d1e10cf5338624d844899bf018402f81b302cd33662b3860099af130428d4cd185560c5c8e24ccf8f161c6a666c06508fa1e1a0e7c533039e0cb405f80670309331635886b308c5330e1c183fd07ad1bd62d4878f0de927160da89c500ed33060238090997b1b943bd4cb98e021b8a65ac16500ed32ce3378210995f031422180330fa132ae2988188995300ec0484ca5854e3286244861c993f181c235455f8a1a15662af86a50ab1326e03b89c5036d325e06c87e18082442a0efc29503be1f82645c03f082e016a641c2d3017a12d263ec6b70c6531e605682d298df03841694c6d87160e243304c6b854a0d8c6304c67890e0f623f7c2790fdd318607082d498bb11d43c34c51835602fa61cc363059d2c56380918c9623105c09b436986d20a948fb4b09854a0b5257ec349017d2bb62a584a095cb0df41e54a0d809a0eda215c1ab0855277e0db8079138b1b9439149a98dfa1b9a4d2c6fb0211268e16e830692a7111403c48e7815e02b41a5483181b64452416c029042120ae24383d690530ba43a0876306b5209e2a581b6904b0454411d12b0d9d09f624384b284f709f413d86b4903f16bc310481da36e204240ac713087a0e82407c54709ca06dc8fd8114901b1e1c8c6480b85661882404c4d50211201689b820a8fff1b5439f47f586fa0f323f7c46101250a0e3b5869684ff0a0c358827e82fb05f404747e9a24a160a3f3c0e9031a1b8c37480a90e4e04f40da830106ae0d2a3f2c38307751f8603b86eb047d1f6e34b876b06b91f6615983528fa71e5c38647d180be2c5225dc4c9097508f6031823c8f9b19b488f47cb8d2a44d23e4c0490415160e3338582827b018409e407b80be01ea03fc05f00fd08fe031823e827f018409f414180c205021e7c053079d0f3602983cc80ef017c03b442780ca109a1e5c05307950f4e02983d287a3014c1e84115809e0452212c065084901e602f807880fb017c03e47c38936111a176c66b05d90bae33582ea85df19ac17744db8cd2136a26fc66909bd137633484dc89b319a426c42e98cd60ba226bc66909ad161633385848aff199c2bf45818cce16023dec81510111ee640a87e48f0b20543c2474f902a1d3a396c8150e591ede40a87d88e1720943854739904a1ce2365c80f0d951ed640787b48dfb203c37e4787903a48ca361c81d0d851db640e87868ed71db43b5475d8eda1d723a4c76d0e911cf63b6873c8e3f1db438f47ad8fa61f423d1c7d30f851e663e987ac8f2f1f4c3cc471d8fa61c723c8c7ff0fdd1e3e3ff87e68f171ffc3cb47898ffe1f6a36ac8310da91df641887e88eef20c43f0475f8ebe1f323b8c75f0f711d463af87a28e771d7c3bb47358fea1f22398c7f50f6d1c9e3fa87268d8f207c3634713903e1dc234bc82d0d2d1c3641586968e17208c34b470790521a5a382c8270d2d190640686408deb202c32046d5900a190200ac6d500291b4e36980148d9f1b3c00a46cb8d960052363c6c700291b0e36180148843063421046f38cd6474a378c06b227d1a4633686908ddf19b488c46d98cda446a366c0db21f510ce0368432812f019c04b409380ce024a2cac66f0b2910d60368434887301b421c425180d60942124c06b0491092e035824a849b01ac126424f80d6093a18ec69506391a2633686888a431a4c29045238d26148a292c6930a49147e349851e8123019c048408f80ce023a04ac0670129164e33785928b3719bc2cd45978cde165a2ccc66f0b311a2e336868a8d1f19b4347468d8cda1a32191c69506450c7e34a831e86371a5418d40f980d203e20aac06902a9054e034815282b301a40ac45278d26149a364c3872241191601f910c89d3036c364442b8566471a210c06101ce057c09e43bd8d821ad21bbc74503031ffc39d417f83021acc0bf436f8c0e0a02182c6bf065643a2120c60708c508ee35286b306e1084e1bb86a706dd) (ReplayFast.packedGroup 6 0x2ac03680670046005c03488771136148c43a887b127a2144490852b10920edc259890911ea01d41cb84971ca121de422836510ee250c49c887b00d601a411c885102763d0a37ac2190de921de1968876913f126431648778d7a0d9405a80b301560d54169837090eb01b4034852d0a452116422832d06ca1af405a80b306aa4962422c84510e714e429e894a90b702d4426c0210435211603680690a460d9444d80670046005c035852b10920edc42288f91102216c4948911072e01d4710823912cd212635e85110d19211629583650d7a226c34684ef108a21dc43a8669097e1c343cc84d7072e144443948458a560d9435e889b0d1a019c0358849108a2134498807504723872422c6691af22112424c52b120a19a438687991092447a44dc06d00d2194429348498a562124081889e908b12fc278911f09ae144444d810310920e5c422489b913e0e5c44d49018a521494328883f8a1e1a3241ec5fd0d8e1844905433d83aa04da038c83d0cca01c4183c2e304770cfc183407180e2259c498883d06ca0cf411d883f00da019c0348901122a01d46f385231bf92406332870b102619ec35f84ef0a0224040ea890d89521582453d0e10d710cee19f9020861b03f426e423b86ca20f4038833d00da01ac74185290a5e0cec11c823b10aa229c424423b85c6199411c83070d2e0c34198873d0476243219dc83d00e20d9419e8e830a5e14a4431806700d224546fe833a9d07216c743852b129604ec4b382e31d053a1e1b2885b122201d4033806b00d238747eb8de6867b341419e48a7883e4052320c64110cf1e6426b407180e2219c2a1833c90d714cc23448678cca2284426433d85c619940338069065a072c0c2817f0a5a03f48a9886680e320f41b28f2900e108ee11d8075056a0982038c66500da019c02e806b00d21c2c409867b09f201c44a1433b80ea379a038c2e304720c1c7a18eed1c3a405419e833b00e211ec90f483d86ca21dc743883d00ce007c00b8069114e220443581110206075473bce851cee05846e24e87865a34144408e870982496c296887c9d0f13fc036806700d219ec40988190f4e1eb474384d909ae06bc07e854d030e14cc43a8445087e38f21b2c2fd1dde0d9292dc06d00d212f4260852510f9206e1758749103619ea743c06700d206140bf852d01fa1d4c43e4e6b9bf23a1c1818e6aa47b019c035828504fe181493952338f121d128f0c2db05d53416196806700d2341280ec0fd030d36866d086969cd7019c0348e6b1d0d3f5e11c86651bfa14a492d8ce49f5f448c379490d909204ec486483f907e07f43798749103639ca741c239061939d62b385809bf301ac73a8df902c2058c7414df99cea019c0358dc102be37e279dc0b5016601b41aa80129ddf19948f08e738bbe19e26fed23310c5341629881d30309229e33288a189fe3392433c6651152228491e88a68f9317642c04753898213621b2c8d91e521d4c1b2886705c602d40598067128e24d493188b302060bac3a38799223e25b40ea8355067e37f21b2c0b50042341410d8e73065a0b8c033806b00d21abc49a866906ca223c142836b02fe03f48a988b286cb14b44ae8533123601b4033806b004201a412987c902fe0d944bf8239083e3bbc80e4d059a0a223c73985330a5a246c4ae806d00d622cc4bf81fd0472107c7d74eef9dde0bcc7eb4ed785d61ebe3a487ae9ce70cb4033806903960612682c32d00ce01ac034827f050e0dac35781848ea739cc6828753116539ce68280b5004201a476b821b1ce607f44594ed784a6005c010820a9a0b0b8c05a8021111e0cac682821b116619ac76b81f51db3448c1744ed780ce01ac03482870c0a25d41008e739e760bcc76c4e6b9ce60bcc7358ed702ca375a682c32b00ce01ac4598d0503ea0804143860512e93ca6059801f022d39ce03380691e5239cc0b28de299931c1c36e862c861b01ac034830d1992207293fccb3050d49ee11c830d0bfa1e443ac47fd8ffa1c1a795c7070f1215fa73ac06700d601a46f28f2b02ca39d293bc7910bf949d605a80ab05a949ce00b8021042149c667f85fca4db1c1c36e8632a46704ec4ab4f2f8baa1602743c06700d239e673c8dfda4663a1c0b18dfc9cf339e479752378e9248da935c64506f149a625c8468a4cf0b748a95263803e005c088525b926213fc4b3525983960dca92bc06700d214c4927c1cd0309492e0b2815f1be149263de8834a48702d405582d2a47f1b74383523d89fe1304699cd330e0948ee6bc84d6a4731acc1bc5237903619e273cce7902ca37a2919c15f02c2371a917c1631c09231e29b88c6a45b011c049522b8c2e2082183c239102246dc18341ef83de07c433052258cc207c4898522381c212da90fc0e923394876032847b0f0d4846021920f81a609a40495209891e0f72902c48709690926150826703c609228f3ce43005e3ad28eec5670b0547668de80bf00d244c28ebc441087e37228eac2c521f1474e31791d18dba205a78ccf171e32168477351cf8a321092375c25700ee1bac90251c98e221ba403c51c58f5a1c32404c037101146f603582ab017d46e607280e91b7146ce07b834ea33b013c8ce51ab832a04f490d8114a353077412c9204a34f02c4057861ea34b16643018605012d468e240859f0799464e05e80b1043a)) (q (ReplayFast.packedGroup 6 0x22bc97488ab00ca017c22487930efa4b8a457d2e911561cdc314866700ca018c6ad88aea5d31cdc30292e7858221a2971cce7115d20063cb88008e6f22bc30792e30e6e21a2972c7f30e7a098239bc06500be018c13087370efa351a971c605115622bc67385d90fd61fe431752e18b9607fc89052df8546088296ec4d502154b6e0128019042105f6068817ca5b3078410f52d78cba170296ac37d079d4b4e2468d30a45f01240885019a106423c2fb90189e6f0e748ee4df39be648bc79b52d181c203742ac52cf8bae173c2ee8c4aa59b184c3078bb2a597036416a52c98bc2177c5d852c798160e745f152c58b92175c2ea8bb4975f2ec42e68baea58721ec3174ca9819e32a2960c57700554afe1bf843f08494af61aa8353064a44c2772c5af1dc91bc60f486f0931b4af44c0820113194af60fe81ff1335186e0d583528c33186405e861aa577184c35c88350e9e1ee417a863d0b51446e2b291210c26446a90dd21b02814ae616d90f2a56f14cc0c4529d82ca4a7295ac16f01214ace26084d693bf00bc4ef52b1887a0eda8e2d1c50a994abe25c92a98a9e4aa2956c18f01924672955c20b0b314aa62a986b4938b059406189c49be705940af8df2a54f0d842a692a58f5a1da2951c19d254313b408a529f889e0eda94ec25b00ed4a6e0b280c300f14a66017816302114a5e37e870e82af00dc0ab49df82ca277a94ac44300f126a601780c3135147468e8862ca527096c03d52918ade164a947c5410ebe1c222d3c6130b4d4a36309928b866e1ae2944c32902a94a1e3a482eea50b06cc2a65283a4661612940c18f037549fe3bf8d27225646040068114a4c715bc2ca525b8be617c42b785989e6715942bf45c38e820bba2dfc5c30c9e16fa4d4c1651351380692d8f3302c6380292dc16502be37b290fc607011a11b28b9c195243d456e3a082e8935301e44d48108a26b07f476c4fd386523f4a65eccbd00f144be30286b4a1eb1e6480ac4bf09ad20a616d88289feb1ffc1744fe1a2423f7691982e89fb3187c2e1483986b61dac41c4fd7865e45ca7e9c52d0296060a7dfc32506e93ed629686b49f5f18142cd4f438ade17027a0c6ad24fd3a0e193831c82af031c0cc81630a32254c0ab8e829ddb0df41f283ca9dcb123c1ec4e87870a10ca741c0e702c604fa0f6c1ed0435388619490f49c3b14640a046eb851a1baa6fec38f0cc1367e0558385009600aa07ac0f5022d25e6067805a929712341c784349287106c291493f83a2241249ec7070f2217ea49cc7910f8124c63be873e9253087401080be8e2f1c5c0b349218d2a0c9435a49158d7e44ba488c39b1213159c2bf49058a621572480c5d512021e242c0863d0cf2456c1764901902e19e247ec1a5237923e68b682b30c3523d610082ed0e8a1d1c3c487990b0218ec26c45838c76134c2c148d38ff218d2461c6b10d5e06140c18043012521de2b78876917b1c1c3c5844c9173183c456c5671b3e17ea3e9c7d30f85224e30685690bf5222e1978607011a0a12439c3a9076200aa318c33706b90d961b882b50c5d083e038820f0656019c035863106ca181414388ad03ea1cbe3358fae86cb18c4397807106560d9449f8873226a14e44b1463186ca01c439786bd065602ac033806b0432222c3028631050e0c1c645868c911708641b2872f10e618c605b80b50c3a083c318872f0042086c79480b300460f7c1aa888b0cfe0cfc7728ff91fe63fd430684e71285222e03580691fb23d041818ff690e71af4183868d0a2217b2397c631016a083c038832b06ca02dc033806b10e617ac302861d050a0a1c15a81f5016a008410d872f12f625fc10c88878c1a3fc2397c6791026205c3a0872f0de6435c45648738c620d9405b80b500da01ac4399019210618744bc85f7211d21ce3188365016a008410d887290f71edc3fd487384323fba436c5d112f518c62ef86310b8e0d942f085d112f623f428886d88c63083c1b280b7016a02cc318867106aa177c19f897f0c3e183c83546318bbe0d942e38307041e01c4195806700d60b8c2ec89750c0a0a1c45981f50cd63b62259c671060f1af4345420f80e20cac1b2806d00ce01ac449820f04fe0a1c15a86070c0a22f446988cd0bb2159c10085811f7e382c7d687d7088217dc3fc8630841f21b41b2820f119a02dc05580230d7a0c1c46588c3096617a42f188b909720f5c467849f079241e2259c4b30d15083e00b80210af60842038c071041e21b677788d890c73bc47ed82f3205d216e80c8e4304ae40e2107c07106ca1af442d830709661a2c10788cf10da02dc05a80ab00da01ac16982c104323f747e988d30c3a17dc7f0420f919621b405b80b50156005c01085e70bc622e416984b9119a083c16081ff093e3ed2259c89b10e6230a183c50f06ca3414794801f002e0754088813680e30d9418386bf00e212cc287868d111602dc05a80b30ce2221c31183550c2e0cfc83544b386ca341405a80b300d612cc431823906aa0cfc80944b386ca12cc09d887b047214f44a1487b80d601a47a144b386ca1afc19f84b3047201b4034890112ad12ce05a80b300d60d54809407180e202dc05a80b300d6223c1aa861f067625fa183c0710966223c49a830712fd21de2f28592909315a487943078cd20c1a422c25b1c3912ce4228365016e) (q (ReplayFast.packedGroup 6 0x4fe610293f7866e20a29dcc2b527714fd62638bf0a7e714d45524867840220a23eec90910ce1f729f8c4bf182d4576299915ca7df19a4385417982f20a1a892d12512114fb652a853714b52f465ec853717a14fae61a8537187d4fa61ce923a9c431a5471053d98efa4f629f3c1af0ab14f96260923aa7c714f460c53e183fe43ba9efc58321e54d5e0d99356a7bb1adc87c4fab84323eaa9edc6430c8e16ea9ecc893158614dc56553d7846a336276bced709bd23fe35786a30a1e23fa47dc705228e23ea8f6c01b23d94d6627984bf26b12fbe29c8bee9a6f166c2ca83b31a6d4f569b78bfaa7a748cc17753d190724a2a9e7c3290a5610b40a58ce70a42196c32f87cb063a166422b8185278223f29e6c65d0f954f2e3b591fca79307d42ca53c7897e4f169ac91e0a78713d42808b96a47719a491d53a98d2a0ca40a593a8a783020c0e48184a77f19a462387050f524ef688f8c2aa777447c52753b9835e0d829dbd1890d714ed630b8aca812f011404b53b3840a4ec616d82e89e6f0e74334870d0e0a4b743cb87b70896096479b4ce78a5a0ca46734dfd871a37f2943d2870d2d4ebe97a8706a75b0c941af53ab89ea13fc60c48fb840a0bba127c8fb00da093c194814b030a02f405d914903960d4a9d4c5210c921ad26bdcd7b0d2d4e9e03a870d0f2e112a9d2c0450121272627c89c8a7470cdc3ed53a189ea2ad29abc33726ad4e7e15a8284a247040c2bcc70d22460bac3cc863f09b90e3e1c78578a73b133c0a885209847447c611539b8cd633929cccd7909bd4db69b68c40a72f0e1c2458434a72b13d44e953938ace44942c0493d8ace24f268cc6951a314e4624284b8a71f02c421d538d88761214236538b81760d4a9c4c0270875304629c8c10a70f0cac1af53858fda1edc48453838cca199c56a5381854209429bfc025004e094405e843aa6cb02e405d9364a6fb06a41a8537b81fa476a678c13919e14de65a78b4526e614dc5a35377893e17843165375875a331a255c4ab017d4dce33686bb0d694dc632d85baa6df13e45f5536d89e230929b5c1bf017d4da666b80fd0272061a933c66b24cd4d9e3cc87dca5e31234156936492734bc431b86390c0224e428d52f19022352c8a692f083e307c40f18594a6cb0944014843aa6c713fc2808baaa6c313d460e535f8f220cc498f535d8bba19da9adc3ad10ed4bb640987410f4e4bb29acc7af09b1037e06f84b8a6af1b6c8f053558bc615bc9a453538a7a3072980d30109b14a462f19290a6a31fac9a7c7f90c594d2e2f1934aa69b159c3e4534b843616fa9a4c6710b754d1e3098b729d6f3adc3148eb2a68b184c6045343a28e0bba9a0c33714dd4cfe27c8503170d4cf697e84f31569453e2608cd7229e135a99dc53d18354ce662393378a6e30f2211c5db08454cd600e8210a21313fc26f4901840224021afc66d22110a0e141835ea6670e6c89d53318b8a16f42f383d6a65f12a42858556a65b0134236532b89fa13c45ce532989564c9e1d7846ca62319ac98853258a722aea991cd470c1e4c863c8931f906e1ae298ec3b30412166298dceaf0d6e3ada98cc103097e276298bc6650cd22ac298ac6130d714c4e0d080bea6231c14987d14723c14c361d9846ca61707d417753098baa47aa983c4fd09fe2eda982c2c71b394c0e15082d4a6031ebc17752ff8cce4b72488c5d712214bf627e84f1150d4bee27e84ff09e22e7a8a8ca9115ae2aec24f9150a5f3078c108529d8a8a4a7297bc33106e94bd63c88892a5db136431f82eaa5bb159c6a54da18cd2040c6d052998a8a4a642a38f8ea57f13fc2788abca53b152467e529b89fa13fc5494849897e212294cc4d50a8e3a2a7f0c5c91fc1326e0618c9a901f064c4075293806e4b7288dc5c9223548d6064929c93bf030c4ef4f418d523d02375c0c50dd5487e0739298a35700c49494e1d83323872885c1cd2215254e063895299b703a48d54cb5805e32d211ec2970479335629692ec83d707ac10f4cd388e24afa665c02f2535331e299921e98ef172489047ef81aa1fba444c0d918ed1e36030869300ca33548998cd300c6332c3c68cc7246a336c32a864d11113cee349869502b2009c8c380bb087606a40094979807625e269cc6951e7523ee47d92f50125093e21b843500520e3469c824ea5eb006c00e824b017a10d2978c63b0a354bb60a5852299cf052c4b7c5210cbe44c2497c06100c633c247dc0af0162092c0148434911316942e2892c82cf1cdc97681668f2b05a4081892e82cf23ec03080651112339c33586af0d46017c675844912ca124c3ca8561035e074c43086970e3e059a444c8fb19ce19ac032805f111225bc383878b08960e744974889a5e223ec335888925e743ac6b252f191f623a2977c9410a6a2552976c78b077d23fe0ea855a8f2b23ec673892f0f2a143447f479580ca017c24c839708921e543d4913b128125be302896e99ff074c48248fb80ca018c6a3866b19fd23ce28588fb073a23ca975c7070f161122673c66b00ca018c673860312264ba667f8d46a5cf43ac1304ce799ce19ac4b792e399fe01940318d4699cf4b9c971860719ce244a973c06300be0814131873d0cd61a5a971c88919cf339c2b387ed115f1edc3e4c2010f91227631a81af056a0de239bc737115e227430392e6915f) (ReplayFast.packedGroup 6 0xd9c248d42128190d9e2e392ab075a16d41d983ab13d20ca4a1e8083223a072c24883670ce65114329831d02ea136a339c069280d16d69e192fb267e50e226dc08301fa19ac955839309b616d49cc93fb17f116d629986030cf6204c40b87a70dba44240b5846909262fdc2c3c60f0c59136e04180fd25560e4c26d94111865136e33d88130f4e161c26d863f1035161e5f4853d17e512461d983ab065212442c385b3a8764faa2c3c2e7225216cc1a38349062a073a248c58f0b0e0ecc1d682e5263219cc2da81f3092216ce64b8212892314cc19483172782016a041c60325560eac1d983290a664ef40418491287a27a42d9836706361974172820b0b2916ce2998329288112460f893ea86db43342a48fa081070ca429993bd287a4aac1d983ad075627a42c3858f288e0db41b381830312510c0a180831b221174a2286530ce616b42d98491286a4faaa23d2ab065214cca1e9441875a144ca205445a7d600942689318a8871bc4a1fd3bf063550d60f98247017d4f0ea1f93c3286951060e58183231a04daa1fcbe9180213ec5c5543d8d8227a2a1dc0690042502aa1bc5330c060ca43e5817518a611a2a1acbad09e6307a955d4350c064aac61f86730a66180c9c6943700ce022498c93eaa8732fc427b8b92a86f0ca432d865f09a216640a387caa86b180ca1a92ab805200742b892aaa86b180c2998979271922a645493eaa867126c24f8a82a86314dc562542f89ee2af2a16c5690c1a17f2a15c9ff158a29dc5448ac3058a127c3069058a84b14d455e54218a7214dc559541d834a060a2eec5dd1521503655f853d1569501e18e831f00d64efa9f6c06900d60c7a9f5c329277e00ac0a3940a9f0f151c2a28f86a79b3e242a490a0a77f0b94173802aa77b01a40338186a2a719ac8a953bb893e436a9d3c2c514c54e369c6846aa6f30a84125536994b647545b5535b821245f40db534b90224534872532b870a10d298cc66f0d2a0b942b98660a61715a430b918b0d714c1e2f1868ea5eb14e45a851d38c1e107c87891010bf608d4198863b063e04e487251d1a5162cf280ec593279a166a63ed1d30cf1308e07e930a981317042de8bd1891e0f5a1afc3f5088d05aea11816b147e14dc520416b82d60d7c5e891330cd6106c29b860f180a2d1435e89e9181210dc01480bd091a4d2c38392f517e92f460b5835f0cd614dc5fc860f17a215bc6118b890bca30fc6048029003a0e141058596987f180c9ad4c23893e17748e8867897a32fd42e691ea93d319bc3018e2086bf0ca433586950836183c5e886030a6627a41af867526f230161628befa5160cdc41c4bd18c1e2fcc036841b086e2eec05e870710221e44870914d0bf6440431d8331281a43924f4cc010c1e19ac30182db275e2ff49ad8b8b0bba19e440988170e821fac36e82e91a8e095431748fb846a501a22ac1e7041505ae1b0816b08aa23ec4f4866b1322040c38287a9277527a60b5836108aa23ec335941b13d12efe3a287890f9127a633589ed02061c143d48c2291f719ac52d89e9187e040c47d44558cd6290ca0d8c0484c719ac3828707228e0604176845504c52e460c0876706b51156037901c86c30d845f78b9118120e3469e816b08aa4fac1ce8bd0972314cc1948b910296339c21685210cbe0c749e088fd030603f49884b9182d64fb4335941b27d5276628886ee88ab05ac9f693eb040a1764893436182d6296ca098c3e850719c4299814b19ce10bc21685210de2361c32d933082d70d840b583930cd6106c14189d914b627a49d38bd885070d840b583930c0611541d68bbf05064cac33587050f520e4c91d931909bd0a0e3358695148627345c8849f0e161fe48918c0d285a19ac0d982c518fa0a0a891c50319eb177467a4bbf8cd62ffc89189e8974707f49d8436182d60e146048603279e2efc33786031c420eb43358bf706c21af498393370a6e33d42ee8ba286c30eb4975836127d94bae29b8b6286c3115c1c9866b058a0d8407e87050f52137c29b84fd17450d8619492b7035e19ac385876306c12efe0b58385181219ac5df4c09887214b41278ce6977f2ffc19483930836180c22a8457279e30c4260870510221ea48a6936909b905aea12866b083650ac0b589d993b219ac3829147284e50824ecca43177e273424d807525d505aea12941d285614ac3018c0917de19ac34a87050f5205ac192835f13ea040c9de416ba8565094a0e852b18122fbc335870b0ff21c3438e87050f52180c9df9291285e447c4ec8b59036605ac037846d184e293c2498613058a18caa17c10328414efe4fa8103277d50b69d68b4ca85750945ff89e9285319ac3829147284f040c8f05425a83a508e2968ce7049e180c9e7541da6a6305629b8c1497ef14dc5fb4c098cd6180c8f58ce50b9a507427f935b18114d4e9a98c30a84314e44ec541f8baa43baa0ec5c70bba17342c9856f1765456e1c28438986b2d8c52a8c3510530b141028828a1df19e487788130c7a456aa0dc2051af5506629b8c10a82f4ecc52b5415866e2d92a09c2052805504629e8537183d503e9908ad0a81b04e48a4540ba2620c74155824aa813194c18e540786620c7a855c3f507e60fb48555405836618c2a01c66b1af5500619b90f8a643185c9908892a7ff19ac38553fd898e28f29fdc53517e1))))) (q (q (q (ReplayFast.packedGroup 6 0x4f4262816b0fb2212426d866b0e1620cc3fc85370c1e4a2c50d8b3b09360b043194a3f947e2d14594c60f180921263ec884902d5295697d940b0f96006c01483b70b2d289e307928a909319ac38588330a6e289c16d8a5516c221245a84a55a51614e430b8c12944f2fd45a2833724551f6660a816a89b720f4338856f0652180c299938f187e2eec2ca859306ce050c1d593eb263207843ec85bc898b20f42628a550bc617a42e3816b0cd61c2c3fc860f0c5a126c24f8b2917b2289a262c4db098928ae9df8977a26225dc18e44c582d64e3c41e85330bd2180c1b38a550bc6171c19484c50cba0b94105859907564efa262c66b0e161fe42628537267e28aa262c66b09892f6e306937697b30b1486d862f093e4b32262c8110efa1c2c3fc8537098a183c6814a55827a20f42f485e30b8e05ac335870b14aa0cdc9754a5597b214dc52a4bd990661fe435c934727764b32261c61326ed0c36309903a858719ac2614133826633ea0b5c329107a05ac161830d17b2183c335870b10660bf435c8307066250225ecc66b0986296a5d5c7770fed0c3641e85e90b8e0b0c35e89e90cd61c2c3fc830d0c1e18bc3168bab09320b045164bab858228da186ca5b17b20b045d542c3988619ac186870b0e1a204441987a30efa04f4194860f23a2474c5ed42b785860adc6324cdb8652171c385870d10221fe441987a30efa04f466d4d03857e18ba66dc60f0c5e0b0451b91d314a50c36621816b0cd620f452d8bd916d61a5c382873d0f520b145d5813d14b62dac1628bff06524bec3358c310982336c11a90ed04c207d403785950b2e1abc1c9830d030d336e335831f06624da25d5c5c70bd2367424c8baa9887136c9c7883d02d619ac62183290c061c2c41992fb100a183c2cc83ab25560cc435c4c4394b62dac1628bbb0b8e178c3858c430ff2184c3174bbb8a66180c194901d075a0ecc1b393c292b30b04493c2c7143905ae41e8329029605ac9a986bd0cd61c2c41982fd0c1e1ae4198925882d7052c09c866b02d61c343d1935312b2249a5c4c1e10b81256633586970e921c2c3a6895916ba0b6c19b93b1227a089487c49598cd61c343d1870b1066130466b90e50bea4742493cbf3177643942638be882d7052c41e89e902d62564307892717112f6e9458b5c9713183c335814b0652180c3858833271e01a49e786b90b2a0cc498c49278cd61c343d1870b0ff204e44938cd708362e22492c60f0a660b149e78924971314cc30185c70bd218b4249896992f211a22fac5f525712566299814b271e04e4034866b1862296c5b584c1279e0b1438586970e1a1fe439e87a30a36106c9ee89258c0618cc31784930b8e11a42ca806f03ea09920b5c66b14822ffc5a3816b058a183c91f8924924f294c5ae82c50bc61a1416886192075249629986030c6618bc2498463075a17845c548a1872e44ea41ec073027b052c29694230a4501ce0399317027a2b1c5538d03156504f6039813d284a2b3a09ec073262e04f445093f2827b2aa46818ab4820b2b3454d80838e1a20443d190e10efa474a039c08300e6041433584c314ad0416335870d10221df487087a306524ce429b91d317b501ce03981051a6a04f22b5c6a30b3513162628b608993078c9bc413d8cd6130c51f410597e619ac6818c0e80e7020c039813d1a6a0412101c56f0b2d04162b5866b0992340c524866b1a061c343d184c121ca0184382914710221d2c0ae830119b60b6c87982e922a60be42b6820300a20412264c66b099115ae9b0939a8997110431944c98e0a451c5d18a36898b48ac30b8569231504f629b813c89871c148a38ba2827b19ac1f0815d0af60c04493892514822ffc5dd841f0e1a1c143cb87a3228e0b6c17582e9040607e4082863b0992132c6a586c304b21dbc1d1844a820b1ef487281990ad6039c09e4073810601cc8848105098a2a8c5498ab1158e2b6c260841f098514ee1508374898b01cc884931719c904168848a9b15162b3c5548105157d01ce041807289870e5c24b84d7088e0d7e3c587aa820b0e5c5c4407386be25a43358d350e1a1a5c40887970f321d243be8537174a30f44ac895b14ae2f4c27e8397092e0b6c91d84df117a111c31d84c3098a0414039847b0a760ba40fc8259107934d627f939a92d30ca41af815d12d12e2669a92b292d319ac180870d0f2e1e643d18b8917b62eb44b5896924d230cc623940d05b60e5c879841f089644740cc856d0ad600bc080813d827a1c443674b898cd620443be90e10e1a1e8c9cd850126c62dfc8e98ba086bf19ac1af85371712448c5fc435f8cd62eec6008b8b17e62ffc20f8ce50e1a47ac3cb83f306bd50365ed92691866439462353fb803600a41db53cf8ae615c49f553c386524bec30185930b2a0eac89b93eaa77b0eac2cc530d8a66180c044930ca71f14cc301801d01120ecc9c6533f8c1e4dda98cd20d04160b9418d52fb8cba15cca0552ab86520c7433982e527d54a6e15f835aa4d330cc2608c00a23b13746005109a2122a4ca178acea213442494d85031509442654585011551020e26d8082903710b423144db8c064f3c66a436780ce01b405580b724d1073e25f923a81074aac1b3943d0106072c26d8069016602d405b81ce89b70ecc1d683ab0c064efc9f580251a6e50dc9c78d2886cf) (ReplayFast.packedGroup 6 0x293e1318a4f035a49a2527c94304c51ede13187b721b6250e3338ce48f6f098c194814b2262250c3db92770a72293a93bc56708451ede11a87b69287052c11a8942a4d313e495f8aa4928714b44a150db89f213fc5f34f2f89f213fc51e47b7840a14b40a586670652436c382863d0f6e3cba4a1c6670e0e1e44992894319b148ce1028a48a457176c9f0426384c606b40398ff59fea31028e2c537186d3fd629c8c2484c706b41318a5d28262b3a131c263035a14e4528426384c60b6432f8667177606b469e8ff484c747140d68263266e159c333922b040a1a5c38387490f120b6c9ef82eca45706b47fa4263a2462b6c1028262a44b199c26091d38ace43ca4b7c60f0bb24542131c52d02960b6c1948263046a25ba8e2c1ad238a2ac28e8c66727660b6c39f86d5097a34f28e2d413148946d68fa84a0a3171db437151518cce1c2c40893930ff21df431782551db145369c28ed89feb2af429a8ac68e731bc4292444d8f5e13721afc35f089906b639c81ad00e62fec39c81ad00e63fd452c48a7914e1fda7fac6690e0a451c5d18ac897e70cdc30793d08e7306b439c8acd2826296a5e1cc650e6a1502261c667098624f25dfc5d9058e4b0c73a4a4985b63fd239ccbc3035a292439c81ad0ace2fcc55a82db040a2efc1744bf3835a2f0c29e8a498ace2afc60782db0cce43cc25f8bf28e7314f452442838ace20cc41b87d70e721fac36e91dd04ca17ec14186328fff0b6c3ff511d81124ada884c06d017d1bc6296814b065210bc37893be9787052c1948d3d0cbe44720d6c073178606b4a0c4bc3a21206b43338bc2a2470ca40a5911d8cce20443be9131046a35623dec2db0f7944260d69420a1c710b466a50d98272060a47ac5d911e906b60d686bd0cda0ca40a5852d1a7a248432f91312816006c17e81cb06f20614907845b19a93f768da8e749e6f107c79b4c0590664a2a261c41b058a199c34b873d04ca01bc86c87070f1247742fb8393180a130a141c06f0726106c60241ad80e60a0ca0c8283035a0cdc7ee41ad850650847ee8829050614dc0d650db840a098a80ec6670e153f7629b92f49db3159c2fe4d598ace34d630785fc895708046214283850634d21b0c695244a502a141c329029634f432f852d27820c741989131046a12f425580730a46106c141842d25a612e447e818301fa0d847ee8ed91ab213f42788b989fbb14b40a585231f4f106c97f4ed9a81e19ac6998d59a642300a1b0c6c906c2454269ac14b065234f432f824fa26214b40a5824f0a4512ae69a8073095614e452544ab8956052c1948d3d0cbe44c411a866b0a5a148c20d83611a9618f40fe82629a6b052c1948d3d0cbe44c411a84ab0cd614b4291841b25ba0d82255c4ab00e633ee29c8ab68de3043c0448186895701cc194852d0a22199c0a58d3d0ca2196c32f84cd22620c744bb82350de20aac19880bb037e187c0c28523266201bc20d8cfb095634d429c89fc9a6b0b149734cfb955e4c845564cdb8a5a052c1948977037e148c63ec45b0309020e041863498874ec49198e74982b3f7473a4803900618d2602c49308c92fde1cd85d709821f725fac7070ace49da5f0c5690c1a2f6610c85a8895708344fb8a7d14ea29ec10c81ff09e23e9a251c4a309552eee1028ed8888f107c2234aa79462506c54849ff87362a0a454c41f073a4acc8a787ab02721e449eb91308cf7080416d8fe0839f0e740e74585a6ce16120b5c39d0fb904f62c9804d041501ce09e8072820b438c33d40838dba1d9a039c16b00e62b34039816b286101ce0b58105157e020c5dd810500e6020c0b585e9154e2a64334860f09362e0c4ff84c314ed0416041816b0a6e04149c780730c060eb42f485930ae615c445441058a6e05ac1948aa90cd204125ddc3ad271e180c03983290bd240742c98069279d29569e586968107020c03949fb858218ba41ec485086d13163078c7c892f1bec3bd408382d6020c2e385e3098a1af44f484b1092e2a6c5668abf1516107c9da849927b21fdc3164497a862186429b8a99151227fc56184970c1e0b0410c905925be4022262c0830bc6171c0b584c513d21a0c41e8acd14f22aa450093b50cd2249616287fc907b0b4430c883d14e627ec5578a850c1e127c1628d591b3920f616886190a6e2a2453b8ac513fe13f430782c520b9131604185e302d613145668aa90cd2336a262c4b105a2186429b942a810705ac26280830a664e3c3018367107a2b3453c8aa914022afc3348bbb10221c2c34b8139229a1fe439e8cd70836249241ec16b107a14dc553483d898a05ac3348537158a27fc5448a77093e183c261c2c524d9020e041816b1536020c0b584c2810705ac1949421159a2aa455f8669010513160b583290d7a27a4a108a8b15362aa455f8397267a2b3495987ab0f4a1e44870914d23a5130e29b8a9882d70ca441e84c509861af44f4816b02962f645c18a5497b3194c3ec416b82d619ac5e1c6970e9214dc29c8ba3148d2e0e28882fd0db12cee29c8bc2913b19c43ecc2fd060d130e41e84c502d604f435e89e90bd2178c2e383290cd61c2c3fc84c30fb2212624d85868fb319ac38587f90d7a2fdc24d862d259a13f417e87d88987130c424849f0b0d212629b8b7c8fb31c2c3fc889d2389130e5c184c317c1136e0238186898b)) (q (ReplayFast.packedGroup 6 0x81c2ca52c183e2094295cc1a502fd49a60158147280d24c60d2897684bf08e412f45fd926217f2912c2dd2449435e0fe90d6a4a71adc7dd524f846a268a807c06900d644c27d6c6a70311211680788451f59492683086b720ed474603691d0a44b0cd41844a3f829228fa8ffc6b523fe0612720cfc31c82096c81b51e3a05e38e412d8fba92a701342c941e58066254a09ec65d03ca04f28e9c1a9069d31ee0c2818900d244240758c7b0096004c8e8c38500552bce5798af70a022c0a579c4ff15e545fe21c8571070a16628bcc115001a1e1a8b9c0e50229448e155825099f733ec503423f8bee08fa884c029004a1a4c1a7917f017643d69298012a1e7504460bcc170a7230ca36dc6db05d1438e3359316a1b713b48b950d7a53645e43794f37a0ce3cbe35b908c94cb133c2968a650a4210d40a4912884c7098c9f88bf899ef0cdc67b4d9b83fa08b2579c50315e535360fe86f299ff2d3c19a8b0699f729b411c8ada8c4702bc058862299ef0cfc5774ce5a1121adc8324cdb828a06fc0c14cd5a5fa2a9427b8a8498fb06240c381bf069d310e095817e986b02344354c2b8cd633da5fbc1cd0ab12e4619f8ae096fb1d3c41a4b638a624dca57ec0ed01de1982559c5110d1107260e4936a954f14cc64f4a658a5a147a52dc2192279293e3439070948f35346ce4a3f899e14822e1c5c30ff1250e19f8a649223466486b48a9893e126c5be47bd858e1ff2378c2c7150115561a38afc84c3133421a41cf839e13bc130807308b714c435f81d30ab5098613084518cce4c22130c1cf258213bc03983290d2a098422886a30d421bc42aa88a888a30984039853106521a54488845b0cbe192c41484510d69116e0398cdb25c909863de85671286098416d845a92872af429e8ac68de301cc29883290296250c4bb865f0de1250e03981c30ab1244627780730a6233ea454c0730a620ca40a5818508a63352414c14b0a491ffe81b90850c5242323decb77066e1ef23eec0af015a0d4a3deca6315b620a45bb47a5891a442228bc2a506a5073e4a181ce894b0cdc1ad42838c1e18ba127c39d1e5d073e0e7824f0c960b6433380730a620ca434a82830c121ad435f87390a2e1e9425284c127ca0e748e98be48f4b2a8c56d8a071e6e2b1a39cc65f1a79145e3338c0d17f2159c879860f0cce145c49e44a596ca295ca0a88288507192c16c865f00e614c41948695094a074c35f86b50f7a1ce43ee828314c630ac10284bf149e0e6c3db8bb6850701cc35f81d30cce0ca42b3828304c61b543d284d901fa4adc2308cfe8fbb0ca40a58c7d0a491ce60398d050a622fc4975865f0e711ef635f81d30cce14c45588adb157a159c25f86d50faa24443db8a92894b0b6425282610f7a116c2b391e288b7199c22d826321e51ef632f80730a621bc60a5852500da1bc2130ca45181a09842b391d0894b199c5408ab115b62af42b3860f097e2a9a22dcc17097e1ffa130cbf1148a30345fc84c721e9093e52d80730ca649dc13080732572129422d87dd049e2d8c19b8c348e73052c39c44a5969a290c55782c527f1093e260824e88b72aec25f824e84c301cc329927700e60b64252845b244a159c33388a92572504c5238261097e1ef2454d2b90ace199c5598a89097e45ec48844a58ace01cc32982d90cce1f7451f8b911152129450b87bd8f7a183c41a928a9153199c2b38a3f17221aec5fb85c70d12142c2eb88a897ef08146214b91954a29cc30784c7154f492494548a98ace2e1c26390da8fbb01cc22dc3290a621a549b9865f0296149422d924e89871f5c9a7426194362fdc509424f8cce48ec1cd8aa6839f098452d83290986093c0e782630fba22a467247dd8a7a2f22127c3290296093a261cbf125d6448c6064261a582098493491e304c201cc35f81d30a62130c131853d17e21f743db8b9e898749a4141c96f14ad09861418c2b16ee14f461e93a714c601cc298832902960c74a0591310662091c11a90e3038606140378b9104c10a0e039853125ba448c14182630c1e14f452884c316b50a0e039853106522d9452b82c50c1e2b1c10282830d720cc418d82351b363b62261c4c3247615f48a852dd97e229145a782c525ba4bae29e8bf8a5cb14c49d452dd80e614c4194814b063a44c411a82ab21c6070c66a8185083601bc9728cd8a56719c495952c180e6442e35d910aa5731aec298932e8fbb0e6c2eb87dca5671aec28592ab8bce1a22486c6bb0a16243293bc6bb0a1e3692934c32902960c741a3834921c548ce19b86e1262948ae19b91d4a3bb20cc35c50e3865250ec039814b2286438c05f50f58ace436e33392329e5f0e6c5c247ff8cce1ffca0b4cfb839a1582672cc0d27d22f920e7cc17039e2f4a5ddd0f50e8d296e19480730a621a543049372949f199c38387892476477460647b789523162252c4c127f9098e26093f4835b12b425280be80e7293c3db807304c606b462093ab17f5293e3db807304c606b4620939b1591098e03987b704c6293c9cd8cfa949f4eac9b747b78f6e293c52d8acc949f48ac13187b719ca28023dbca4f04c61edc16c8bbb1e5e4e6a5ddc667177515d62ba92c08f6f436c3db926914b7296c102941f04c549a686d922ba4ee098a86dc7b7159a1edc5008ce50f6e06b456747b78a6e1eda672c5672455) (q (ReplayFast.packedGroup 6 0xf3e92885bc802b005467981cd25260f3c26a8c9928a534061008c06879f33cc00a81cd28aa4a4c1e7403597d600d48774cf9a46e4ec2679c01503aa4a4c33682ff154a2af426a8501150e35842088d6e99df4afc55a4ce395aa07fc5034cb7959207fc500482d809a20b41dd4a59840207f452c4c998402449a33cc63d05d10f3e33c88130e8200d49d84015a52613bc35586a1002a13541e78c991ade363c0908c53197e15846d4933f031e152c8cf872528a2209a64cd293002a13541e784ef0d561a844118411082a35846c585610242152c656933f031e2ad463ad19f02061c9441348238cde19b42f9442382ca26321e7c4ef0d561a843368d0119de104462985610b69005600a80358cde2fac1008aa4802b00d49498015079e345c6858121193a039499f87030e121bec3b8842312f2317c01781650211108e1f084150a0a152c68943cfa5262fa41f088231ade048465f80e5267e1c0c38487130df61e043b885050a9636a462984031b1e36641be8423079d208e5f4866f007e08440f181db041a13a463a882297d319bc01f821103c6083435686a912f21914142482387c2104441181211ac235a46b1854b08e61414776891d8ef21ec2411c91d123e2fa42a58d8b1b2632dc01b837d01ca208c85c40158cde19b46748d0119ba048410684e9007e326467c8211009e03940ed81e319c6018c63a8cf30b6a10446778037276a0df400a4c758d5a1aa4203888912f20a1201ad29309de1aac35085430ac200d463a8d0109d2337263ac0db28c634a44bc805b1a16317c0168121018605949ad8c9c806b13bc35586a10ac2150c949866f0cda00d4a30946312f217cc6b78c750242030c0b2935b197d518e94983e1082a14146b787b102421c0499f8cbea8c319bc3368d01082a17caa2fc66f17f60804554517ba2f615faa2ec4ef253a151c67c545b8ef21dbaa2cc103154532f606393b3088232f2a2bc19b22e53cc62b28f2a983b19bc336866317d2307c60c84d51e623072a2ac66d28a9514e3379453156d515655e866d17e2040c4ed47e580821f92a29c10313a94a4e337866d0bbe176461244238cda135401b837d07464a4c5f8856508454e4e01b9392a8a32ad40818be89fbb3f748804d9ba332366aa27c7770e7d4fce30693f311254d3e15a934ea89b0aa42e24a4f949e42c2a25c2450641512630285948c6b126431a536184324d82a23c2df05d5511635786b10309510e014802100360ca4a1f535b81ca063c9ad54418a5214c40aa52fd8d5e1acc14250f580764bf2747d0f5070a004a6f3d4411d1e379a2cdc6030b3551060b28de69bc705940af8de2a63f418c2d18fe295d70cfc57550b989ce4cfa801c19101961bda156c2ad04a11b8698f87910bf6440431b86e0a003121c1ee4ffb9ff63f1481c82251fdd3fee7fd822b044e3f6a7fdcfb304523e92798c5d522493cb67969001217216948654f2d9e5a3fec2cf90029e5b168c2d090ba9bff3cb40b1815f1bfd3cb66f581651e6137ee6fd8dca9d1b20ac744c01d00b539fe6e88e7f02c23a326fdce8902c239ea6f3cdfb02be379a4ddc3e509aa26ea747c1631e593a067478dd302c23a02a1dc5df28753ce60b281631e7150f60fe81ff15a9115601f8454a87717642e88c4a909b213405f543981d20452a1bc32d030950d60f485b1043950c628a8154a85f0a6c3c3542b815a02ec25a542580c601846f2542398a61582a0fc73b0dd9506e01f8211041618142c9541781b6105425c89790962121423554158d761582413c0cb104d4f367c393cca82708644f3540f8ade178c2ca42a983d20aa410d51ef81b247baa06c48b070e0f7a8b1c0e122c520e698a82c71071441e1539245220d2bb61f48aec85f3013c02882f8a8130ac411053fd8d464a429fcc65b0a414fd617a82f9033604523e3c541027e46543e3436586621fe41b2487b89320e64316887b0afd4d1e9a39100a7e710fc316534786624d1a9f8c78f106d4fae1958370a7cb19948f5534f8ace1e243c8934f0b014d469a885faa7c301348e84db588a636d29efc6bb0a161a225fac66717e94f76a0380f100554f662d285a120f94526194831d0c960c7c0358e210c0e45229ebc24300e54f3e1bf80390d9d00563c08014a7971a4425c53c387be00a410f53c1833a13948b953bb88fe3bb29dac47309ce3bb29d9c47907020f2a9d4c0e7031a04fa9d3c48508a64e66048801d08694e4e1be83e5270b13541cf5363a6c61d8a9c1cfed05e6419a7f0c2011fc14de624083d101ca066c3bf912b02294dde0a5865f063904ce296814b065204ca9b7d06b0b4a418a9b5c14b26d30ca418e53638eaa0c2616e8308a6c30b8c17a528ba5162df489e535389da3f9a890c7d70fd644849a7ced903ea08d41405347856a0dc2997c52f265d48d60179234954f0234553490d8a5e2432414c52d10514c76303931ca35703148d54cb5818632d251fc52d147d4b7630292dca4ff19ac9c151098d2a4422233c04f24fd119623386af08c94cfe0c79172a2b300fc8ac533d8cd24e6299bc2cd059602fa992c97904fd4c8608191da90330e5c89d879910324d7298cc06700da11aa98bc06900da1492984c6510ca603ea339c329016602d41a98672a5fb033c04952fb865a074c65552eb9a5e06940d48184a5cb10e400952dd8ae6) (ReplayFast.packedGroup 6 0x370c1588dfaa5270a8c15291ed1b7d37ce6f98dcea4c318946e9522181b6373c06c8dc3080e32aa635c0db1a5236f41128dc51b8631ac8f6c2f31b8d45e63cf879b233e45e28ebc01700da02ac0388dcd1ba6016c20a8dcf080e2acc6e551a381b202fa8b1c19105221e1a87bc063052e4602877c28f052a370c9308dc0a0430e1c87e4cab8c56374a559cfd90196014c23880651566370c807902103264602576c32919552ace5598c9723ae036464680cb00a611c4032854b15da1e6c3d087870e4e0a2c91081baa0432acc807805300ca11c406587870f360e0469383cd0b3a2bac06584711ba22bb48eb8629082221f43118dd4a01f0a2c146828f052637046df94351ba93f661f48c8c9f570f342d18dd29e53063c08b8db69947006c0f481e104fe036402d8dc1005239ac65191631ba2373c6e2812f024236ec6db854b009e063c7948dbb0196374c1ab8b8303761c841b18dbb0196018c6e38297287616e43c384771ba93ca60f481e123de09fa73fcdbd0456370a73bc02907ad39ae2028e0187ae02c402d4dfb8c5237526fcc6291b9d37ce3158dc29bcf04bc6e24d39a3da016a687c40110f92ace0c7818d156636da658c4e90c4e374a64ec229044a374c6de862909d2373a646cdd115d704d46e24ae98c56373a559d18d1b7125b60908dc492cf16941be848107a50ffe1ff8ee492c7379c73b4961866e0cfc574495d866e2baa4abc337067e28224a8c33f15cd253e5a789b902062a024a3d1d71d8924f649e8ecd0886373a49ec445087e3732477cd15193a343c4728c7e91d70df48d148c98cde2322472c4e7002923660218110919f012c08848cd802a22de33688cd116e13c427c8ab0916f233433688b728bd2336337866d119a517c27a820118812336337866d09e213e468048cb9962365c64688c789ca005245bc4f5159d226e8ce8467113300441e541538a1e1a2209ec13d041903de07b81529103036443ec04100b521c61f890bc90db006c01483ba90bb0cd487c484d8206454a1b3cdf31cfd01c62ef8070816718149e4407181660d9c038806d00d224d442e884d12ba14ac291484d81660d9c426896c90bb02dc01183df123625b405b806d004601a4426895d0a4e148c1eb8947097a1abc278923b07260e7443b8974909b14d44a347cd80da01a429140b380e202dc01183df016e008c03883d70b8e2e0c3e6867106ce02dc05a80b3015601b4033801f00d2171c28886890d1e43bc1a886a50d4e3ca4291884d0b7a15bc4368c7d03b2176442e486d80ce007c00b80690222049c0c247cda1de01c42e3886d016e008c35385110f9921b633880b7016a008c035802100d244c432e821b26610d9e03880b700460d9c1eb92b307bd217e192900e90ab199c49e48518c0e43da1b3c3670b8e251c428853d12b9214605b80b5004214a498b861f0ca2196c10d85bc86cf01c405b802307bd0cee329865d0b75083e3018367075a4c62038c5c7129e01c405a80ab002e016c16a85c7170621b2038c85f0b8e01c419d820e901738046fd420f841e214405a80b30156005c02d83530042005c10580b5043a02dc5c1880b12fe22cc447897b03fa185c7d5485180ce01ac30288cc841f02d4059820f06950cee03880b50042171c10d80b5016601ac0348885257901c642f88d900e2171c19d88711e5202dc05a80b30156019c00b806900b62134288889b222604bc094817f1cd6214429e885490e302dc05a806d00ce01ac03486a30d4a1a9c35d82850c3e148c43888810a6e21f2438c33500d640844b3853712ad0cee2e3887100da01a419d86a50d76232c29188c68677171c43880ab002e016c28885d10d1219c446740718b8e21c4038833b116d21c60358069063e4ed435886a711c90cee03885c7113221c447580b7016a01ac30f833a91cb02ac00b802100b614441058d7e91330b8c055806700d6181413f8285113207d469486a705d22acc39f86710e960cfc9b088e491b301c446c88ee80e3019c035945100e21814195828491b319bc2e3835712c22364199895092c302cc05b80ab016a213469c806b00d20c8c9da82ff0cbe194c22a8ffa92a30d5c05980b7015602d442685c7129e25ec17f931e929f02ac05980b7016a213430f85be919b0c9c142485f90be4a4a442c65325ad2176033806902fe217473588cc90bf02dc05a80b30156019c00b806b004201a42e3805b109a14445c1835305aa226c4a786530ce22544191812f025205fc10888851bf2217c2e5885c929f171c055801700b64f7c7ec894e913701b4034889b0d121a94291495180da194403485270ce2171c348894f92a217244b08537129d25464b1853712a13f6605b80b51fb1514e0b081b68683014c0638340a0071e04801545180d601a44b853b580d601a4193831e92e30c9418f488580ce01ac13f85d912e2221411c88cca52717644ba523785aa09fa877c0b7016a187a69bc6031a6d364e3018592917311b42348393083622e2679c32719e60914a1f4cf380560544a034cef850e21ee069809085c3175c43d40ff85c203fc1754c99873a242260ec269238500d601a8ab0953b127c54349ff93fe2a7201ac39d1545005600a866d006a33bc5524035a52600d426a866f0cda307461282010cde19b48938c24983b005427f8c1c806b19bc336803517e1)))) (q (q (ReplayFast.packedGroup 6 0x25b46e28db705e6371c15291c6814f029c11fc1e91ba64b7c96c8e7e814f0c146e5848103d2374c2338dcf18a637241f3837d079a349c029860b1bce36ec05381a30b7e08fc08b8db7161a0aa48b3818f1b8637046e38e6b21ed08fe30581e9060a16fc15481e91ba6119c6e78c531b7a0c146e584811b920f9c1be83cd0ef646bc06d80710346370473f81dd24a20a8c2428dcd05a6094c11f4305860a121c6e7846783d24982182c1e91ba601c405383051b8608a41158dbf1b7a00fc0f0802b07060e2ca0d430583d2374c03881a301b2468c92882a51b7e25b4a2f41e983d223c46ea84671b96101c1828ee488cf119c6e1900f12da36dc0f48dcf1bce36ec62b8c8d0bf311cc0c783e909ce17e4007889a91e3119c6e181e91bf117e61f485f88b6f101c2db87f5a3260f72233cde71b76475c3fa8dd508ce37123fac1e91b9e379c6dd81a324261bdc6e58ab31b99119e23381e91b9e379c6dd840718d5119e64b8dc912da36dc09a8dd109ca07a46e78dd107de379c6dd854b0ab22e5a0f4c1e915d6370a0f4c1e9082a036c74641e9a01e39ac2e381e91baa25b46db8de71b76120c0c78dcb106213b400d804108ce37244b3837d1b7e491c1e946f7891a50322fcc18f09ce23c21ffc47307c61fd20f4c0db03d2370c6e9848903460ffc8bb8dbe87ff0ac42d8892886ab0e0c1ff41e995d6374a07dc4b50a5e12e2071c0e12371029e6518dcb08fe00940538dbf0852371c0538dbf004a4b5c10d40a792da36dc1798dc7014e370c07191c71b89038e4b68db7054a47b2053c96d1b6e06746518dcb09da029c0718e6b193a37548ce802500c6370415680fb1b7225b46db831723d9050623f90da81f703ec6e3801f1bf6370c2fc81a31cd61bdc0a08dd50272009c00c8d8706a903ee07d8dbf12da07a26fdc1411baa25b46db80611946372c053801f03460a9c7d586f7017e03846e7847321b51bde0a08dd512da36dc0ca80611946372c02780a708de123424486f71b9a373c3c0838109da3f641e5435586aa4efc95e45f98282375407d8dbf12da36dc15991ec828303ec6df8f29028225b49498db6828303ec6df8f2912da36dc07d8dbf1b8a0bcc8e38dc681f703ec012821e81f700942148dc701f6374c2d88ca31b963754240896d1b6e0654030804f014e038c013802524de370c735821b0552482c05e8dc1232a0c0c0a08515087638746e640fb92da328c09c85c701f60ac42fc40fba6120cec2dd865b01f5328e4b68db7004a328c6e382f31b7e514410d84031bf6373a651d4511946007c0d183d5080e48846e980bf05660a9487f5451804e006470050ef81620f5a651c02707be25b46db80a701c611bc24584871b9a373c0ce806518ae46744b68db7004e139465183da9f57007c0d180c118ae02fc2448dce853b0944741824a814f0a2c012821b0516007c0d18dbf051e370c8d18dbf0536371c14581a306aa0a746ea848d1b9a123c6e5838121de373c14a8dc1051e370c14d8dc7014e038c18083171b72146470e870f0e2a349c0ad8cd31b92325c7ec8faaa1df0a746ea81a3091243ba635c6130a9206bc6e58473092618946e984171ba215642718615127631aaa06c2a723454b562d7940ca427123c0d182a72346005c03888891ba5471e06c921295d7105457580e1082a34e28dcc2a7238d45de11282291b7a13a46e94f29993a370a635cc5700a6379c64b8dbb1b92064c1f19176847f0a6411f4aeb9b7e25b46358db691e3119c1e54305803a22246e1900f1bce36ec06483871b9a01941c18dc9004e068c6e78465127a11c45758dd10a960fbc25088f10f363ca43c341a383460f841828dcf015a371409a8dd110fa0fbc6e44771880a1b220d1c3051b9e11d40d141e985e636da0d1c3051b9e315c0f48dbf0316068c6dd92d528a2371c0d581a91b6e46e42a48aeb1ba213948ce8115053a1c243b8850523bb4fbc8ee5451860a373c62b92d5034636ec0f48dbf00a2062c14d8c650e4e15240dd80ad01720d5c1ac82d51b854b560f494611b7d328e2028dd0834707a46df81a3034a517a62bc0cb194530e61f18ae4860b07a46df80ad060a374c1138dc51b7a34a4090840318ae36dc6e5877f225607a46df8c3923d9315e1828dd303d236fc1f084130806102c6e88dcb1b92168c27192d498ab08a46df43059bce36ec0f48dbf18ae31541828dc3051e0324a284305882a02ec05680b905a6318425c83052855514620a81e91b7e5144a2a946180c236e40d381a928bf47b46db545188fe51446e5545583d236fc028818b18ca44ac4b68db703d236fca2a91b9035247b2a2ac18b022a13946465451890611ec6ea8dcd070e3b92950c1ef04a139ae0648ca39bce36ea61cc18b035606a46db91b9254115de384878107a107a691380b9043602b41108dd503d21adc6e341e983c20abc2bb80290042006c6f3805b03d2372c2db8e6b07aa10046e98c510b2e04dc6518c391cfd07a600d805b07c207a46e08dd5053200942ce848128a20f44a2a94351b6d51566f38dbb055e044c0c784670192032c6e18dcf082631841b18136a8a30094a1a8db709ce3232a1ac1ab022d4f260cd90f6a6c311c41bf8426a63f0e041e650ffa63e3752744c4031d1243fa998c6251b9d4c7e3138dc2a62f089c6de52d785621adc6ea4dfb8546) (ReplayFast.packedGroup 6 0x2d6a9ddc12502523e0a9d4c87304214e9e01f8210a6e3318405e9288a6c703bc9175361a45e233c2cc535d808a0842998c3c910154cbe3358103250d36de6db8322a2df123421a431589ca2b6a07bc1a9062a03da5eec0af017a45ba5decb81177a0e6c5ee5329815a02ec25c5317864a0c6a970c193033a3b7a1b6d2e11f3a15141b642d585aa016a970c54706d94b5e086817ea59f423c9ec8feea58b433c3139054945728ac1a652c3869a419295cc17f031214b48e9528981c212e2711c06300be388a8ccd19904653c2627184e51e113a1e2468e869e5304e49444ee58bb23b921aecf2906b94ad63d78752a24b199c89252a780b6036406d905490cf0b1c4334f3998a6505a703c0d71a5137d679c8e0702be37d2937c56324dd4a6e2f29262a5273f0c81b82251fd94a3e2b78c8ca5134d8c1ae526f87263232934c39303ea3232930c2ff026d49561598350a4270c9c1959207242549463078cc8a48f07d4931522da45a1c924d0c33f134148b68cf8adaa27344e44675221835e156a909cd2f04fd3e7e061807a9dfb3c14770857d1df93dde7bb8f710c4e3e7a7bbc62b0c4a3dda901c6690cd629ca8f9d065205e18a483551ed85ba30561008c14960b2c142e6429b85360a5c7ea51e98f5e0bb28ebc6530c96196432f92a0a39f03cca1a4c6d831a31b22fcc0cb0bf1472606a93a694cb00945324c7b8d2a31ea0e7c57b039d471e21f9360959b191c56651bd81c240426d2c6bd1b4907a629781e8987311cc61c4d3981b234e237bc06d0ded46e603392549b6b12146da4d87891a361a8d7c4e3277519ce0af93a88047008c33951a38d764cba8c9c05f284945d60d391748c8319a4320517d865249a2532c01914c931ee34f8c7a8ce7005c33947b78a5e1eda66dc52d19b50206040932897432e5429c8ba0a2ef4a3c8b951578d9247cc234514b841a08440f192fca1b3034466046658cca19ac5634d2b81a24ad2636c0c328a52b6e0ca943895a706a48de4acd8c9e197432a8c6c958b10542088cc695770abc1104aaf83664a9a550c0731523181c71045cd9576173429c8acc94ff184c66448198ce24d547a181c524c5205e2f384b290270734298850f2829200e298914a8bbb03f486c45cd8b9a1aec7778ada8b9b2aec4098a7f0b9a455c56285dd15b6143c2ad81af058e200a2eec81314fe2b142e69177102e1b7469545cd90322a845488adb0bba17342ea8c3f15a52a4640c8aa1265e1784548481390322a848ab81d50ab61edc55784ef0a1e2a4456d935d27de204a8bbc8191542455c8bb855709522a4427d935ca2ef13bc286935d15212066557917714fe455c33488190ab606bc9d15177a2ae07542ad8819155d455e29491e89b4b19c46d24cf5866e1d0a562ccf50a5e2a845628aba99eb124c2ab84ef0a1a143c5488adb21c633d2562c49309322a4428685570a5214f4562512f8c0e346287fc56517b143e6337912e903313bc286850f15222b6c40c8aba93b3179c4ec50f7951e20e4537501ba036391412b903aa1d7183c3098c4ea1b714ac301842f075611aa808c4890971403e03a90eb04c9370e1608dc28987183c2618908914f229c3164fd980960eea7d8c613262a4fc42d44fad85520884157831a9f5717445f04c77a7a631da2c5c58b0bd934ce3348d329e53455c17a4839866e20e2772c2010b013a263fd8e7f8f722f62739c033073e507c03c45818cd61c1c34b87890e9219e42c048eb80a623aa735c65126e138d620783b49c4f063c0db4dfb8b6250226fcc3ad0b3537ce28f81589bcf01bc12b88449bab009401493fb1a6e0eea6e9ca83073a2a12490c6bf1241029628287b10f6a1de439283cb014a02840db491d88fe151c27183cb123a14126e8c82722fa20226e7c47b239d37360c28043030501260248045030d372e2c985712719372607581549b8f010c0484c6d98da0f6a54eca9d1569119e967846683d3190c32681e891d723ac24086d69b8b00cc0618161239204fa6e1c5d90c264b0c9704dc1893618b26dfc66b21f108be2ef8e73240608ba6dec39d0afd36ee352846c9b730cbc0c14db7a5120c6a4b6c96d1c6a384412a8e269a7f304c29c8c2e99631acc1b94cab879216aa651c6bf065a34fa56bc607096917362e68ad6993b09741bb82e8991b18142cc4c6b840229aa62ec32f028e44c4136817e85ef139417b4c578726106c5534c55866e4a6a61ac10d1fad135e25f839d09ad2ebe303807295d7181c61a4ae988ea067c3c34ab3865a0dd24b6c96d202209647dc496d84b6095c7d849678d4a3eb2494c1a9257123c60658c5c88cf4b145d743cd88ae48b216ac0af043508fe1f086c883d3181c48a41a385522c3414340a7847e16744b380a705aa370a053c967014e37540f48dd300e2068c1e68dcf0912119a1e6c1e9195508fe0f48dd3125223c46e581e91ba608fc6df85a305aa08a46e142d591e2372c0538dd503d2374c0388de71b76068c07182a70dee0b546e78dcd06ae315c23983eb07020f340c985490efe1c9c0dd496783d2374c494c0d901b637ca478c1e91ba6029c6ea92131b8623c406d8ae891e3029c6ea92131b86123c0f48dd300e2068c233c0bf05623152053c1e91ba6029c2ce859f1b964cc4182c0db1d11029e0f48dd3014e36fc98b84671b9e029c6df8cb11b86)) (q (ReplayFast.packedGroup 6 0x181448a4b038052009c00e915f0c0a2c0a989c0af017a12da808d1a720212c0e03885c710e634942c94b01960213e458153098802044c7a15303a72a272a92ac1a924a94b269d282849c0f381c09b52b9816202ec0ec5145a28a2bf2910c41f275d47d629486b4a3d34f8c61651d78a3e1aac33051cd88720ebc045938c97a30e0c5e851c585024d7414251ad8032021c95c51978d5e15828c3c5290ab545c625f810323d213628b3cea527c9444691087da974314bc2b04b97974214dc29e8b96a1df0cbc85dc08d0a6606126dcc1af1b7104ee09d90ba894b0b1c2524ab38d7e074c55950c98c1e3aea863c833220142ee40891b723992b7619b833f15b9079e14281e726b93cae3338f2a8e2f1c5c28d4ed98faa1df476c433395f60ccc59a4e3d815e444271dd0bb1c7a110421f8e3a9c7b41bc2228e3ca17738fc840844320e142e61a79436a16b4ec48f081f501fa3f5c9dc902aa0af0cbc82b44e189c20a0284ec1a9283902560698094a0bf0cc46df4bd98fc62f6282ec7eb0fc524fe05d942b127d0d6e1ad8235056a222a82cc607270d2926100856514911f7e3ef8e74a0af181c04682869d771b749a7862e8fbf3aec3ef4dbd8a322e52414c32926ee20a2127cb93049e2ec26afc3291abd135e6de936709ad3a267448dc099cf339c69e8245045d415618b918681bb03749815053897e34ca828c6bf03aa0dca827d07b1fda169484641bd8d7e0cb48d641b98432174495d409d837a02740dc504b88e60f2a822c51508653fe68548ff90b464272816c7d70e8219e43e4502b865e02343038288a0530cbc3028b629e074e0c78150278ce21a32792c4ed1e4916262c48f0a89b7012c26d50238556475a578c49f09362bc27dbcfb30d0e3eda801c2c70ba2417a7d0cfab175618ba2b5c5e90ad617a47ccc6890c9e165a790c57303c2165278fd2b70a661ac42364cb7807a016a52cca59196d3c6e78d816302c23a2a78dc0a702be380a78bc9dd0a7a274a786c6250c56417277ccca9238614bc1204ef780d24c4a778cea51add3b7e76f8e3f019a38aa76fc0c5018e40d275fce4302ca3e0a71bc6a10d5a0de2700ce01003638da75dc73d04bd3a962ec92c89d471adc8504e37843602f41eb4e0b8802458212ac2551c1537be1c1840121dd21c61f388709b6f42d486183e32199044e0f0803f02260b52586c44500660f8c1be83ff28b60e82464c05f00ca37ba370cdb7069d15de2bb81148903183c37043d189020f4244dc32706351b5e2ec8bde80f711c422084a123ea01ea2c8c39d1179050603081408b1313b4272909882e747146204113a5b205cc089447789aa24720b9c17325b10bee78082fb1de105ce01f8172877b138c77f43418d261984117c4cf045d0cee0e685311b710bee3148f06845f133401541c5a11a18a481b4113822607840d2c03f042215bca0d417383c2465a089c11325b105c60d281d8822707849d384010226103c0f0841104360ac414580bd22ce2c34154859d038a01c41f0803f119216244398ebf0b760bec0b886250676429c792902d218a432482e819b009e018c98f80cd0dad05c62008ebf067610442c485bb26aa0eb42c88c531d1e103c2ce822f02e232a4312862b20a641141a08e3682e304349848bf71eee05c40b981cb07790d068288ef900ca0e040cd8340845f1004117433b88e611dc23890ba85f7044c20882fb02523bda17dc41111364c22117c62b0c4a3be42fc9050822710440e2840f0802314c0f08215022604748b38121045e3a8c1548b0d04364b6410982b106760c8c17d8f7723e60d6481a862520750bee2ef8aef16ee0b8c67b910116fa0bea751c6ef25b1226e1f08c531d4a08bc73784011d92103c76784e703c20aa4586821b22ce3a8c754828b05623aec0318ed30336120444d80c91d1604bc7594ea5838a3a946298edf025e3bde0f081c518a62c3410d82b12112189c81a4edf83c22c3410d82b11eed3a9611781c5081e100462983e103c20aa4586821b25b20a2c158859d1d4a189c7909029219e4304072806309ce11fc9564ea59de6415482590592172139c815422f838a01c40f0803f1dbd0716629822f038a3a9478f4edf81e24ea2752cc530242421a0e2c1c5161a3bdc1f08401045e3a9476f90390c52423a76fd2d90b3a078410d828b22ce11cc029812f02423b7c78d8f0d00ca400c98f4ef783c200fc10d80bd04223afe1c283ad08693a9678b812120f908be117840f0802314c1f081e11dee0aa4586821b22ce4b641588ea51f3204bc83e4ea58b3a013c8278473204e3e8427383d11a4e415c7528ead20463afa82bd4571f173e2c09790689f433e84097908aa04f11cc384919f0f02409c27383d0a09f3b4486690a321a2139c9bc502b890215da813c04f20b640ac8529023819a4f2277bc40f0802314c81381e105522c3410d916705160ac477b90230c52434a811c0cb031e013c2a585f92046426c863806306b211dc8b89280a04f063c117840f0802314c0f08ed1219a42fc07284e705522c3410d902720ae0a2c15880630192467424090d09def4fc4827422fa7760494207840118a607840fa8215161a086c8b392d902320a2c1588129042627641178f271e3e18a477b422fa0fa4f649f8822f09ce422a9f8d0570bf2416a9ecd0a30bf24292117c359045e) (q (ReplayFast.packedGroup 6 0x31844454f759eee3e747d186291ee93c6e14380dd051130d68118c35291139f678d8f351e36492c73e49d18a6e2742a44d2dd0056082469b54878c0a15cc1038598a90b25e423254838d2614ac82c51178952180c1d691c3222d30a65da8c29181622845f1489f8b9e227aa40c56924e151fe2e88613247d2c061c98b00a47f48fc4fd547d8cd219ac54251ff8a66180c8ff54758cd219ac555491ba3a211a2424c0710c1e2124317891b056a181ca3a547b93ea040c6064993948a040c4c95351840207fc4fc4c578986315c9a854798c1e3b6293cc20124f1519e91d863b1e554cc699884b08b07199c1cd8582a8c705bc1424a9587362a52798c6671e61455e19681cb28cd11ae364915708d54afe56792bf15612ef62bd8bbd073a518a658c6a5196144563339114a8ef183c2e6547580d6019c142547392f234a406d846ca8e30914a21546f8d9a1192a36d2db245d47363f191cca8d714c40e68c58a65b01041dd47558e821d5418440898a66022499653278a6602249935469828e44c2a1bc12b02623f5a9c4c533065a4adca1b810d23a5460e9c4834e9d6f460c1b94ea79d6e3a9a8aec0db22b9206e05f84a31035519e087911ca66b00a499a4309a3b617741844e5da762173270dce1b0b4a397284dd09b0b4a3fdaa32c6670e0945c616d917093a314e44e8474b82062faa17bc74b05ed44f6112913ca8c70e645c751cd89c6169a87fc5cb21fd23ae00e91cc8b2319a42c843e787ce23aa984c411261146b619791aca3af1a4c8eb4a498cd629226e2c18d1b894f661008cf8a75314042f253618be635ba44fc613113d4bb61608264a2ff0cb43c45161865e4f62117d1d1045d01ee063807a959b2b348b08598a1732bf49b04013a2fe004a855c12b215519de0e98531275242e22f2c10325da19da226c103089a509a101c5e504052b766db8add07922572a30c979192e09faa2fc6b3051140be7dd8fe3044a40baa2ac87d01ae04da8ddc6bf2375514e5e08075148945de0ce917681ab035413f523798c2147457540b580d6019c05580b5246d51460979422a84b0b1ca124ed99db239d2a1fcb1f160e13c458754398ba2311216bc5d9180d011602282d68deb0b8c37a542b883e4172a12c2c11449507e11282f4a2431764590505d912641747d54bd98b96159c8908bd8a6db4db46034f31873a3cc2504c2c705822822a0ec9eb139e13c44ed457f8bae15fa127cbdf049d1fa633387e8a83330a460584f118894df65228bc100ea273a662d37d0a412c062498cc489ff2c0427a84ff1615254619b8950a82f0cdc5ae53f18cce3cc25c2cbb7170a107c5d2539d99da4e4618d835327170c6c0d49130a68b13cc4e74adf867e0cdc56f533d8d661ac4236846b2652036c36240dfa572037a998d39108d547d64d08add1b6e4cc44ae50b3817a4e2a857c60f26893fce2d0859f1fe53ed62e48eba8f131a4c7da45838e0e4cf491d87890b0542ae87a813103110d0600e802900da0d0421b4db7867e0cdc571487190e242ac8fa90b307d242ba438cdb710e242c41f590aca3eb0fbc1f290be99df33bc1404bdfa3ea2f7c6034b91866e2e425efc39707362f7a8fac39907362f0286ad0d527e1427e294939ca03f0cdc59c45f7a13e407c2fb90a6a3771a4c8fa4e8f8d3a1a4c34d80131d1e46ea944d24d25115036780906505e63faa761c2a303d9251e03a8264927b24f44a38ec2a80f009c1dd53f1970a126c5d650278d7a409a9f6d3ed0b42168c83f53ed9fce167c7f853e5a10e41d42228e42a7c700741ed51bb88da10da8b4d1bb265245a425c44c984ce13225c4c65b0ca22e22641c0e119054336612853d186d229e30788a6a0b73c34869905b0c5243329eec4ed20fd4cce2f184b2a4d70494935527987361614999457f8cd21c1c3c4839b0afe18ec91d4c7986f20dcc93c82a518f14f66349852d21f14dd60a4802a948712a49ba49919322040c5215315867e4c529eac97905114f3e296814b27f14e0e4bc8c97051113e69c18aa509f22aa28bdc56722f5496e301925b0b354f264398c8ca77708049d853b9858228629dad02b01ba415a9c0c28727020a229d7c21914f94d3e66391d115d5468610081ff13ed0c8e14e832299cf184c846493f817224fa0a6c01f029921d643a8ce69bab00846ea4d37a04634da401c6bf100541560d490549abf14b46af4a65804e299263dc69d18f5408e2b8934e9193018446443138626408a63ed1a100323cec34f869d0d2a1a4c01d803d18f9054e35d8152a2f3013c8bc47c783321f1a40cc5e31031372e3018dca98bb0b9c62e4de7856a379a6eac01b1ba9458e064916291e3064c47853ab80ca4f3a9c6d3ed27b9174e2e993e499e74ed46795303a7da50fa4e4d30309fe27229a3c01d0116012c9c652c58c1e1fe441993470c5d3c3678692c4a753074c29892fb01d650da5becb7d22014e9635186a705010b5e13982d6a74314346a953958d7e4e1e0ea87b6a70713fc9d0537985b64de299dd02f0c4e41aa8f4d41923d105361938027003250fca038243029a02fa86fd3ab27a934fe69f853726752e265c490dea5934b24140537982063b5a8b3c67522cd04b609692faa6ef074c0395367865e43e29a7c3ab1b253d0e2b78f43070630228a0c5310d7e4502117c22f0a3d465e3519196a63f) (ReplayFast.packedGroup 6 0x5247eb832f217603ac034808d283a0eac86d8aa7035a4d941a741ad82923f5c19790bb01d601a4a0e90230cfa023486d820f016e050c0d686c0841f193c98e865302923f5c19790bb01d601a405b808d20ae222c103941d23f24d3c86d8c61291a0d3a0a4c0b7011a14cc1978605037e083c9868cc710d652841d587d3030e4ed4103941d028e052439c937f017a47dc44547d38c0a083c66383ab0a66528408687d2841f25ec0e6808d0a660cbc09281870a66083c05b808d0c0a4ed479c8c53283a05246e5497ba0460eac2b884e919191f4e05b941d27691ce68c190db26e902de05b87390b1e13a466340b78e7202dc197860503963f5c85d80eb22ae34942cc87c3875a4e0a39cc739016f01b405580b71a0a2bac55383ad09711ce60e58c348be317c439c8ad88be3479459289a300e62b643e18c4b0cce268c62291e5164a17c45f1897b0936313c45e87d300de107c61d8c0b1abe03f42bc497b8f864b1c62547c3934631145ba8be309362c4c8f28b2500e61f0c122823524f6313c4bd87050f522ef461d852d02964fe45328c8d10e630a25dec70d0f2e107c223926f1a952dd68f28b25134601cc2f8d27b0be22dd456c8bb58e161a5c3b1874921692c4e56c81f524f635ea3e1d1e5164a268c039927b15b21f0c82b81f51af51f0e2f88ad916262dd482f87c2962717c41638b748f87268c5f191e5164a01cc93d8c4f188a0ca418d831f15b219740a5870d0d2e30ec3cb87492762107c93487c29347268c56c4a61848a073a4d1c9a30be20cdc5ba49a38be22dd4335853123ca2c9419489a31876052c8ea8a610fb606bc6e688749347268c5f18c4f1487107c24049a38cd617c45ba91d514c219ac3ed8dbf0d2e06bc15a87491fae308c815435b948603f48ed873f0e8246dc3b1835b1345290e299808d065e3f5c0c381af1e5127ce07e8db88af319a42bc45f195b217c439cc9f305b6290a2f8d2ed18f617c41658ab3188a4794592824306560c7c0a593068be32c4c2f886bf0e71128e30384a3264e4d3a2f8c5f112f61ce40e984af12092c4e63d91e5164a4bb40a18b13188a3a0c32f8d3d260d17c66278c7b0e72074c5da85f11fad1ce697691e5164a311429b8c3b0e724daa5dacbb517c612648f28b250d2a31ec19586bf0a6243e46258467177a130a976c33121d64bb2983c53718754bb656c866b1041479656c866b23c949ee3358ad8a4972e8c0fe874503024bb28f2c33f21d6208263dca6105862b62521c84d18151f2633592710c7a454a2f8cc4f01fa074c35f8531011a1f246258a4326ce45842f88c7b1b951f2656c856704022b649e987c89627328c0e98531065a2c4a88dc2fd13b13c269ee8f069c8b19bc2cc869b0cc116267848588856f2a8c0fe8a3a846f17cc77841f98dd211ec03280c3196a31940da81f9046e0adc8764d9b8b9229ea6a6c66728e933e628c87c699c705847214b9f81c615724c9c993140d2e767e3903b04b639125cdc20d1732345a596d38f16592e665cc943d14bd2e661008ce2972f00745cac69512f2016c05880db22d63a3a41fc6bb107d2dee3389306965b180c69293bd22f906b61218245271e06b49a74af58a7a08b2543c52f0ab528a629c822c937b19c492545fd8ade178c3388c0922ca02f415883d726a908b61168a868bbb174416082191b362e8a116c9bd23ca2e5c514822d173a01cc5cf422d8a62353459681d314521af4196822d1736184c67c8b990cd62e742b485dd15ea27a45bd9221172a3f4c07e944e8bbb0b742fe85dd24f52e5e8f289bd045a2e6c3098cf917322e5c81486950c322bd419f882e972f353459691e50d7a33e45cc89bd22c22e5a4decb87137a08b45cd8103289e2e722fec2390bfa476a6a6cb9d045a2e6c306866b0ba21ef267cc201045a2e6c10c911a845b08b45cc8ee5150d2e7e57a825f8582097a116c22d14520b0c543422d845a178c8f2422d8c0a15bc11694490b264b740fa8a8719f22e7c33890dd1e8533e62ef8cf896fb18f43e444c5858e4fda116cd4d165a2e745438b7d045a0b0451484c509562e62262c4c523cb3bbc5cf44c58c0a15bc35e867126aa178ca5192910d1216f48b280bd198508b65be8b9d150e08b430784c50c5e2e7c3fc86710fae4d345cc856f23c908b65be8d4d165a2a1c10a82a905b62e7430784c505ea18bc5cf8331067e1fe43fd8af50fae1d043969317269a2e8c116865d173228a40fa94a296fb353459685c70bbe22745cf42f596fa0bd26a6c2c7150e19aca0044c58bbe131212fc1fd04be0ddc6a64b098fba2c22791c4e309da3c8aa57c2c70582287aa56c0d70fc150761048207005527264e4941ca9573ffc2728ee6a953014c0328479230136ee3518dbaa343468453d81fd143d529e143828905424b2a984d30910ed529635386a305a247e492e8286a947178ca24424d80e60932a50c06700da11a2a4fd0f308a247a2a4ec66b090220448db85192449526e0fe872e9f6b18347da46358bc218d2a4cc6bf21cf19bc87352878cd64a1aa27cfab289e4782a4bc267041952562d7920891331c043bc84ed08fe22649515493858e260a9dcc2c72771491605e9244a92308644c7548f85524b7c13f493192623a0aa03c019280d5236152889aa1cf180c87352398d4a48e2a45c47f1fcd492e2f1868a9eef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x172c2ec85d1184a30fca0c45cb93b21b64347864f1b26172c2e88c1b0366275a2e5cb570b962d5234fc7210d3d001608c8004822b0a2c05f400582563fb477185410772001427384031fcd00167718fe90d823f942a083b907c2100c7f393b30ef61dfc372912b15b63cf4002815d02da05d47b28e130066030c94a400587720f842a084031fce4ecc3bf912b0d823f940928f65031e04540028713087a110c6548e128e270ee41f093b30efe1cc43bd87130d823f941bf83a108a2151c28346c18a82102c1dc454182563fb47f585410a9605822a0c1250a823f940958fed1fd60ee41f08f650196100420881191fce3fbc77184e708e617e40c7828b07961c84940862b06ae4b2c7ed43cb8ef21c041e58011022915060958fed1fd60ee41f081251eca01f40c980cb08ea151427287350a8214543af8f3d01d20c54407870902ba1d4436084a08ebf03ac3af86c102aa12840d4917906863f8a3afc15d02ea1f44709473581961cd43af87a10e521284713815d0d83000421e84451b8e384a1dcc001196d0d560008485096d095e56d8f3c82c304947b240ed8c4a3fc203dc4451ce500063e980d71eca064c06d8feb0a9211d41dc80c104ae12843d08727036e03b474b80d71eca0004056815d02c201ea12bc0db1fd611143608fe481db036c7f580d71eca152423a83b9018200bc0b287d11fca1b048da8078800314541aa879d1e7a0004709816104ad000600085150f3a3cf41aa815d01a23d940af8e9701da23623cec00106aa057407b87a51fc50d5612b80cf1c26036c7f5847500020ee4060854903261e947f191cf1dc61f447f283550a821d7c3ce4355816213b427283551fcd1f4622291b503c91e9635b91a71fe11e7639481b6868300f408842ad88e23fa2069c0e900fb0464771407b9b923cf2000c00101b63fac2a48256800300047f380cf1c26095c02f805301b63fac23a83b9018202c403e88f10f36128421e8441088a01ec7f4407d8f4a036c7f58475077203647ed8291051a3f8c7ea83410f3e1e74693925f0dca01f47f4838108824ecc6e7842509da3cf428a8ee3062e45d203ec0db1fd6030405787d123563e940f18ced055a094c18b80d300f91f4621e84450fa10d061dc80db1fd603040588d1f094218ac21e84411fde0d047f447d19fca0e148b745ada2de3fc21a0c94b22de4b4c2d6834080f74cac7f24001800201ec7f487d10fbd034e0b08f3c80f7036c7f5847500f61e7492f86e501a61f7e06c8fda81a7036c7f58291051a3f8c7ea80cf1c26034c6f78fe481a7334c0f285150a32057482a8f3c80f70ee406d8feb01821284220843f1c263f940698fdb052601ea000c0010fa7033c70947d181b63fac314862b1fe24b547f7435599863fb2000c00104af035c7b2407b8c563fc41aa8fee8003017c06d8feb08ea0ee405787d111e2000406c8fdb0fa63fa403d825304b6095c7d28ced1fa91f4e02c86c88fa30ee406d8feb01821e6c250844508823f947f484010d910ee606d8feb01620f841dc8fed07de0fa47f291f11fcd0ee606d8feb01620ee43e98fef07e21f423e9c3b907c252543d2c7a51fe11f466618fe48f87059458a933e8f4b036c7f580d90c523f6a1dcc3e101b63fac7f383e307d63f941dc8fee8e73048c77143b981ae3d940c983b88d83036c7f580b1087a11049958fe8877301040678e1301ae3d9406c8fdb0d823fa41c2812b02463a5c77180e507721b9c8cf92a287730ee491a858f1f491b0606d8feb08e6014c0678e1301b63fac22080d71eca03647ed80c10d3a3e9401891ab04b61ba43e887270a921a7e15e81ba8d3b163c41643b987723f6421e8ccb1d2d196679090dc8cab325464986b48877159c04688b90926315a136c3370c264f42107c2c103fe17643ef4187830e08d46784207840213120e3d48725ba17a49fd41ad841a0b447dc41978ce21a220a4c3352939002e32a931d0c0a002c2c983ad12f21a7c02d8881015e3444142400b8d3a181400581970b1e09b40a441978d3e196432a864d0cae18143e18e448017195498e869f016e18140058287234a325c1b7400b8d3a18142c7814909d2002c05b91b10d3e065c4bc812f187e23e41b88206832f044c30586930d3a163c3028463226602dc32a864d032d002e34f80b7236218140d6808509d2002c1ba81c7040f1a544bc8c3f0bd23bbc30c8cf7105d071e08981c680171a742c784632362081c00581c722d9081e15987a4838f1a4c34e858f08c644cc32a864d0c16065e2e28196835b181434e858f0d2602ec0d68027087613a423141ad8c0a1a742c79319283a06b427481c6832f183c0cb41c7838e1a4c10389790bd23bbc8794207815a322c5d041c7838e1a4c7778b970bd243ca0d6c58f0d3a18140a4c4e908d902de337832f011a02dc0a48fd7217603ac0d68a9110a245848ff91d3221202e405d8e8f04a23dda0d6c1491fae0cbc85d80eb00d206b482b8209040e50749a784e9204506b60d6869902923f5c19790bb01d601a4046866f041e50741d590db154e37f418c93652365083e0a48fd7065e42ec0758069016e40ac360938f1a4a32341d5802b048a083a360d02b05420cbc0a490bb035a1a6405b866f029648dc95041ad82923f5c19790bb01d601a432781ad205634dc64b8c8c841f47e41a741ad841e) (ReplayFast.packedGroup 6 0x3a5c00083ef101200240068043022a23c204dc09900f2384c0528feb00763fb42a280051d2e32a422b84591fca13544e585591aa6155c35d811d135a273c77182c70bbe041c7ed8fef11123f9a04cc0791c2602947f58fed0a8a11d40028e9702ba32a421e84571fca00dc26a83ef013212843cf87730f6a0e9c2288508813302947f58fed00f2384c0ae841b1952115c7f283ef000a3a5c01b843d2386151423a81390136026406580cd1eca3f6c08e826923623b8c7ea8fa509ca07748bb84bb0e2d029603c8e130002121422980a502ba4e62052c00100f2384c2298485273201e47098453090a3fb40b78f65086a01ee2a380051d2e0dec1c283871fca3f9c26a83e509c6029203cc07b00f23d9203dc07b070e43f403d816d1fca122c7f680051d2e3fac008844502c63cf408e8ee3018e11d4272835480f73fb47f381cd1fca095c7f583e900f507367f38fed023a073477142df823a3b8a0e6c0051d2e041e9e0912d235d01ee7f38fed000a3a5c7f5811d1dc6151427380e508e6067444c85770f62174c2834079800a3a5c7f680c3032605942a38011036e095c3928fe51a4e46bc0e640438ef23fa4245848d1fce3fc4271861307a100460028e970022039477180e70085004600880011a1e3fac0838011070a01e421e8041076e10447f786250b5901e67f58fe708e601ec7f68107047e031c0028e97005e01e437687510a8a128211fc3e9047e3f9a083c07b00223fac06380051d2e00bc0008fe9088201e437386fd0212041c1f0887c820f00440028e97005e3fac7f68fe90882031c03c86ed0ea211c400084a109e232f46878fe680f713bc00883931fd6001474b8041081e04c47b281231dc601ec7f381071fd20e1416f818f2562277a16fc5491fd5041e239804f018e00bc02f8441070201e44d486e70dc61bf48cf86cb0eda041c99f82df084e13ac2b6864080f700440988f6502463b8c0c78feb000a3a5c25a85491fd211044ef40119fd6001474b802f1a3a3f940f286e70dc61bf43b6801107c20f8c1f783f11fce3fb47f7807b292a1b2408481071fe23fa426985f5238d00467f58fe503ca1b8c3b686e70dfa11140028e97005e01bc25b8fed0022134c03d81070a823f9c20280a10d9208b47f4846519a614d45bf454183ca1b9c3b98d270dc6111402f805306fa0ffc1d086c303f6172416f911480f7001474b80e50e7100460f286e70dfa031c017807b0022042225bc1e50dce1bf406384d51012004403d44b587fa1b2224bc44f06810d5602f80051d2e0004072819d233a45cc14587031dee1b946658f6484fb000413e935283f3063c0028e9701ca013c0b2802f00ca347499f8703233e44ac37286fb0e4a332c083843d08863f94020840b076e0dec0fc86ce855b10f42278453055a3f9470986e70dd21b9402f80c3233e1c9c24b8f3d20420d5224bc0051d2e039c6368dc50a6a2b6c39c43b9a67e3b8a1aacfe700a6001474b80012916064c069920b22e60a2c77181a70d890d062428001082612d2156c0051d2e10f42298ccb1c25095e1c2804108164a7a0e6d0211fcd06360649230831746bc24b880882f7039495140d389c613b439c8fec8143000468780a101a6062c7f285431fd6001474b84050d923fa40328471087e04c47b281230196277c7718e13009e3be40ae8e27101a1c8c92f91c70c22489c7f840d3814204c40508f65080a1b2439c8fe51fd63fa421f847100ca032c2a180051d2e0004027818f13be384c0338ef902ba389c40687230516497c05f91c7091e18447f840a18ab2034c0508ee31fca3fac7f683ef000a3a5c26a84e5170d034e0ea81af1fca3fb40028e9709aa34742038fef0d22177c9d18b4e814304742ac4043a31a3cf2002c5410086009c00290fd1fcd010e0218340800b0f0408c8ee329160012049d22d18d900160958fed0d823f941f280050a86139c572877f0e623bbc283407d98a63faa021c0430142384c0bd800502561562021c0a11c2605d479e815d000a00040958fed0086121c20181191dc612d4074854308a63fa428c84e508f61f1a021c12b1fda01f47f280a11c2605d479e80050a623f9c1f2804308a612a47f4852309c636f2021c07d1fca0df40958fed00a60284709817b1eca05d479e818d00c2010c0ae80050002024c0e68273241e3e947ea803903ba46bc3bd80d30d8d07362a18fdb019206dc3928d27235d01f66298feb02da3f9c23980a11c2605ec7b280050a860574065812b1fda0fa403e416d8002343a0b0c43d08ae0ab425040a182c20284002812b27cd01f603e818f1c4e139c1e58720814302847f28001081621f2050c0a101860582050c0a102563fb2050c07d0142139c7f38005006605742a1816d00f21ba43938e27039a3d920b6c44508863fac8108fe8814300cc0ae80a10efe1ba48d781e500f23f9c7f5843d090e000420184b481430574002854322561c9c56d8e271e7a05b47b2400587720f842a086c11fca001425b815d06aa10f42298e130066100c08c8fe71dc6028403c88990dc502861dc8541096e0d5400284531c261b047f284031fce04ac7f681191dc6139c05080c31dda3d943bf816d2256095a1aac54106aa00122e5c4f9257d12de00081251eca0ee42a084031fce04ac7f681191dc6139c20a8fef000a121436084b70bbe)) (q (ReplayFast.packedGroup 6 0x40242d190c080133b548658f27216e3e8c73490d3033a151c0c54005815e0a9c1e74001808e05b40088fed00023fac02380091fd2001474b8fe5006e0dfc1f7843f09aa0e7c3ba87310086101c7f785df0a8a1422021c0051d2e3f940048fe900023fac21f80111fda13541f7948516f10046008807a800300447b2813118a600447b282df1fda3f940238403000234a47d28043000a3a5c072804f00123fa41bf803700ca01f43638703278101f60048fe906fe110c0028e9709aa00dc04783a501ca07ec085807d0df1023e0028e970ede01f638093c0808f00447b2811d1fce00447b28ee3011e3f9c0048fe9070211e4771807d07a6011c2ce8618808f3f9c0048fe9070211e4771804700fa0f4c04c870324be221c213409f862e448a04ccfe71dc600140bd8e9680fb001474b80e50efe44ac95140479dc600247f48fe7087a011c7f284431c26001474b80e500123fa423c80111eca00ec6548d2b0262057479e8fed032a0f94273880907961be2023cee300fa10f40048fe900223d94220843f1c263f9402390d91a56057479e8195000a3a5c07280091fd2026438191950a3204fa04cc195000a3a5c7f380111eca45cc047c4e702623fb2008c011011e0292008c08f1fd6152406580091fd211ec0028e9707c200447f380991fca00dc1bf843f09421e7c2028773270a3fb204cc01108023f9a008c3e1011e00447098feb0a92032c0c980091fd200041c080991fca103c7f684e320961dfc69387270f3e03b4413409980123fa41c0808f1fd61524065847b087e12843cf80d31a4e412a047c0a30826028c6298fe5032600247f480051d2e027c0478e130886332c0c586e70a6a467c99f8738811f028c04c819300123fa40028e97011e3f9c05081612951023e071808f0145027e071809f014602640048fe918a63f941bf80051d2e11ec0c9815b1c26023c7f380a129520424693925f084a0e5c06993b2811f00240008d1f1a42023a0adc37f0886332c8c58424811f20ac1c4801d004e121c0ad920508be4abc35381771be63464047415b88c22b5c6ca4109813200247f4847b0326019402980a12415038e05180091fd2314c7f2837f000a3a5c79e85190ce61c3c38a919f02b6373c21e84431c26048c65490f51dc60cec13e8ada813f001474b8c531fca00dc0048fe901c63cf4073815f0a32027c08440e38146314c7f2819300123fa40028e971a3e34840b185430316384c0b780c91fb600ec3f792a904ee038a0b7c0a302de1ce20c5c44313bd05be05181630a9e154c2a18099000a3a5c6298fe5006e00247f4847b032601940008d1f01ca4d6c054919d02ba384c2768fe71056009c00e83891be60244897808e82c7028c04c80091fd2001474b847b0326019400084b9090e3f9c02980a1230205868cf812301a60ee2071c1772385028e7f68c531fca00247f480051d2e028c79e918d02c1028e073815f0a32202404fd2970ce502660008099013e034c7468fe6813f100c2098fe709c63fb204cc0091fd2314c7f2837f000a3a5c04c83e10806104c7f384771fd9026604c8ee302c63f6c1458c531fca001474b809f01ce3cf403481a718c63f9c11683e50331027e04c8ee302c63f6c3228fa50146027c6298fe5032600247f480051d2e00040718fd505360a640ee8fe31fe24eac21591bd0e4e01a403385431bc606da071c0991dc6058c7ed828b18a63f940028e9700d6038c7f8829f1fc606ac6318fe702de062c0ccc1231fd905be0028e9702ba059460e8e1281c700247f4847b000a3a5c07191bd034e150c79e815f19f1058e0008291051a0a4c7f18fd51fe201ac215409980123fa46298fe503f2384c4bc80051d2e03940048fe908f60f8420180991fcd058600281af026d045639d86fe81db05740b08cc08153110c4d440a5808600460028e9702ca0042050c0c3008725e470940098086384c0508f65000a3a5c0b2801100120ab41a0404380863f9c3b88008808702942298feb00863f941f1847301423d94065843d0a921284054879e814b02847b280a51fd6032c0c9854901da06dc0ae8ca881db002407687711fcd03b60218fe50e4a02a669380d3187102961a08008814304c4004409b87c611cc04cd2a309da01e6384878115c9010e00480051d2e010c70980790022059403dc1311ec901e624b80088087010c0048d91081a10247f58fef091a03b2021c4572655002603c8e13007602640048fe508ae10046c2400980f6057404c83870916002479e8199000a3a5c07380791c263fb440486f90e0202a49e0813f1dc6145421984531fd63744021407b813201e4709803b00123cf47f680051d2e0004048845308ae3fac7f283ef0a8a135403d85050a12139433a80a11dc6272408e815f1ec901ee0028e9701ce1ecc3d886fb0e0220249e0815f00f5026603c8e1300763fb40028e9700023f9c2718099012210f422984571fd63f9461c945b272502667f68fe709c6522c0028e9700123cf407380791c2605740c58fe508ae095c7f5823f0a8a08b43e384110a2a3fbc74393ed0b7e2fdc60d407b9dc6010e08e8f64801302947f580791c263fb420d80051d2e151404c809b02de3d940c9807b019606dc3928721233e4f0477181a700123f9422b823f008610d2004c0cb0a8a064c0db87250dfa1c84036841b000a) (q (ReplayFast.packedGroup 6 0x194c1e981cb06f204dc07182a501b246340d5801925ae0b4c877920f2579038e35e80e306e51b060fe8a4a8bab17542f84689858e26d233cc2c1058e288a339c5990bd9196634b87e90e9219e2320c6f301651896772845282f30cbc35781788c2319c495540998ba202622fac66b1b7e1cbc34b82b503ea1d7492782808197032c2a745e5867e1ae22edc7050e9e10aca0045d38a624d9a2dfc6a31e36259a2d9d2b523c116b64bc92b68b37199c8bd43b98d760ee20c6c191031905de42f81768af337ec32c4577a6124a6a2b6d2d9291d154e58193348a9f15bca5145418d2a4eb2284c4112705141e2e88e888a0b04a4935422f8f9a08ba275c41128c1135e35d84c38a1e156a25dc50f08b50f4e17e83d2896b1a4c5cb92e48197178c2fe90230196457a005c6990015128e19485b2892f2cd41628a3288f30ca418d44778cd61c12232c66b0e0a07f49a14453971a459c5d88a8d05b621344df8a2922162e9a215c2db227a500a1ffc33716d10fee9d480a081a717340698eef159d034e1fd84531592181421586bd08ca0ffc23b867125220294069868888ef2b2c30683ff08a62b241fd8465038e08642e8821f08ed0ffe2298ac908ca2a6c05085e907fe2a2c3f183970f4e44ec55a4465814219a4215845315920feca418abf098211942e385e307fe2b2c3f185690c1a086437a87eb100e02cca1682d9046a4c5c1988fb088cb0fec2298ac90c0a4b7423292911596087c30682190ba211da232c3fb08a62b2496e842b075a2a2c2f084651596087c306821908ef186480644658d7a118617e89bc87ff114c56485e307fd114e2288acf0bb22ad42298a9b08560feca41849088a702842b3842b1932135c3ea84ef0eee36941ff442b885629e221fc2c717e617321fdceef159e10ac53c843f0ce20fec2e387d887f751dc50082c107f510fe56585d128ee17345008fab0f721fec4fd442ba8ee10aa21dc855199210fc795442b814210369f78c0487ff3eac56543fb8c5e1fe49f780a087a71af492c43cfa04652220fcd1990de502ce0fc83a701662c647778b1f0bd22e0a1d3c3a716320f3c1fd8b1e874f2b9c1638eef163e0ffc1368b1a8167114458f8a6b03f2080405983fb0bce0e9c58d80fd18ed0f3e53585db27b107e60fc8b1f15e64e6c53541f983f20ffc1e741f983f2028457b83d315ce29ac1d38b0b01fa13cc25f930087a70b1c58d83d303f229ac48893b087a7178457b41f995ee178453581f5079e07e458d856f03fa283ca518eef163d07e653581f9014219a41e78af703fa283c05b8aff093229fa0fcca6b01422bdc0fc84f3161507e605089a7020607d421581f5134e0f4c58f83cf0142040c21d8453281e07e4206868716360f3c57b8b0b07922b34765440d96362bdc58583c9074e3ac4a4a83dd248a3a9a0fcc3cf281e2c6c57b81f908c21034758446195ee1a1c2068eca88bf3acc3438ece88a70f3c30281fd141d10ee0fa89a707a62c7c1e7843b0ade178c93185970c0644e221dc0a1134e040c58d944f163910ae05083cf15ee10ac1c983970b362bfa215c0a105b63b5a1e9c0a115e6177c2f28a6a879f2c641e78451163d0f3e215866d07a60f3c17e86510ca6193c88786d888570fec58c440d87922c2a204d28327750fee20483fa816702cc1fd4409963a183c1ff8b1915ce2c746358bbe87ff178c05943fb963619ec53540b38ce202cc1e9c3cf1b5502ce573895107a613bc28880a115ee02cc2bf8b1881670284334856f23aa29ac50780b309890f4e33886890d4629ac43384c5248e2c621e7cb0b014212fc53584ef074e03f49e243b98d7a25421d3c2fd074e0ee4585851115ee028453583cf16360f4655d813e87732c2c1d3851115ee0bf40508a6b07720f3e35e89bd09662c642e39278877329ac05082fd16360864000940925be084c0e5931b0206269a1d3c2fd1b4a2c6c10c8a6b0002502496f8abb0426072c4d3931b074b040c050439f9c3639a21c5c4c30b990e06163885c832f178c0cb437b8a5e44ba1aad0ff22323cca1a0c62d19921fec31b8e7e85bf2eac7d542ada8a601d4a2c429f820615e214dc4ed0f850a661cb822c851b2bd45d2427d92a6165212bcf4f19c63e0a11fc1f922be319a0fdc6b306360c7c173944083f3319c1fd838b0b3107762b88598839b0d247df4199a7da4b3a0c5c99f13ea12ac4f74187931a29640d991a082ef155498b416f97323f120b6c32705124e9404582450055058e12184a282c3183c2998607087503e628e80f882b719bc98f413f84320002084c10313c903b6299832f011a061c82b40e3a86a04da051c52f26e5028655482db01462ff40508fe117f5028e0518bfe81971814052d291281e206402692288147032c5c585e1014a028c554867109562fec2f187d90145034e1fe88188197029488d80a2814b02945fd80a18142290430280a317fe2aa4335870b0e0a1f8c8a38fab27622ff40fa940e814b2d1c19b8b4710ce2aa2051ceef180102861618aa8813318341638fa0811f07fc4fe407d80fa114404785f307c217ac2ce94af041a0b442088415080e0bfc7d99031206a40cc01c8b0d07fe0df4715877b102a43d2047d4af011e0b4417f9038811f177c03ec2d1284a08345cc82ff1f6501ee2ec89ee808f3bbca124043a00e43442d290be8023) (ReplayFast.packedGroup 6 0x10e421b80270176045c1388ded1bd637c404d8dd684e307243bf878c83930984197805d00c2017c031852d04e2052c6af88c9030a379412282430f0229940e4810f086244a23c0c52d065e052c0c2842d039109c613880b71a9a4b8c030806311a230ac2e642718a5a0984197806100be018c3d0879d0f2637949758de90f0209c23c9c7a10f261e760308063074e02846ba866910391e2646f833511811c6645a892f112d0986130808d0e3209a63ce8537121509863cf852d0f1a1e942968087011a0184032806310ea1e8413487891ea63d147a882ab1a5e331405d82608f13126c29c890684d30234134849b04e30cd445d4269865e19b4030806500c63d4c7a2827104d2361c3c48f471eb2189c7a686851ead1e966da85228f43018403188b51856225a3bfc79d0efd1e7e046878d0efe1e4c3cec73b25dd1e4e3bf814b0f011e36032806311c625943c5cd470f2220dc513478180c2019402f806319c21e4c8db873b11a235d4474477f80c2019403188db1226351c29b87f312161d740a58d7511751dee9b2937f069d1de66f486b71bed1dde33492f285431d640c08d0c85330a6415087758a1e007a39ccf3b0f190a86150873910c90a864be82a1066201940319322854322c414c853100c61dd446b86950542056c4b985d9040251e44be42a18eea235c14c8ab3056a074c35f805f00c622340fe8c9d05b24c5c1508c6f12091dd6497876f8eb21d7e3c8806300ca351c4be454199ae24ca14cc06100ca017c2a0875f0532256c4998cd70f7e1f148a387a90e3e22c46848865174622343b780fd223e25123b7c5410ebe0a640e5806500c2256c4998cd70f821e2c02f8fd70edd1dc649788b08edf338448c4299853214e449b4299803e059c28884ef0d7a19b4030806500be1dbc3e2871f0eba1dd449787710a7a247c8a78d090532388442747758a6a228a3b8c53511811dbe030806519ae14d448f475f8a821c664a4853d12751506030805f0ebe19b435e801f0ee21c640698511127623dc05081670a8245fc2958859121e34243dd88a08e331dc435e866d0e32059c8bf8539109d1c660b385410a561dbc38c8539123d1c6600f84ef00c2017c0818d090e321ea426f911f0a220a6614c89068ee31af43368771117e2244030805f1b42059c8bf88408ee31dc43b780d28ee301840318c2a8edf14e4451475f80ca018c458897d0ebe235c49790fb0eb11d7e4be873910ca0cb44b5807302960184032805f00c6183c39d932312320cc40468829063e361c6fb473b80ca017c0318d3b19c11ce6458893300c2017c6d04735841a3a52398c11300011cae0469331198d079e0f382808e2f4854144471580564efca2547138d2e454c3a482dd05de07f4508470fa8e201ca384cc8719121ad21afc35f2029007e17e801e8dff07849ae44c7898e292237ed01d0e5515562aa831c8deb088405e93c28db30aa496f82808d9f02bc90b46c7840231da360c20103fa28e2339c051285d07ae11181eb1576226a30bc33f037117966a081cc89af183c2f2408f86aa023c55b435584021b020f4c289007e452a0becc7d1729007e35e911309ae17a400f817d204e07a41aa8ab689af007c0be86bd22261a34329902703d2135c53483250c2e0cc498b831d20a2088c8c680d319aa3c0a30bc6130b8e1ae441a87b917c2173226bc1e9045a007c0be9315106e1b7444f8a9704322a9426b86f483d3007c29c81e901a50d566e1813f06aa27f22d2d0bd219e169480245c38b8627ea1b2c8210e160d9226bc1d50a5e135a0bec17d003f007c98844d38582251a0bed02715721bb435e902703aa05f20f4c1d50d7a1a343279027222623fc2ad85590d66105426984e90ce505f629e855b0a522b0a00fc0fd0d8e05f435e80fd204e007c55686d92226267430b8a8f03d213c426a80d3272a075419e8ca9082246346ff41e98d7a1a340be9027003e444c30b8a8f0bd22b4455686d9097e171c2e6947702d6454429c8a9f03d2281230bc17d01fa409c00f8aad0db213cc1f0899d0dda075419e918d0d9d038e29c80a0803f007c36c817d01fa409c36385390749007e07e81d5067a135c3598cb12472038c96881ab0c2e0d1c00f801900b612bc2af43a5874a279a36cc17d204e2fb407e902702fa2ae408186c713ad134e64b94ad06f10d56195837082fb134c1aa86bd0d1a194c889902702ba05f409f46178d7a44fc09b417d9bf6088c55d92d9043e4b7c1b893170036084c195817d0db2185c8358b9d067e282a36cc5cd160a264419f91e289a70d5435e90272226134c09f8dfb04462aec10f92df06e2006c109832b02fa26144e686172035134e35e9027065a0f4609f837195764b7c1b8435586aa409c0ea84d707a232c21aac6bd0db2134c10c91130b8e184c37a85e9156e15947d8800106aa37ec26a8f2e8deb1af430980d30cd2444c2e3868d0c9e194c32890270cda2a7466a910f28421bd491f89fc8deb520c25881c7043e4012269c1030db203f4269822d0dea13f436389d28deb1af48898219000237ec67344d382061b6407e86bd2226171c37a8a4909a64fc237ac6bd222617a436389d48db31b64376c53901a51b6607e86bd2226409c08186c70b8e1af429c82190bba4aec000898b06624b7c9f541e983d2034a367c97906cd1b1e19686bd0d1a)))) (q (q (ReplayFast.packedGroup 6 0x40e4129835705160b3a03fc37d09aa0f94083891d1e0a04747c1402d80b600f4016801910fa25e40ab807f20ea3ad484584d51c8605a408e8f0527821c0c92f86fb243e3d3c0d081550d921454841844306fe11ec2124169a0ea3ad484584d51c863e0c75f81930a8e277c64d843d27ca3bbc129848727964df20abc05b007a3ad443e9075003a006c4bc8e4302623afc1eb86c921fa05a4841908702ae3d3a03fc05b003a0f5c02d803d1d6a21f483a897902ba01fc7a7817f01ce04c408e908b1e0a202437c8701062901fe0ae80bd00b600f475a887d20ea34a47e2802d003625e4721816920fa079484384852106110c0bd86e7199601fc8d58f8304a640e40e582ce82f7349c8cf91af2116048c0bd8f0483cb000c43e907506fa014c02d803d1d6a34a47e2802d12f2390c22281e507c61b9c25b877321160e840918efd03ee03943654169800611bc05e90751c86122c24784872106421c9f2837f018e0794371876d084e4064128831720d2067c339816883931c5c9d341698552000208ac32b0d7a0c1c3278169022a0de41668b831a5251242f081bf8bb2114a0b4c01f02462e0c00f825306ae3c1408a8f83031e059e4bc812b1c86479c4e28eb4822b04c400f410b8c82034a04fc32d01720d240a181cd030606148a4921112e1022639793ff19921fe4040c22b0c65019635f893f0ced018e04692fa80c30b6423c405f81fa03b202ec6690d2d012e5f087e30f1e1fac41b930a801f4b9c8748d5b0dba132a006caa3133e01d450340039dde003414c8897000621bc02f924a801b000c0078869001a000c007804b10fe337c38e87692809012e04486bb0a1e0b1c0078003011213141368201125a065c441400f8112003c0fa81fd03fe019439b88ab281e24b482e85cc801f0afc02f806304ba06043b38c54801b000c02582991076210c3bb884a8007003c001805d001a02844a4806100ca017c66b87c50e3e34240694003801a018403280630102000c49c800d00ca018c97f894c8007003402e80890d76027c3f880810f2e1fcc3ae871f0f22012c39c829900c2018c08588e11aea000c462890b064e439a085c09f0fe21e8c3be806100ca146c31c8810813f003403280631a8e02064aa853d12810176006804b10a614f4427400f801a012c007853710a5003e006800f0a6e2294491810326ad003e00682990a6e2382006c00f00ba01940318d470fe61d7400682990e31017614c800f0096018402f806310c223444748d750eb61c743ca85cc801f02240258739064e0174040809f001a2594294816726e5003603280630f15000e007800d00060184032805f00c6112c8748449077e4bfc0b4849907460454085409f837e1cec04f8846837f21844898cdf199e33aa04fc06500c6337c38d871f0f22027a040c05d064e0a6447488db0532012c044873900ca017c0318d470e761fc447187970d7614a4224844b21f2124c24c88f30aad017614c806500c601744748d470f220efc44b405d811214ac0258739064e181c9b9805d0cb61334040806500c6351c3be848125fe2044198866919e64c74495405d8a5614840a7851f0112012c39c83270c0e4dcc02e808192ca14e44a0405d885e14ac193860700ba01940318d472646183c3f5877d06621fe4679808b037e0ebc040846d1036124c121939f0c6506fe044804b0e720c9c303937301160a6402f81bf08da0ecc6a68810837f124c06f90110c660d64704408992fa019403192e90cd622c2025c0890302012c87489328113012c044888d0532359447640898096018402f8063037e02240a5897d039237944648d870c1e37da0e4c1bf0112021c43a40898096256c044875f0f8106fe02588d700961dbc3b8408980960184032854080970a64885804b00e6012c044887f0a7221e2044c089016614e4460408981120184031830b0eb21e440c0875d037e017c0318d0d11d106fe0328063013f180431b86968113012c3c4853900c2017c03188e3074e21fc1508d748097027c13080891192017c03280631c4a012c0df8e4911ce2b4a0dfc0650112017c130827104c2017c03280890096232492a8e49013e07248ba8ddd0f1213b42728e571cbe330c7278249037e47a430292908493017c03280631a6238920dfc05f00ca018c71285b90b5e3854730857d1c1a09241148e30813f0724025826101122324032805f00c6389405e80bb1311022602581c9011202f405d848d06a2027c0df4089809607241308089037e464c134805f00c6495470f8439111647e4219443980c6017c8c991751bb2441471184ed0f1110ce1a7802701d647dc7eb843284d302e48c141bf80960d3402f826100c638a435b8e1e8113012c0e492f1011234bc04fc77b04c2018402f87788113012c0e49364809709a40258143037e43ba025c26104d2027c030805f00c6012c6f282431b0e37dc1a986b71bd1012e134804b062e145c445404ba8e2051c13081c904d2027c05b8533175e012c05793d720ae4f8410888eb0e55012e0a3826104d20cbc3368aa1175e10e4663934f0112012c2df4439813e2ebc227915d0d89027e5d7806500be018c4358e2511920914121809f23963924138c6b71cc509a6138806500be09840318e25048a232404f8e49039209a419b88e284e30724130800d00c2017c882883d22b6) (ReplayFast.packedGroup 6 0x17742308bb282d73b9408ac5cd012b183c02282fd012a1ac435786a30d36011408a845321f226f430c8d7102d6185c04a4115812a0c04022801f0302181c08a85c70cfe47b41d088a7051a08120c0c0950cce15ec0c0861902d617242f6908e8303011425985c7041e47b44fc416b85c608ec5174095812a05ac2e88af90492060430281be8493180c0df4181945e2a3c5d187450302011400f8b8103ca2704287807282d7025402285c7113902560b584530c061ac4351869b0d5e43e43078045049227e45338a83058227ec3fd87f70f7243847d586b9151e0cc42f18333132e48fc03a8d55012a31ca199c6030d621a8c34d86af21f24ddc039855d19060dd2124d3ff0d621a8c02282fd258905ae0b5860f0c0e4d4473a87d70ff227ec25589f882d7011400f84ef049218fc16d8a8302d62a12124c6af09560ccc307824911590cce541841b083e2a2428f84bd0492166a146c83f008909969298fc6840b50cc06940459dde0112087c60f096d011654980450c49018633585da808b11e44e18045166a01841978605021e2bec19985f4821f0a3423c89c300c219ac38687ad040a14b40a5810f175a43542da931113e61532087c479138601840a58875021e0cea030c045092e28cc0fe84791386011459a866b0d2e1cbc8ea90ed0e922bec198823500c20ba2102c4791386011459a866b12060d6c57d86970ed61cf410280b71466125c8ea91fd066206bc13280fd08c9099619485330312060c7e9806f028e3434132823503ea510c5964205808a19ac59a847913861a5c39e876b06b62bec1948453098a28cc24b820523fa4a1c13281af01fa01bc95b44c58cd611e44e18045176a2cd21adc4791386011459a833506b6435c51944b78fda20d49db8d5888f350a45c94045952619ac34b8749152601144e19427172501160228a2917590116549847915f61afc4818bb704be28cc25b916107662e14032804506621202022c3b30d7e45842e98ab3008a004a25bc2dd08a63a9460a448b867e1d54863447988f20cc434a86bf1526122c51985d308a63a941008fdd176d122e1618a9288f3328c0e986bf0a62156c099828c87f7034c1fd89e488e327dca028980874714041d14255826a001a0b7c1d50ab90156422805504aa38aa021c20d02dd0046008804288df0ad433a85cb03f213fa085ca590215113e2718f2487cf162413083e71ff1112e4e88f16802300442d0859f1ff90b7e0ce82de8893186c9c6442b864e38f495c8ef7126109861308b57157210ac02e8bec88570cdc6df86df085510ce2f493de84c31094213815504c1109e55c8c270866109c22484ab1841109e2138ab90cd644d4526444997da109460d842715721af4195844921f221344eb852d0a6e304a224c6931a7d10ce3ba8424884f0b6c55c44259dde17c21f3cff321350b8619493728147109c595842516960f9c5a7866d01462d242b284330d76112430982e1166e14bc8978dc3142d028e2128b4b0432028c59b84251696109c595889f0ff61ee430985cf19562d0a051c4251696028c50b85dd14e5028e30183e7169e10945a584271656002c224832701462d340d080a0889310945a5861715c10f9e33a83e6884b10941f34443840a1602212c4430849111632f8976888710cc21cc5e30ce2054a213ceef169e2d0c21386bb01c5109e7778b4f1686109c21992b30a162d2c2e8853d168a14a42ab8493068110ce0718b42884f183c5a6442596923b9453943e79dde2d3a184c33106110f2e8a9863f1a650afe0c88291031a1c9c15f43b38a5e002c0ad43af8a7a4ee21d3c66f21710e8e28180a087430cfc5334003800620921ccc00307cd0d4600191628693000c574431580062f0a185c0030da10c1e00192ac85bf000c8ce42cf80061b0a15fc00318c90af600187868543000c8c0429b80061b4a14cc0030d9500b60168d6c851741c42c78fc084e32bc405940898cd6126c0444269a5b21b62130c5e10459097615782a3042509662f581550bd9095e307882080271814005801284a32f642e642499ba60e6454a41ff8bd20eb46c9864f0d1d07de33585e1093e06d20f2c1fd09a506d61608d9c83430b7c5ed417b937a1a8ca074169a84e040c9ac416783ea4a6a0abcc370bb212ac61e41558a22007a083c32916c501fe0d98a5480ab21146f382591f6500b600a8c86800f25e4721802d015a02c406080db01b2035c843903900fe01540aa812b0232041c0018f831e0a063c027908b0a96390c0ab815d04ae37243648515210611c422080070e46482c15e9280800f497c3728425000e3e7a0abc18f193600cc8f8907482ab00b402a80d71f06036481c80db12f2390c75a81551d7e32d43748727031a41a40ab8f05026e063c0b383570fb9055e7218eb5196a1ba439390870246422c0c9882680ff41f401680db210e11cc06b8f8301b240e4060897900aa01fc845854b07d2055c08c8f0509ce17e40c783cb0d3d055e7c1854b2072390c75a81551d7e32d43748727058e027203fc02d01b6421c06b8f83018225e4721812302563c1403f8eb482ab40e4721810784a6096c42d920d1f8901fe0c78549053500b600189791c86016c694887d007a3f1483a8eb5005a41f423f817b0dce1c9403f908b024604c478292e11f063afc07284ed018648d465a81b5233a)) (q (ReplayFast.packedGroup 6 0x1e607682d300f204d4337866d02523244146890109f104160948c9080f308bc35586ad01fa06244bc80ed026a0f8411786ab0d5a03f40c1815d05a6182c002866f00f208ec1708d5119fa369c066819308ea4a7405081b70e421ca43a884a1073a257c1a8810480f30f8407e866f0806102c228918d21be32ec4658cfd1b1a13b499f847f00f108be169822f05be104c07681290c16001433786ad0d4219b4228812121be498497b810485bf03b409a80ed045e0b4c305800504760b7c1708d5119fa369c0668475253a0284069810310ae0afc08242e189aa517405042df825219bc3368c9128ba0b84069423b85be5174050823b01a619bc33682e192020a3216fc0051aa2369c6c684110c5636b2117c2d301da1aac33780450746404409a8da705be4a746c680a101a60104a0383bb119e00a4648822f0206112a16fc3a30cde369c94e83f101420e6c1fd42d381da1aac35081350ab503b60028d4501da0b7c0168d6f0572104c16942b9805a35bc0028d451ada08b411487311a1500b62088d61082e35b42038d63082a35a40028d450d561ab435086a9005a33a471b854b014213543848119194e17e427382b916a50b7e07682df1ade404417094951ac50b866b4804505c20f8c6b042e18d5619bc3548041076a0eec1c2896885bf03b4336804505c2358c1f682de85c74cfc65c8cca85c303b4336804505ba35841f982df8a2635b216ec66f0fc903b633780ed1ad20b7402282df07e20fac6b087e51ac50b7e16e866f0cda4d8216ec0ed0d561a8416e8d6f082e00b42b042dd800a351407682d38c5635a2076c66f0c8e190c3368237082a100c6b780ed046e10546b780051a8a044c1158d0a846f19bc3368236854f19b43378ef085470fbc022425981ca0b7a124c6ab0d42316211dc4f5002908562e485d483f31724146417385520a0206ec66f0c8e190c33685bb287501ae3078c0c802f168c2f8400580d6001469c80050c8e190c00b80dd18120074886401782e60014337866d241217bc6cc89790c8a329400b4173800a0114337866d02e617bc23380d91102016c6c7801d07b636641f28dad026a35ba0b9c0dd000a191c32185bd27b6036402d801d1c010376002882280d70014337866d1d49005e02286ab0cde1aa46d483e31b1e0ed4a038dd50082246a002c005002e01ac01080671e82490a002c00502e608542e382b501ba1bf411840dd9dde037435586a103f219bc3368ff4830314e4620417382e608ec002866f04b105ce11d80dd000a1aac32386430302101c20a85c52742191c321864b0c9205cc37b91d70491060606e86ab0d4206040fcc50d0ab50606002840704760d8c00285c70c96048420b8129054608b40fc88ef03024c5a151ccbb1a5a0bcc6be41f9856a19b411685cb08de07e4a1f428da1be4db211dc23b054619b433786ad0d5201f417881a284774b2c15386430c8e0014337866d0bd6101c2e240dd847647dc152864b0d5a19b417f8d5d01ba0c6c131ceef19ed08ee1b58005005b04742038417024a329c6b18d6d09ce00b2116c66f0cda172c45b820121be3092002c0d9000903b62e0943a800b098c77780ed000a08ec165822d05a6187c9ed422d9dde08ec16580ed0d5619b4324822d04420a349ed422d9dde03b432386430b8208b2002c2631dde03b4355866f0cda1924a1d93db000a0a36244848d2742147c879400581da19b4337943b27b6098c77780050596187a131ceef05c105ce35586ad0d42192419d837281db3bbc17586ab02e603b420193a082e719bc33683d5051903b617580d9000a0b2c076833280f719bc336807a81db19bc33682d722aa0b4c00282cb017e191c321864b0d5a187c2de916505524e2c89082dd0e5e499c42680fd119a01ec331866d0cde455434b875d05ae1ab40768cdb05c605cc13193e8866702fc35586490c3e36cc199833b8352148412443338d6e360a169c66f0cda0a32002c66f0c8e190c3368d41249a0b4c11d800528750bae06c82e085c719bc33686d685c349148fc866f0c8e190c33680bf000a0a36a1d822c849319bc336949e847719bc3368b9a845b19b430c90eb1b6506063379496812b183c6244045808a08ec3ba8249030202549d8914708ee092204ac095008a07d4100940f08a505ae298816a830306045988b8f04920b844e08103051a08b2170c23b22160112146c33705b612fc175873f0e8e0bdc3cc84d8849308b4542823b049214a41464249849229bc9a08669008a08ec35d850f222109260c08a8f008a19c493b823b808a08ec12482fd2666114c77286ed04590a3629e8a88849309245148b2e849308ec19b8045012a0b1c8ef8bf30ec61d0480e8453281e07d472e423b830228a45d44181a8fa060438587e31f5506060c0823b0656011435e859d0b9a19ac96685d105fa0d9211dc59d21ee0b6c9ff874d0fc6296c7d58b32837f16741e841078d2a041c0394181907251f40c0947f13f106060c0859d0ba206fc33592cd247d06fe022801f0a1e08b429c8a2c830329bc2ee8a1282d71a54170409582d617340b5809514de1ac435786a30d36060422990f9165227e20c0c16b012a4d043078667104105ae04a80611dca114c35886a30d361abc87c82c3142504562b3843a812b0254302816b08a5025604a86a3008a04540b584531462) (q (ReplayFast.packedGroup 6 0x5cc0308013020a2b0433885e302a612420b9c06110722b0a0b4c5d9007a0b1c46941618b9e01120abc2db066e1b6a009ceef158e055c0028169005a004c302869502c2450460b416196ca30f430782c717dd004e0028b17187a2b1c33281690c0a00b4197816117a62044382872f236e451c0fa838116ca183c0448c330a6224540e98309002505a652b82c3158d05860b08c3702e60eb402285e1000a00b40b08c37016e180c0b4869500e645045b28bf90cd230f4307892514ad05a652b8c3d02d22c5a0b9cc3d0c1e00b40b08c37271e02dc52b81730ac619742b8857309462fe458b8669047249c20b9c00502c230dc30185930b8e30f4307802d016e295c0b9869500e645045b28d030fee43845134173962e00b40b08c37016e295c61e816984be2b1a0b0c5d9005a058452b8443158d05860b08c3c81331264022402d805a01840168eef01322b1c35d850f058e05a4560819704da2b0a0b4c02d020b0b1c333940081db160c022402d805a29dc16d89b1109a028a04dc39b0089026604d80ed01a600b45ae8099185a505c4334099805a2d74069810527622e8c0fa8a530a9e30c404c8c2e820b00b45ae87410ec6505c8ef40ed8922018401692f481bb199c919409b805a199404d8eef16ca30cc0d993a2813700b44d882c717e6278203dc00506f500f6100902c805b00b401e8ac713c601ec016803d26222b1a03dc10317f100f62ef802d0cca47aa016c01f0a1e00b401e8c1102aa011401682fd266614e413081a124c900f6016803d00f314e45f3403d82aa011400f84ef0afd00b60aa804501a627740508169181d005e31e941e802b05840e74005805a00f400b84ef002a1aac33786470c861a843368005025e04a403c856100f6101c2f585c5045a044c477407b800a04bc355801709de1a8409480790ac219bc336807b0bb20a3203cc02d007a005c00a86ab0cde1ab4350866d0d52105420193db2876366465f88e50ca9001601e80150cde19b4002841508064f6c03c4005802a00146b98d450c5235a2016c03d002e13bc35586a101361054090811d0ac200b204dc015007a005c277866f0c8e190c3368121023a35bc15c943b231e092201ec03d18a619bc33688231d4a08dc0948045002e1aac33786ad0d4219b43548d8f0caa0f940c98d9917be25e4235403d808a005c337866d007a0b744118ea51b1e0fbc6d4403d802a011400b866f0cda208c9ed84671b320fa46d440178cde19b401e85f3007a005c20b81211ad900f600a800501da00f404d8dae807b104c00a803d002a101406e40ed802e048c337866d1d4a36b204dcd510c4e36b203dc015007b001401e4079a87635ba01ecdb31aae18a46d44017807a005400286a1002e1aac09a812f025204146d78d51197633f42ad80e50526120c366830709da232a01ec015007a005c337866d00f2104c20180ed1b5901e6153803d802e036c20a84e9000a1aac33786ad0d5225e402d8289007a01ec09a812f020a3454638807919f901ee35480050d5a0a24355866f0d4235b4685870918d204c467480798312108a00bc66f0cda01ec00b807901360054337866d080a3664076d3db287501ee00a83c100f64f6c0768daf197636b4276859f04c103b603d809b081e04d400a80051ae6329c6b48d6f1ac23514149819d019a0e6204dc6ab0d4219b428981310ab901ee337866d002e01e620b85f2802f00540028daf1aa218a46d3401581da06dc09081350252005420a84070822232c00b81051976369c04d8d8c802f03b409a8129024206dc00a84071196105409786a10d56156c03c866d28ba138c60f4015802a03b435486ad025204d409086ab0d4219546d688c7197d005607680150cde06dc321812f026a1a84355855b022601e4323866d0b8e01ec20185c1002e07e42f8407b8b8e03b400a866f041a04a4002812f022606dc03c86470c8619b4a1d82d722aa17042478401030605cc7eb807b020632041148c8483070014354866f002a0834356803f19661c5c35584631952005401f80ed1966078c354812f0d5a19bc10681290d56060c0028717019e4b6c939864b0c92147c91380bf05661b820b9c0150226190c32393970b8100560768135045e06dc03c866f0cda05cc11d8015080e100468b8d8f09aa34045584015845e08ec00a80fd01da1aac350812f024223bc2ad88b6847705cc11781b701da36b420a84070822369c6cb8d8d024232ec04dc0e5013505ce03c80050cde1ab433686a90b8e08ec1698d15002e05cc5cc42d3847608bc0db807901da0b7c2058121002a03f447782d31b12139c65642df845e08ec2e380fd036e03b420c86ab0d425144116812111dd08ee11781b700f2100c200823b05be00141698d070c56344a16fc0051a9218ac6c542d38cde19b426a857d180d08ee002823b1aa108be076822f020908ee3158da6802f34b46d686470c8619b46cb85c1002d041609a8104845f06dc076822f082a04bc0948249045a31fa117c0ed000a1aac35686a10d5204a463f8c85045619520dbc0050d5a1aa45f493d512f203b40948135036e011403c86ab0d5a19b40c4822f04760b4c66e8c5f1a2a05949a2801485a701e4337866d173108ee0028c7f190a096c053422f808a19b45228993192213cc52841b7825e03b203cc0ed025e01e20c9c4fb0029) (ReplayFast.packedGroup 6 0x45543038855083644949288b011d7509b618183270c0a0e84107826d0a7a004a136c05f04da0d841f78bf286070c0c349835b21c6083c294815b08c10c0e1ab90e308460e14009835b21d21c343c887a3060511861c083608607017ca3b8a43028e0c0c8784423a8ee083c211801308b714f41d0442387660d841e990e30e161fe4410833506b6427c1e785c707de18ba107c0d30a720e82007c42300be0d6c87183570582083c007812d070a180c876923f290207d42e392630849115669a91892201114e081839888a3175c022444f889e114c2288f1888a7167c791444f889e3c6427290c4874b0e940694451a95613942d090c288973edc7de8e911dc23d6c23f80e509da0c1a221cf7d0d0e3e5a20cc41910e201121a8c2e728d107a665481e8806b04b476c80352299017e02f85cd00c20d420dbceef036d0196777806480d73bbc035412d9dde04b2021ceef00850036777800c88773bbc38942ad9dde0ab2219ceef1325062e777818a884f3bbc5cc42b79dde0ada211ceef19f510767778848882f3bbca1c44139dde50fa207ceef21a9102e77790ea88033bbc4a743fb9dde50f21f8ceef19fd0fbe77786f087d73bbca0843d39dde22ca1e8ceef12690eee7778bf087473bbc58743a19dde2af21cdceef15dd0e667778bc0872f3bbc51d43859dde2a8a1bdceef17910dae777891686cb3bbc4e343639dde27aa1b0ceef15010d6e7778a6c86af3bbc55843519dde2dda19dceef14890cce7778a5c862b3bbc51243099dde223a17aceef14210bc67778b0685d73bbc46a42e19dde26e216fceef13550b767778a5085af3bbc50342d39dde267a044ceef13b501be77789ce80bf3bbc02f82d3011200b499c405f8b9a3bbc16b8eef00be0b4c4bf806f01124f3c53282dd191a082443a42dd8a5a052c19584db0a42133438a40899dde1734a3d931080df0b4c2e693111dde02dca3d405f9dde017c2e6947b24ce2c9a02fceef181a19a4593806f05a617343828811228e46dc02f406f9dde0b4c0168c470a5a30343348b2717ca126c0e585cd0e0a451c16e806f117a16441c9812d013a3bbc30285cd10ee43ac04442dd85a60cac9bd818885af3b9409641cf9dde073c4f4812c85a7173477782c314c50afe777860f14c50ae69138b9e83bb180c1d581dc84f328fc00940958c26025213ac0c9057d07264bc86450391093e3a589d482c70b041638a20828f183c20f90e50c7617ea024c32900922012046c143028e0234197860711161c5c0b1422da4e602d20dec51f002506de100899e82bb1784022409d872e0112032cb0724ce2ac2018c50b003d00b625d81b700ca00b401880779dde093a018c065036e00b41da86bf0976074c2a18253065a05741ab8ea50be63e4c04e87230dca25e497d8e55018601dc01885051f9501960db86bf1a0a14c430280b722c208b44bc8064836f143422d41818bbe176409640359dde04b41008034826713cc022412d984a43340c082b916e21afc09689ef0d2607540998a5f054e06dc2869186836f301c127829f15a904ce93f82d70e0904b609682b916e104b61698ff50a62074c35f82dd036e027c626860f025a2b5416d833105ea440441b86dd04ea06f422d8133219909d635f8975056a0d8c13a8b9f0c5e089c7e3412d8d7e074c2988ab3194609e4096855a85bb2c84626832d03a62b54298848a85af451c5d18ad485a72b541618a5e85730cdc8ef8c4d0ec2438488042a78c0e14bc0d04297a0de14647a54083858e020a149c66b0f790a3616094908107020c8ef425f8d5e517a040ca7501023b945aa408196b229d4335825f1672028c1468b530936017487492510e921b74307808127610a3613d825f1672028c53a866b16b2237487487910dba0a4c21c826084bf29d412f828d135d097e3018b5904f602dc0838a1904be2b8a149c70b1066183ca1692211126174453f86b9052e10746e0849d033e0c52146d4290145017e37991db03ea017a13dceef16b50016002914483cf00140f3426d800a46ea124c0051bf908ee0028ec2847300148a04237800a2a82117c005225d08b6002892083f3001422a41f7800a21420f7c00522b107b60028afc838f00141b041b7800a34620d0c0051229067600281ec830700140f74105800a09ea052c0050d6901e6002866080c714ac009402d800a14c40e986bf0656181c03d806310a2023487791bb268e44241089380802701e40828013005a02948858b5c814b01e408292f480f3060c0528079014105ce2769078814b0674052817300261af4016832d008a0bf40df89bd0bc2109a052c0a502e601141cb843d00260ed417e81a0833b02940b9804500261af4016832d11421eac0e582fd0dba0de415a819c8343060c052843d02e60114258849920e106760528173032718d40224183802612ec01640a5802600b425d8183014a004c01681730d7a0cb40e582fd07a616b49c48c7902ea43ba052c173008a2f2c009801f09de2ee454c857f179a22a425885e103ee28d430281c7014a087c5e7813f04321a1c8034183800a00b400986bd15422cec5e54173802605540828b51030604140098173005a10cc3269029143604141618a7682e7004c0c9850b003e041453b92b316c219ec0b94193802605540828b51030714e45ae4173820a004c0aa8b5e820b))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc92b81470386017c17f89771f66197417382e5097a0adc43990e90b2e080c81887910dba171c9f98424839f0ca4062803100e6051c35786a303a6073ca228dcd1b2a51aa0e7c0c500e6003404f814b08ca116a036c2c3070900c6036803100be1a540628073047219a440890e1144e14f413d41c7881652020d3c1a7036d070e05681c30286230a0d3c1a7028e031430441a78d2a08e40d34185a50e135425d41478d4603140e740e1a2be077204fc0c5013e0c5403082d6813f03140db86bf0652073c04f88030a6242aa04fc05f018a0c240db85310d7e027c24980e106620d1c257815d114d038624980c5036e1afc0e7839700be1a5411c81d306520dd415a80e111860afc09c814b0c661fe43ab87eb028d00c6018806d829606140368166830b031419481850cb6197432781c6830b059c2378013036e07ec23780c50652197c23c91310f96502c21a824714c2450c0e8812d030a0f342cc41fb8d2a08e4194846f017607362228012836f031403941a780fa031613680c5012d06867d3848a818b06840d3805f016e0ca4307826d0c0a031420f866b0e0a1c3440891470f461df42fd90f10c7618f411a90e505d204e40fa831f240213820d3c1a1005a0faa0d0c46f02960ca40b38279002601b432d838d0c0a1c54a0e84db0b3106060b3841b0bfd04ee13582b50c1e04ec31787f927fe09b20b3c14b08de123209dc5c724c60602078c61313e1031e233846b0341031629e837a808704b40218425001a1b1c1364043801a50ec2f58043025217aca1d84270e69003e00782d680ef04cc8294075818e031475440318a7a0eea006c00d0a1a0164254803100ea438c03b86bf03aa01bc1e8855f0ab6129c23581a702760bc204bcee5025901d6006803100ee128403b800d006201d417884a900de0d5c87184cb1dca04ec096846b02b501d6254800d006201dc037835721c61afc0ea87b70732073415a82db012e3b94382812d228e01d430282e902ce109204bc357067612f45d18377128d01de254800d006201dc219809705a62e8c8a380f0812f003404b80770cd2040c0db41a7817e0c9435f8347034d06de01883d3064a14340ea86bf093e157c2ad85e5066212bc0d3c53b03f5025e00680970062040c1ad8669067e127a04bc4a9001a00c403b843305a6526c16f4077801a00c4136832b001a00c435f810303aa01dc15a83750662025c09684b700be17647ee407780ee03c6334870480ef040c03b40978952003401884cb02b613342354077a28e003401884a9276207d40db812d0c0a4a6c21280758ba21cb410c8230801b132c3ba807700ea0034153845304d900363ba800d095210cc160815d21c61c140fe872d046500363ba8357001a0e8425f8075070a13bc91d852f0726026c096860328e6496a03ac077001a13bc25487750132025c219807501e20d5c1d0809d06bd03c603a924a812f1dd4871826d065602640ae81d50d7e1c2c3828d9d0e9a451c15a837506620b6ca0f93b080ef003427784a90eea01bc04484bf00ee025c1b240778eea12a4169815d09960a9c078807683170b3c37140f18eea0c94a4c818a812f027491d400d89521dd4006806f012e14bc1b2809d013211ac0ae805f088e20042c3409783aa0c0a03bc2df293610ca006c1d501fa003419e897912c603c40d39441060500363ba815d21c6003403b826d02060e6404c925100bd01de254877502ba438c21982c1055a492c255400d801a1dd403b81d50d7e14bca11925a801b102403b858f0b1a00342979472801b07d42548775099e1344081826d098a0e140068097013a39446418e2c89a3438c6bd8356899f438c25482c109a210ca204c77521c6102426784d19af609b2267c409099e12a43ba815d03aa10cc8af84d1055a025c5068e552496399c26a835689a31afc543440989521dd403b815d21c6132c35f81f5081210cc16081fd095614bca28925a895713146ce440980be0a9c0ad826d289211ac081856f073250ac21240778eea04b42558775025a17cc0ae84cb099e0834153826d00ee1022267c15d03aa3d8c0b289791c21132e26584a91e76119c32680fd24ee075462d84cd8a7a0222265c4a90d7e25e49c38ca8898b02641c244a981fa12a497d850d12f112f61ab81fd067512a697d8803005a12f425490f4897b25e497d44bb8cce196225bc12d09570804136842689471f7485984b889430d5c161833a801f51dc007449f90224384a3b86b887ef09b491582d687c30f84250404587ee01121fcc3f900890f161e28044878f0f1c02243c3878601121cac39500890f8e1f1804487d30fa402243f587ea01121f6c3ed0089127624f804487cb0f9402243f387e601121e4c3c90089126627b8044892f13f402244918a2a134221bc515086d0d3e28a834e82b314540ac40138a42004a246c5230025122e29280128907149c009442d885a004a0a2c1450025053e0a7801288ff147400944318862004a217c42f002505460a880128297052c0094479899a004a23bc4cf002511be296801288d714a400944678d26004a046c0690119118619285548383030c3e1409f8382027a211c41520210d461948350855b094c1564003809e000a1f7c32712610c0e35f855a84db51dc136812d00be49fc181838522aa0452181d47704da04b402f927f0e0e) (ReplayFast.packedGroup 6 0x3c33885e3137a3d0c9fe40c78442087c05c8b22818b3c1c272908c8167413c27283bc813f14e413040898372098203fc4e704c101f6007801f069a02041308db7279a01be06e8c1880d70b441d78fb880cb02045b384c716d1017e24c93b880bb003c00f82d1058e127452340498cd612740da4043801e007c9e68db715ba126483d4035840226d2018c499155d00b61e49078801f00b401a8031001d00e600681c6806300b401a82d705820d5c1d08049070a00e40188133032602746bb87f8807300b41ab8049070a00d41d084bf05ae0b04871803901a21c149f7804328fe07d41fd87a90ff2003421284dd03260e4c1014049805a0e841ab8039008600349ca8076808700b4107403584da00b6016806b00de00d40248064806b01bc016866b0d2e1d2401a80a1284e0d8a01ac05f0cd61a5c3a487070f221c2c41987f900720174192806f0086073c29c841d0776040c29b82ed03ea00d202ec2c300de19ac1998d7900b901be01c800d26210176016833b0866447c16e402d80d600e402e802d018a02cc29c83a280d74ffc419833f2202017a032d267018e019202ec03900de06dc018809f001a05740fe82ef0b861d2402e806a80df01bc01c800d00fa0b0c17a407da9360ccc29c82dc80df438c21d406d8cd212fc36a4047892e026c06a403980de00e403682e106c2100433486970e921194990831503a20e6a01cc06d01f201bc02380390cd20fda01cc66900be1a5c3ae807d0c1e19a434b874902060bbc38387910e3e477419a833905d6213414f80ff288e1f2431e80390bf60dfc9d5829b0e2248648d48e1d1a1101f602f82df06ca0cd49128149090204e4031841b0919011e02f860f03a2011c037866900da1c2c3fc80f90c5e057403e807f01120d9429c8c3f222e105a03fc06f0cd2074438587f900fa011c319862f02ba171c3b180f900fe0dac1bd853923be18c419c81b101ed01f60e8807c80ff074403691171bf207d4997820e80df03e402f806d014601bc1cc860f021e074419d896f025a438c492807f02ba445c05040f980be03e4051860f021e074419d82c500da01bc87184bd201d043e05183f1058e4f4207cc0f900be183c20640f981f201b41cd82e103a20c5402e873d03ca0d8207cc06d0cd21c148a3838105c24c841b040f78a7e0d243cd83e080db03dc02f809f00da03e402f809f0cd62ca402f860f06520204874853d10421e440a588fb030103e659480a281ef098c036866b1042183c02f40d588a2519a068c2d7201e0b4a063c4130795025e8e281e12749022e29e8260808703140fd403583a200d405680bb029e118432f804308d6004a021c1d1006a053c05680bb08c209b40a38096806b07440628327006a02bc05e82cb048605dc140836f04fe197c3578091003a10d40de4035806a0344063846b008606f40e8846b0d7e031420d808b04fe47240b7408b83a21a54235815b00be04b4006826d046a336498787ec808700d406881d10d2a11ac0ad8043064e0a9c06286510cb6022c92080f9272e5134898408b83a200d406880c7011611ac35f80d5238212240b740d581161a54235815b00861afc15380f7017e075c235848d0aba0c5c06a40f78cb6194423580c50162123418b827f0122006c10d85c50b7a0f542f940c783a21a54235815b00861afc063933704d64c5c1b4855d0572129c24384850be639ac0de40d183a21a54235815b00860a9c32f86530cba034411d81bd24824e5c2e240d18cbe074423580c501ee022e35f81d51f7d00d634a832703a209b40878035011619740a3813b0ca6197c0ce80d102a21abc1408319090505460e8810f0ca6197401a808b028e1a5432f819d01a206f209dc12d00be1974329865f266e08ec06881bd0d5e04ec0a885c721920efa0a8c65d0ca616f42478884827704b402f84251f6a0efa068c12d00be106c92093970b8a102c42a4035806a0074087865f03a2031409d81dd01a202fc048843102a209fa068c1d100be197c0628327028e04b40d093a504fe03441ba80f781ee004a0d0c65f046a0c640d0413b864e1abc352806304be33bc048831301a23efa01ac01d03a2043c0a381dd025a017c32f80c5064e4cdc21881bd0d5e33bc11a860f0276085401a41dd821e197c0e88063011610bc0de408b80c608bc30382e70cbe0c9c9df816d01164cdc143842d02a30c6424541478cba051c0ee931d277d051e02f865d05ca0b9c9e4840f2892171c136866b24a102160318327051205b4042815108ee02fc216848a821f09b402f80c50c1e043c04b866b0c0a498c947929b0b8e051c66441fb86c614e40444147872612741b1829f0141043e02f80c5064e10942b481fb021e04b40a386050c1e0c9c2e3816125ba37e47d783b110e633bc0a88235063a4d7ca1641478c0a017c307866b0c5e0ad41408235028d043e2128569115e043a0fdc7f90fee1fac870845483a309b40fd832703a107ee03080a283a3031433488110efa1c2c419826d03a2040c8a981cf00bd074e0a5801283a3018417041cf8c7a0b6422a41c7893a034a0e1c02505ca44dc0f1938b2861069e85085a512b9051e21281c700bd01b61b090e307ed012616f810305e100c6018805f028e027c06290e3009204e40a5806d26961304250404980621abc0628049039e069c16880470652)) (q (ReplayFast.packedGroup 6 0x89c81a91ef00010036007802d0066179c37784050226003c01685e701aa4cd496d8671001a01a46b585c10cb607ba019c00d231a003c01692d90a2242140008f0109ca0864130400d801e00b44ec8033210e003496c800100be08a481a405f801e002c01689d90a2200cc00692d900021a3c329908705a2441c13391f921120c8490385a112ba4192006c00f005a00cc84389d91f8208ac113800d206900ce00780331f8200b42f489d90c32422402bc095006f0804a3b40338016003c01685e924e64b6c99a805700560784000805103c6405c0ed820d0e2a094c7a68411080e41c483c837d00be00cc14c8733047a4b0a019cf4d052a00cc01b8e3f1d6609cc08c8125206a3c047bf80c90281017e07480e71e020464759405780ae00b6016813f00be02a40a480d107ba41e40008051024604ac4bc813102723c047598e3f1dbe3dfc81a80e5005e063c147815502a20f0c1e2830682ab02a410b800082a30c2c1e38002829302a40008051005a017c4169335041a41c41eb825320f20df4091812b12f204c401f8f011d6638fc7bf821101ca00dc65a81db031502a601681e1043610a41588ce4805b00b409c9034805b003c0058149015205ec7e0822b044a0544843800102c616dc0164151801e02a40bd8fc1056a089400082232649052600780a902f609840b08d6700164c1404040a99f820524007800b00be143c091812b12f204c47808eb31efe03940c381511c6a023c05486c902e502a68388e3f210238ec05486c113fd054678f92b70082501c43686b123a221aa0a4cfc1027240d44bc827f0552051e11280008273002c02f8123259647bc152940c80bf003c00581390ce22dec34686a30d4e25e409d94a7001e002c09c8b7b0ce21a3435186a702763f0441f908505a2296402f903482770724106413982721fd4000814702763f020a3c13907ba04fe0588d28827704ec06c8225206904ee09c93e300b504e683c908507da0f94838887d0016421c8388c97206a188c2f690890516163c1128001044613ac3078678821f00a407b40ff80161f7402d40f7a77e091444d40e380160c9c9df939081bb002ca028080807300e402280e280630b1c0184045808a002c3338cf501450116007800b01460cdc0228aab087201260dc8aac808b00e402480f70016003c051853d08d60b6c19b86bb0a1e155c2ad8493035e18c41ae80dd0eca1d8410c874f0f0a0bdc6018d4f256613b402240f7801e10e400580a3058e42bc5f740498016081c0514031893a00c201cc00b01460184552401f8016028c1038aa48017003c17e800a801b4b7c000400b801e012401c8775001a002c00f84ef027e098429c93c701410126007800d003e04c409c4039801e00e400680f70eea012419586bd06e20004a09809f001e012419586bd037d03de007804906561dd40058103014214e4007800d0d7a06fc1304049801603dc081804881ef003c3ba8039001603dc2ee89870a72262a024c00f0eea02840aa815d0016012429c8a3c81ef003401c800b0586263a006c00f266600e407b80ff027614e4006800b0213042405040ff9dca002a07bc00f102e03dc08780ff028e12740a88148828f003c25993330072007c2778fc128da117a07fc00f2666002c100814701fe0546007800b003e13bc1e540ff81fe056c0504147801e002c10093330072003409d81470206038a0a3c00f0072002c1009333001a054409d40f7801e4ccc01c800b01ee08040a3800d0276055e071810302a314e44f24147801e03dc0a38149001e002c10093330d2a205c00f84ef0d7a0b6c8f085b31dae1d1c04e879909b212fc0ab8a5902a22f520abc00f00160804235835520b22f1a0a3c1470f9e1d048f0800a828f003c40b849d064a12cc2e3801f09de1af42a681af06f20ad4005866b1b3903de0058ee5001e03dc40b81472666002c17787470f32055c0adc53917d5055e007800b003e13bc35e911f0ea6137c04e82c3178e292c0a8c063045d03de00793330072002c00f84ef01ee1dd40508c1922e2279207bc14700164f4c00781470016007c27780f702931dd40504147801e12cc2e39333102e00e4005801f09de00340a380a1020627944e9809b0b0a40520a3c00f266600e400585391dca04ee127800a821f003c00f8131021d04e612e8220825b37d4740410f801e1dd400786bd26523adc8b4832b2512084a01cc1cb0071038629b846f03a501de0cc808a8073003c01c832d0d7a0de4322800f065a1af41bc80e1059a00e41b9801f025625e402d8077031246b418b817881c3003c3ba8073001e0cb435e8c788197080404a407792f2310a023c5690c1a141a005c00f02aa003c023810f00162a9404e8a96808f003c17e877501a6002ca1984b102ba359c00f84ef0e161e0c1fc403982aa003a005c00f02aa003c0058047019600e4301940f01c217f201ccd4d156e2aac501815d058201dc01c8d9c8197002c02380cb156e1bb407fc775001d032e065800e8017003c07f812d00160ecc82c80d30a6e018a096c00f008e043c55b40ff801e03fc0878aa481ff003c07f810f8eea1bb207fc66904c251fc4fe4047801e0554007877501a6011c29c8aa481f3052c9b440f796fa23d206ec2db066e055c113835c81ab003c338868b0d461bbc2b7929107fa17042bc934881a3) (q (ReplayFast.packedGroup 6 0x424a0d3c2a307d24242078d0a70bee03c2007c0af044202c431080ad03020c4c9e6821505e2125c0d38549001d04de00d810b01b6035c05880ad0052009409f83d7022e072c09b811104f20ce2085c0f7019e036406d86a30d4e073c0e88717001a07c41578d4d0d2e1d2424e810a83e3036c07b81d1001a036406780ad015e06042f6822103e21a749498319205d07c600d8021004a34940e786a30b3236ec0fa82050e5e09c207bc1f1016202bc0148121044e03dc19283d90c42088419d40f7864a07c400d82270052008407b93bf0242033c06d80d7016202bc1ec86210442106499693fb1baa180c15b86a70d660ccc5d0846908360f9c143815d06d90a1e16a8315102107c606d80d7016202b40578029004a07840ee81d302820f5c35186a70ca6106408b932d03e20a1c19c433b87ce08ec227828a867345ac0218312866b0d9c40583e91cf90cce3348038865b1acc0e18062865712b4115432583960084012801b0aea02c4057802907ae187c2dd431985ae125c10a4317816239da18ad0e10efa224c94681708627064c147858901110c2e10a809b04790c26051809b013a0682005c00b12b101ae005806a80cb002c0324035801600d2183c00b0945003e221800e8607002c8fa42ff8896003a0d3c00b034d0bf60058926845b002c11641638016058a17bc00b29250bd6005847085e3002c56e42ef801611220b5c16b001d041e083800e85db002c215417b82f6003a0ffc1ff001d0bae00593b885d3002c93a4197832e003a173c00b0cf10b86308800e85bf002c34442dd8016282206fc00b01bd054e0a9800e85b3130c00742d78772003a16ac00b07fd0b4e005851685a3153c00742cf80165292166c5fd001d06b600581ac8597002c92242c58016407a15fc00b23f10ae600583ee856f002c9ce42af96f6003a156cf99001d0a9e0059370853726f400742998016480a05ac00b01690a5600590b2851f002c4a8428b801636da143c00b272109ee0058ade84f3204c007426da052003a135c56b001d099e00589a084c7002c515425d9032003a123ca4f001d08f600589608477002c4ae42398016255a119c00b259508c6005927c845f002c883422ba82a003a011c00b0045089e00587dc842f2434007421580162e42109c00b12ed083e9aa800e840f4a440074203a6e6003a0fed1a3001d07ee885800e83f335fc00741e5a37e003a0f0c691001d0776377800e83b3002c44a41d78a22003a0eac50f001d074e889800e83a31a1400741cf8d76003a0e6c67d001d072e338800e8393002c4d941c780162da20dfc00b16dd06de00589b6836b002c5b940a38016028a0d9c00b167906c60058a70835f002c5a041a180162cfa0cec00b1369065600589828327002c1a6418b801607620c3c00b16cd0606005834a82ef002c53e4173801629ea0b8c00b16d505be0058b6c82bf178c007415b8bce003a0aac00b05a105462f4800e82971a1c00741498d16003a0a0c68f001d04fe346800e8273002c4fb41358016287a092c00b1441046e0058a1c81d3002c50a40e78016288a06ec683001d03560058b08810f002c16391a080a30cbc0fb8189014a021c8c2402d805a3b440288c971d52020474d869d01a9020600787e1015e010416a82210bc621b203ac7e1016247c2028c00f001a00b4768845f1d8a0f9476485b71d360204754828f12f2029c03a80510d020374097805b02423a2c05780b11cde063c0738389070e3b3449e80e9103e3b4a074cc8f199a11f43718caf2356094c0fc8e9281cf003c0168ed108be3b1402d80b107ca0f5c76440dd801e0204754802d1da2117c76283e51d9216dc74d803f01ab08947494081801e002c762802d1da2117c1f28ec91112007492283d6805b003406a8081005a3aa4005924523e102060068ec907da0202016c00d005a035676283f3010304d4767402d97a2189c76940178016005c0168539010100b619b802c8153002c19b8d9b14f900b600b802d015200340978f868153003c00690a10d0e14440ae90a2805b0034090801701aa02a4005802d069902a606a80a9002e00e429c80e70016266404080dd254a4a12073c00b03520d4c15785430fba05c428b84971332020494c81b308223dc47b482291f39035600b80e70a72002c2a187dd02e20d3418080c9133206cc79a8edb0a6e0352073c0a9002e14dc005834d065211bc84e81cc81ab065456d80e9243503260058080815304a4006402d8a6e052a00bc0d3001e02a433881530b8e143c35d8197256600b401c8669002e4f9c3ed4017801619a453d901d013636743a69127002e3caa054c00b007200b433480a90e8629f2054c1b9005b003c005805f0072143c35d8337015200b4338819702a629ec2e3809b071500b6007800b015200e42878a7d010204cc01640a9801e002c28786bb0c224ebc4098039132a19a404080a9019240142728ee88193002c53e81eb28fe27da054c00d023e046c063918d1ed23a6c0af8f3e80bf002c19b8942806f002c19b80a2805b00b41e490bc806711ac2ab402d801648241ee90cf21663a8a006c00f001600b401985e7001a3f0401b805f211100de0068fc1006e003c01680330bd2179c0548095211102a6007800b005a00cc2f3800d1f82017e8839035044a50240004033a10e002c0068fc10456) (ReplayFast.packedGroup 6 0x314c818407589ce0a2a027c00f000601d404984e304c2013c058800d2626328418640b18192151406985d10c260a4a027c00f0126138c058400f800640cc007800d009e01d60ad81dc809f4c4c650907f082a189c83e400fa066000c315862920fa41fc0ad86188007024c00184b1001a0fd41f48007009e52b403a800f2066152c04c82c70365013e0498003096200341fa800707d20a8c8369031292a18a4027400392f2024c00180d7018a030206bc6c928dd03164bc83e907ca0fb400690752062036c27484e309720bac242825f193d03060499033030202c616380c88007024c629887d001a02c406b83e923e2003c2a58181000620b4069919b1f7902ae27182ea8127024c0e581dd027e1a8c35280ab0182071479c800c8183024c0ee815b039604fc056c2cb01b219144bc82ce815702ac06c82308157024c0ee85b10002072c09f86a70d46056c1579037027608947e140a782a20252049c0930c3208cc1528f368127024c30c80ab044640dc0b1811304fe4e9401d80a703a502ae81b8001252608a401f908b014f20c43ff40938c32339a00fc01f17d5020629e846b00bb073c2ad4053839e2a1a027d08d054641da021d07f0d6e418a020d06b018a0a2a016c193044e0a5447e83690572518c176402183a60b5c145823b042a13c4846907b0b3e422a008c1930675000e020897910fa220400882af0b1e171c0589103000602bc10e8029001a000401680210756092c02a8099146e0174074402d8b1621f4058910312f2035c056850924260cbc193804306720a3ca098119231a39e2008c00303a60504351864f01fe165410581d30d4e1a8c14281410c9e165432982af0162440c00180af043a188c05592c1053a463470383e701d648bc6cf83cf02ce004404581611e5a0e7c220853d05890046008808a8053073c2ac85570d5e04bc012c0d7039e078409f94ad1a52346a001c00323210086010903307d240da010c2eb030241ec1f1853920e60bf4996858f1c81003e7c083e91ef9000e07b80d901b6035c014804f062e000c7cd8f951ee20f947c7932d0b1e02047af82251ed1000e18b80db001e024c027802d00a600bc00d80af015a035c5918025005200849df8191060203040ed800302ca029c85092a71e3a1bac81281e319a23f347aa87e72469029e02980db001e024c027802d02ca0c5c017801b01ee02b406b8b23004a00a401093bf032203640c080a7040a063c072933f03821c0c24b89a4814f059400681d10052006c01093bf004a4cb49fd858f010234940af843d13d207cc17182451dd20a347794053805202c41eb80db009e033c06b8e03001e0c04049802d004a02b4014801b00424efc0c88e6503022c8c6ef933f0e0646542108df101ee39641f28e51265a163c0408d2503e609c46688e4a809f02b406b80cf01b6003c0498b23004a00a400d8021277e064418b804f01e2029c02983e90a9606046ed80d30142063c63a933e8127009405680d701b600a400d8021277e064408882270e1d013e0788025015a035c06d800f0052006c01093bf0322013c029854b03020fa415180f7019e042c99693fb0b1e34940af843d010251540f981d113d2024c7368ee702ca504a049c18f01260b8c09b8cd11cf5042e7878ec1031e0702078c04f01b6042c11380f08217013c0298025015a035c06d800f0052006c01093bf032203dc06780d9018202c4057932d27f6163c692815f087a02040f9861d048a01cc088810b1d5641047198ef502ca332c66887e71e91042e0858e0f044a3862085c10b0c523f42085c25b093a0bf2029c0f701b2035c01480531f2e3dcc1f18f91265a163c0408f61044a3daa029c02905460fa47c68f6f265a163c7ae8081044a3d9a027c0d701ee0364027805305460fa47c68081050d014e07b80cf01b2035c06080291f2e3dcc76e8e0500a60f8c239829103363e4415e932d27f6163c371843d23563d82027c0d9019e009405680d701b6003c014801b00424efc0c883310e1e044407b818d009e0f8c0f880810215013e78a8e5b1d964134027816506b209d424a81c8831b0a8c1f4854b0319064611586b32882084a0c6c1910662009400d818101a602843878111034e0adc0c680811d810ade0508191034e06341798e98831b06440e0810328ae38bc8fd818c834f3c3c6ed8e6d27f610f44ef410b821639c46f08f15034e3bd2085c04f05e63f7c74e8e1902163ffa143c2a307d23e347b78f670d3a08947ae4271819e036c0018e1705e6377a001c0db005a006c0b28003030242f495383c700a609d20c0c13309320282001c02f02ca064406c80db03b6060421e93fb040a515c0728003233e0e54392818d208d081678e8f1307ca3c420c0c19105c6277c78e8ef3092e0d640514137826e06041028f8507d23e22102c2e313be152c78541819d7a0fa475c41379c8e0fa4726400f815a02bc0c080f7019e036406d80d7016200a409b8129001e057c99683d701e2085418581f102660a2a0f8d0b11d8e42b48248f911ca6069e029810b88e6059413a40f181e2426485083e3212903c60d3909707ca424a007c01b026e048407b80250252042c05680af0302033c06d80d7016200a401083d90c4217b4692800f174208ac8cb827927f651042358599066a41140f1826701e2069c01690971376)))) (q (q (ReplayFast.packedGroup 6 0x3c2425c801b060e02f410d8863028e494a009c0fd0006003c27782010026003415380df084613a43668fc70c2a0bfa009c00309de127407680a0801f07540014005a0c20f8c83140038006004c0f08151001e35342e38493000a3322009c003001e10540094005803e025c0078493000a184c0b18d431b39004e049801309c6025c0108abb0dea5024021402180420004012822920f9009604b8305001d008600f80970042003a009c01f012e003c002826105d640e40098021860a40ca009c01f012e168c2cf8001281240ea001c01f0026000a00fc00502a9004e0028155012e004c00f80210792058a010c00505d5007e0589036802700140078155012e400400982eb2065004e0078097200241ec0e7813f0ca21394040853d1dfe15448c68012801f001400781cb03ba056c09f81550181003e0078005003e0554001401f801e07842f68029001f003c0f08151002200141068155011e0bac7d94011839e14f4019400f801a00440028155001e07fc027400f801e004600281550dea00441ef915f080e3fea008c48f052a00440a881d302821a8c3278e0b0b2500460498005041a09942a28a58801f0014106809302aa151452c8fbd01563eca002c025012e019c00782bf059608bc06c82d324ba00140088021003e226c32982e5027e05041678151274d0086002800f01b2009416582e9012e368c203830503a60314167401f8002007c14580b30475007e77d936f20c601fc8334011800a003c06c82cb057e49741698097045e0ad4033800104a604648c6811d022e05fc4b18027029a099c1ef90131ef24dbc7578e39036e030c0178bf303bd001600780d9004a0b2c15f925d05a6025c1178067007609dc79b801f000a046407a811d231a045c98d831f004e0f7c00884150822492426a80a1042a3e1a008c1d303321a94130853d0025001600782bf0596036492e82d3012e08bc0338005192e382c0a080110ca6226a002c025001e036401d82bf003e025c139826b00420504020813f158a1a640c58b11000a0442020c025001e09cc13580210282101c06c803b057e0b2c13b801f05a6025c1178f3724ba488c43d800d018e0c7c0714021801e09cc04b822f057e0b4c165826501b24974329889b00ae010200fc1fb03fa0242007c025001e07f400781cf004a016420a8021003e097c2ab401f839e033c01d946b0121003e0128059001e101c027400f804a016420884150042003c12f80a6801f009402c800f012610540068411080e054401080b500ce025c00f807704de01e403a824300fa15140698065011602cc037407d8d2a181c031801308c602940a7842f010901d6049819300e901e604b861880ef181c049809705020c9c30c8193012e01d603a80ea803f00ec0078093004a016420a800d0822101c0a8802100ce046408e918d003e194c0e680770642064c817828f01ae085203bc64f0c9a463430380b5012e09bc052845900c60e4414b86190ca64634049807903560c7403b40798ca6024c131821300ef4c6c03e84d50a6a028200fc607016a025c09f86990d4a4e9423181831b0e007c1c78078803f024c07991cf005610bc924931b09aa028429a801e801f024c0128059082a104401080b50ca2195c32d865f027e1a8c35286a7274a0a24067803b001e118c56282491b0e01dc0c980890159038e2a28312811307b40884077a74a1a9c351865f048605b412282ed05de03bc588400f8042194409f86a30d4e0a2401d80cf274a197c049802500b210542088407016a019c04b800f012201dc12182450c32031c1918331052a314417d84e70111031e8c68d2b02ea2c4203bc00f0126064c328813f0c3201d48178119023a0b5c94c821480b300840338ffa8043025c033805903a605040f086a30d4a1a9c328864f00420c14629941b0e2e36d430c80770379008602c81d30d4e48f40a086510d4a1a8c01f8025012e031470580c7075a08440f187171116115c30c80e30326008499d906881c7070c0de40c7812e01640e986a7247a031470581e1001e024c04b80670c3206642718260818b078404981410c9e074c351803f03ea025c20c85932836186499a92db03c60f7c05e80bb052a038c08b8041012a51dc0c290ae80b300fc012809702a2101c20a8411045a4cd496d821103c6016435186990d4a1a9c0e781cd03ce024c0278463158a4d8c248847f0e2a18640c980ad818a492202cc03f004a054410881e3082210542038059015a51ac06386af0d6614bc96440c7804a105401f84070822155c056c093004a054410881e325b6025c05692fd009e14cc22c8063065a04440ac8193052e1864062d31b09aa00e2056c13f0c9a041402780a78c0e11b202cc059004b025c4bc80a70006073c0f085ed0c0a009416c825f09d200a2053c0ad0c8a220409f81d30c9e32342f64097839607740ad813f015a0312033c0970552039403381cb055e04fc37f93a480cf025c07282a900ce087c55d92d90dea5024063801b274a043c0e980eb00ea42347e180a720cd03ae83f8fbd20c6029ea3b8201047a05444bc407580ea51dc0758fbb0402029c4bc40eb8c2608ea03ad06b00ea3c1a072c2bf059646e204bc2a90ada072c157813f0d461a9c0d1809681af152c7bd84d51d0903160e581dd02b604fc060c1cf000502c61f483e5001a) (ReplayFast.packedGroup 6 0xc96d81d70d2a4cd4939801f039607bc2018b88803f0b8435281cb041a0c9c34a933525b649cc12081a503de44dc0e1847e802b000c302820704ba0e0c00a8018803744dc01f8023005645f40868c5d06a2089c14a88fc80330824302820704ba0e0c01a83b6802b30fc166400983aa014a001c0030bb2005400482c727a20184a3b400b9a9a1d0a004c0030032006c0058008803700640e581530035006600a80030086002200ac003002a0cdc00c801f005e028c198807102ba17440eb826b07620ea411d80c907264efc25f844d0a7a03e40db402f8ba205ba00fc003066e006400a81cb02a6002c00dc051030d002e0e5815305a2014400540198bb2000a00ac337001305742ec85d103ae05cc0bb92630d460b82001c015039e054c0e58003001200dc02f801100323cc419b81b11b8601ec09c4019802a054c0e580030012004402f865303aa073c00c817303f21734358804a8033000c00480370cd20b1c0204011866e05da004c003002a07540a981cb037205dc130808309260042001c009007600540a981cb03aa000c11e823b0516080401e8565239a3f3a001c009066200540a98653039e000c03d889b048607ec0ea8007195208cc12f805c800700ec00a801b000e006487a8aed0076005400d81530ca6072c0e780070032000c7d682210d662f72001c15502a6072c001801f0089006e0ea852f000e006410b832b00b600bc00d8038805f0ca488e401b8a5e05540a981cb03aa001c00c82170656016c00d821f0006007e0818e9f1d2a08947564003800600bc1468fa8801300540ea80090a5e001c02e4009807600540a981cb0012007c7e4820100ae3fdc1129043045e015202bd40900ab0254854401f83aa064c06a8327000e0174357853103d100260a981cb21ea0064003864d0c3218240048203003e3f2406590a8803f05540c98311061e0ca4096896d05ee00ba004c153039643d430c8055003e006400381d508d6015c14a843700d6032c004405782aa3f24043904280ab001c1da8c530abd00ee00a81d5039e07e415686af0001005602a80150cd60b6c01d82d12892010c19b80a30ac6204403680c8808719ac0dc806104ae06d201dc01500c2010c16d866b0e0a1d3c17c914727624c4403080a302021c2c4199251007644040668475033e0d0c150919f1dca08940c3853927e9010e77281be802b005402b8d4d093d005602b8d4d0086017c19b81730b9a183c00a81150361015e069805500860b44a24861928ee196c6d8882101c2017a02ac04300aa01cc2e6819300be183c6c0882080ab19ac0aa80430e1620cc0398193058608e482182dd09ae0b9a021c04301a6015403081c880ab0284a1480d28087010c03080518a720322021c33300860ad416085cd24a21c2c249849d09361d8c3f181d705ea14e4028804f1bf22a5a028c60f0ace44945fa8393046a10649d283c105c2169c130404f858e05ca021c3330083173401dc60f0ff900d60e58576806717640b9403184c2400c064402f931a06b2014c49d013206ca013c3c90191009602692f880035144000402183ca000200fc1210001007608f8000803304a4000401383a20002007c127000100360a5800080170b0c08d4007825e0002002c49b0361000e01a820105be2fcc4f640018002048c00140018006075c0028001000e003c001800b053615bc0af801301a21a8c2c980bd0562330c107400b8006028406984ef00160074258800d01322f1400c8bd4803b50dc001400b82aa083452c800b1f65006604d8bbb2775004e0bd916501a10016003800f003e000c24e800d09621b3c09889790256314c01340018006003c00381d7025604c44bc8967000a02bc06c80db044200340008013046e45ac311800d093a0a3c8f940138132127410c8bd6800b25e40bf887d00b600741ed8013017202ec994892902860514013800d208a38ec002401380b631f400e801910fa34a44bc896702fe004c01080bd004e0094197825f031100961268024804f4cf495b40258962003404c8055004900861ed817f00d202fc25c800d1e3e00840c4832f0652026401280550556001613d8004804b127451b40218d5e11bc12f8107069d004e165815524ba05e40284007800604ac009800f003e05740108027000613bc01280070002003424e80d30142504c0148eb107c64de2014c3dd24120a5498d402783960a6c2b7815f0d461a641d38eb48043004c00f815d000600840af8254804303f4007801f02ba00940008007001a127406980a10206504a003c00f0026007c01282a701be4ca425890010c0625e40038f3918a6036c27488310d6603ec031859900320a54a18865d205e0c741814013801e007c0098039000613bc1e5800309de00840694013803e004c007802500020864130853907490096110821f015e464200fc1d70005004e00181d70006003c00980dd004a034c00f845104a90096007802508a2009a012c00309de00e41e58157049d004e0e5800f000613bc0a48013004a0f2c01c4027804e0284051849d02d1009e100809b224d00960ad800309de034c01c8021803e026c26f87a928c9004e00781cb0292056c00980d30072007c04d85c7000613bca33401f933605cc0188ab68027003c009801f001a1274084401f8026003c12782a70846036c27486cd1062)) (q (ReplayFast.packedGroup 5 0x7dc0d08187008e06fa00cc0210969005e41c8013002a0044001800d016e1814005832f0146167410c826902fa09b49b38029096211bc8028497036650ac0b840158032004c00288390c26000c006800b0432028c2ce801703d6186400a900a802f028c30980030b8e002c10c81b904ce4ffc08194270fc61ebc00b4019801e20e400280a3033a040ca2781be802f16a42d5863b09b20f9426e4013800a17740098039000a20e40ca8103289e039a00ac1330191004e309800f000a0b6c10c928b0026177409a4013800a177400880030b8e002c00281b90c260b6c10c928b047227a40748099068100460098002801f3b94002c43f0009002e0a88002800b001400580030b8e05440af81770c2617342b4862f0ff61ee401385a6801705cc00280a30b9a002c228809b12121f5c3fc8282801717340b980050006171c0ad860f02ee003c3174005800a002c0bb40058b3a0012007cbab21fd001600282c702ee184c160813901460b2415d82b5000600342e3821903d600540278151002218642e6800f003a402c82e8ea11dd604cc23d8258802b04e4193861301464fc41ce81b10c0e0942008c17703720d140f582190c2607640518003001a18642e6900b1eda417424b81bb243a1c82005c2c70146000c0ad815f009e026c0ad80070b8e51dc00589090b99002e00685c70fae1fe43168493093a1564069400580be0b1c0054003800607d4a018003000a034c0ea8015066200dc02f86690032005c001800501a60054198805f0032054c0e580110c26194c32681cf0c0a226c19380a50c321324235853d006100660a9864f0ca6083444d81e3004a506a00ac00501a6054c0e580490cd2127a005c1b902ed0016002843f0531001624f8005000600dc02f8669001600540eb801e802b000c002805f001600dc3348017002a173430c947724a2151486940178662005c008947f066e04e200bc56f032e1a8c353813d04fa483418d400b866205742e881d70aa600440cb856f187e1a8c353827d003248349814005800a00cc19b800a800b006c6a680170e161d8c2528004802f005c0c9805f0016008c24e81d7214a152c7c54023802e017c005801b9a9a006a005c00b0065005e6a6801702ba007e24e801ba4a2173200bc003041a0c9c303933525b649cc2a181d700360094026930304221c549df822701aa0a540d491d9005a1c5c159845d1eea416c2a580168037000c1068327266a007c00d808d198e124c011401f83ae000c10692db24e600e4917801f0056124c003803f0422043c30c836d25320354786402b9a9a51dc3858cc9106602a435c4023856a3534a3b926c803f) (q (ReplayFast.packedGroup 3 0x28c16d800d000221340db4001801e14bc00386030006057c00980b702d609e40b181550476064c11f8000801b001c001815f0026003c00480a3000a00640d7809d05860a7c092826d036d00060078003001a410481f83e5000240f2007c0070006057c0098005001e01840e3400f800e000c0af8013013d001e003800980c20012000c0110001001e007801302de001c00280150006171c0ad80090cd6061c24e9251037d005605181a105b6000c0ad884d06120ed404c819d03f6061c2588497048d004e00b8013002a0cbc007859d0432006c34a869b004208f41348d22803700540fd8011002e003c41c8013002a) (ReplayFast.packedGroup 0 0x1c00580070006057c00280130012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33849 : (runProg 6 (evenMask 217) (s33849,get4 s33849 0) p33849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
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
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h46 h47 h54 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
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
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33849 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,Z7621,(R u1 Z3 1)⟩,⟨(R u20 Z879 20),(R Z5201 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u68 Z1848 68),(R Z5772 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6939,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z286,Z4228,(R Z7754 u28 28),Z286⟩,⟨Z1124,(R Z5350 u90 90),Z1124,Z1124⟩,⟨(R u7 Z1996 7),Z6118,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3106,Z7066,Z3106,Z3106⟩⟩,⟨⟨Z450,(R Z4500 u117 117),Z450,Z450⟩,⟨Z1447,(R (R Z5542 u106 106) u107 107),Z1447,Z1447⟩,⟨Z2256,Z6342,Z2256,Z2256⟩,⟨Z3422,(R Z7252 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z700,(R Z4921 u90 90),Z700,Z700⟩,⟨(R u1 Z1672 1),Z5658,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2582 u54 54),Z6593,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3651,(R Z7449 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,Z7659,(R u65 Z29 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5242,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1885,(R Z5802 u107 107),Z1885,Z1885⟩,⟨(R (R Z2876 u120 120) u127 127),Z6974,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4276 u90 90) u106 106),Z7787,(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R (R Z5369 u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z6184,Z2052,Z2052⟩,⟨(R u126 Z3200 126),Z7106,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z4556 u106 106) u107 107),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1498,Z5575,Z1498,Z1498⟩,⟨(R Z2344 u111 111),(R Z6412 u28 28),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3469,Z7286,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z733 71),Z4966,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1735,Z5680,Z1735,Z1735⟩,⟨Z2620,Z6660,Z2620,Z2620⟩,⟨Z3692,Z7484,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4067,Z7701,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1049,(R Z5270 u106 106),Z1049,Z1049⟩,⟨Z1928,Z5841,Z1928,Z1928⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z6997 u28 28),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z334,(R Z4387 u107 107),Z7826,Z334⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5391 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2089 57),Z6232,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7145,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z625,(R (R Z4607 u107 107) u117 117),Z625,Z625⟩,⟨(R u63 Z1568 63),Z5603,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u47 Z2423 47),Z6492,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3564,Z7330,Z3564,Z3564⟩⟩,⟨⟨Z787,Z4997,Z787,Z787⟩,⟨Z1765,(R Z5715 u106 106),Z1765,Z1765⟩,⟨Z2663,Z6889,Z2663,Z2663⟩,⟨Z3738,(R Z7526 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4107 u117 117),(R Z7733 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5305,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1966,Z6048,Z1966,Z1966⟩,⟨(R u121 Z2964 121),Z7025,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4439,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),(R Z5511 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2193,Z6300,Z2193,Z2193⟩,⟨Z3341,(R Z7205 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z654,Z4652,Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5627,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2506,(R Z6538 u28 28),Z2506,Z2506⟩,⟨Z3614,Z7407,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z840 65),(R Z5032 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z5743 u117 117),Z1818,Z1818⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6913,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3784,Z7587,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3837,Z7626,(R u1 Z9 1)⟩,⟨Z909,Z5222,Z909,Z909⟩,⟨Z1855,(R (R Z5779 u106 106) u117 117),Z1855,Z1855⟩,⟨(R (R Z2821 u117 117) u120 120),Z6945,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z291,(R Z4239 u117 117),(R Z7762 u28 28),Z291⟩,⟨Z1128,(R Z5355 u90 90),Z1128,Z1128⟩,⟨(R u71 Z2013 71),(R Z6132 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3118,Z7075,Z3118,Z3118⟩⟩,⟨⟨(R Z462 u12 12),(R Z4520 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5551 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2268 u12 12),Z6360,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3430,Z7258,Z3430,Z3430⟩⟩,⟨⟨Z704,Z4929,Z704,Z704⟩,⟨(R u65 Z1700 65),(R Z5664 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z6602,Z2596,Z2596⟩,⟨Z3663,Z7457,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,Z7681,(R u65 Z33 65)⟩,⟨(R u20 Z977 20),(R Z5249 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1895,(R Z5809 u107 107),Z1895,Z1895⟩,⟨(R u56 Z2888 56),Z6981,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4288 u90 90),Z7796,(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z5375 u90 90) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2067,(R Z6196 u28 28),Z2067,Z2067⟩,⟨(R u126 Z3204 126),Z7123,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z4564 u106 106),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u126 Z1536 126),Z5587,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2377 126),Z6428,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3475,Z7294,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z745 71),(R Z4975 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1741,Z5688,Z1741,Z1741⟩,⟨(R Z2635 u59 59),Z6682,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3710,Z7499,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,Z7708,(R u65 Z69 65)⟩,⟨Z1070,(R Z5278 u107 107),Z1070,Z1070⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5853 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z7003,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4393,Z7839,(R u7 Z342 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5397 u90 90),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u57 Z2100 57),Z6245,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3320,Z7153,Z3320,Z3320⟩⟩,⟨⟨Z632,Z4623,Z632,Z632⟩,⟨Z1582,(R Z5611 u106 106),Z1582,Z1582⟩,⟨(R u47 Z2463 47),Z6502,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3570,Z7349,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5012 u106 106) u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1773,(R Z5723 u107 107),Z1773,Z1773⟩,⟨(R u56 Z2667 56),Z6893,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3754,Z7537,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4191 u90 90),(R Z7739 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R (R Z5331 u90 90) u107 107),Z1105,Z1105⟩,⟨Z1974,(R Z6062 u28 28),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7036,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4455 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5515,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u47 Z2200 47),(R Z6310 u28 28),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3376,Z7222,Z3376,Z3376⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4665,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1640,Z5633,Z1640,Z1640⟩,⟨(R u57 Z2518 57),(R Z6550 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,Z7418,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z849 65),(R Z5038 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,(R (R Z5754 u106 106) u107 107),Z1823,Z1823⟩,⟨Z2706,Z6923,Z2706,Z2706⟩,⟨Z3801,(R Z7591 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,Z7641,(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5233,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u68 Z1860 68),(R Z5790 u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 Z2829 56),Z6957,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z295,(R Z4259 u90 90),Z7769,Z295⟩,⟨(R u7 Z1137 7),(R (R Z5359 u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2024 u111 111),Z6154,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3123,(R Z7085 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4528,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1476,Z5559,Z1476,Z1476⟩,⟨(R u76 Z2288 76),Z6380,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3446,Z7267,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),(R Z4933 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,(R (R Z5668 u106 106) u117 117),Z1706,Z1706⟩,⟨Z2605,Z6632,Z2605,Z2605⟩,⟨Z3670,Z7464,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R Z7689 u28 28),(R u1 Z41 1)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R Z5254 u117 117),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z1908,(R Z5819 u117 117),Z1908,Z1908⟩,⟨(R u56 (R Z2901 u54 54) 56),Z6986,(R u56 (R Z2901 u54 54) 56),(R u56 (R Z2901 u54 54) 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4307 u90 90),Z7808,(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R Z5380 u90 90) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2077 u120 120),Z6206,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3208 126),(R Z7130 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R (R Z4576 u106 106) u117 117),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1553,Z5593,Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z6444,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,Z7299,Z3519,Z3519⟩⟩,⟨⟨Z772,Z4983,Z772,Z772⟩,⟨Z1754,Z5696,Z1754,Z1754⟩,⟨Z2646,Z6709,Z2646,Z2646⟩,⟨Z3725,Z7510,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4088 u107 107),Z7717,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5283 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1953,Z5918,Z1953,Z1953⟩,⟨(R u121 Z2956 121),Z7011,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4407 u117 117),Z7848,(R u71 Z362 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5403 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6260,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3324,Z7165,Z3324,Z3324⟩⟩,⟨⟨Z644,Z4632,Z644,Z644⟩,⟨(R Z1603 u127 127),(R Z5617 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2495,Z6518,Z2495,Z2495⟩,⟨Z3579,Z7365,Z3579,Z3579⟩⟩,⟨⟨Z799,(R Z5021 u107 107),Z799,Z799⟩,⟨Z1790,(R Z5728 u117 117),Z1790,Z1790⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6897,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3762,Z7563,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z261,Z4204,(R Z7743 u28 28),Z261⟩,⟨Z1112,(R Z5341 u90 90),Z1112,Z1112⟩,⟨(R u7 Z1981 7),Z6086,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z7049,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4469,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1355 27),Z5521,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2243,Z6320,Z2243,Z2243⟩,⟨Z3384,(R Z7238 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z681,(R Z4680 u117 117),Z681,Z681⟩,⟨Z1654,Z5641,Z1654,Z1654⟩,⟨(R u121 Z2541 121),(R Z6565 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,Z7439,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z856 65),(R Z5047 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,(R (R Z5759 u106 106) u107 107),Z1830,Z1830⟩,⟨(R (R Z2717 u84 84) u120 120),Z6927,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3808,(R Z7596 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7650 u28 28),(R u65 Z21 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z5238 u107 107),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1865,(R Z5796 u107 107),Z1865,Z1865⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6967,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4264 u90 90),Z7778,(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R Z5365 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2042 56),Z6174,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3195 126),Z7100,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z4547,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1490,Z5566,Z1490,Z1490⟩,⟨(R u47 Z2310 47),Z6404,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3454,Z7277,Z3454,Z3454⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z4943 u90 90) u107 107),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1724,(R Z5674 u107 107),Z1724,Z1724⟩,⟨Z2611,Z6646,Z2611,Z2611⟩,⟨Z3677,Z7472,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R Z7695 u28 28),(R u1 Z45 1)⟩,⟨Z1032,Z5262,Z1032,Z1032⟩,⟨(R Z1922 u117 117),(R Z5828 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2936 57),(R Z6992 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4376,Z7821,(R u71 Z330 71)⟩,⟨(R u20 Z1187 20),(R (R Z5385 u90 90) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2081 u120 120),Z6216,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7138,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R Z4592 u107 107),Z599,Z599⟩,⟨(R u63 Z1562 63),(R Z5599 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6460,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3528,Z7305,Z3528,Z3528⟩⟩,⟨⟨(R Z781 u12 12),Z4989,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1761,(R Z5709 u106 106),Z1761,Z1761⟩,⟨Z2658,Z6885,Z2658,Z2658⟩,⟨Z3732,Z7520,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z4095,Z7726,(R u76 (R u68 Z185 68) 76)⟩,⟨Z1082,Z5292,Z1082,Z1082⟩,⟨Z1959,Z6036,Z1959,Z1959⟩,⟨(R u121 Z2960 121),Z7017,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4416,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1235,(R Z5410 u90 90),Z1235,Z1235⟩,⟨(R Z2159 u46 46),Z6288,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3331,Z7174,Z3331,Z3331⟩⟩,⟨⟨Z650,Z4641,Z650,Z650⟩,⟨Z1614,(R (R Z5621 u107 107) u117 117),Z1614,Z1614⟩,⟨(R Z2502 u111 111),Z6529,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3594,Z7391,Z3594,Z3594⟩⟩,⟨⟨Z808,(R (R Z5025 u107 107) u117 117),Z808,Z808⟩,⟨(R Z1814 u67 67),(R Z5734 u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6905,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3778,Z7576,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z269,(R Z4219 u107 107),(R Z7749 u28 28),Z269⟩,⟨Z1118,(R Z5345 u90 90),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6104,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z7059,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4488,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z5527,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2248,Z6330,Z2248,Z2248⟩,⟨Z3412,Z7247,Z3412,Z3412⟩⟩,⟨⟨Z687,(R Z4696 u117 117),Z687,Z687⟩,⟨Z1658,(R Z5653 u106 106),Z1658,Z1658⟩,⟨(R Z2556 u117 117),Z6580,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3642,(R Z7444 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z869,(R Z5196 u90 90),Z869,Z869⟩,⟨(R Z1844 u4 4),(R Z5766 u106 106),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2738,Z6934,Z2738,Z2738⟩,⟨Z3827,Z7604,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,Z7622,(R u1 Z4 1)⟩,⟨Z881,(R Z5202 u90 90),Z881,Z881⟩,⟨(R u68 Z1851 68),(R Z5774 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u126 Z2815 126),Z6941,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z288,Z4231,(R Z7757 u28 28),Z288⟩,⟨Z1125,(R Z5352 u90 90),Z1125,Z1125⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6120,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z3114,Z7070,Z3114,Z3114⟩⟩,⟨⟨Z459,Z4508,Z459,Z459⟩,⟨Z1461,(R Z5544 u106 106),Z1461,Z1461⟩,⟨Z2259,Z6348,Z2259,Z2259⟩,⟨Z3424,(R Z7253 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z701,Z4924,Z701,Z701⟩,⟨(R u65 Z1689 65),(R Z5659 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2585 u54 54),Z6594,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3653,(R Z7451 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,Z7671,(R u65 Z30 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5243 u117 117),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1888,(R (R Z5803 u107 107) u117 117),Z1888,Z1888⟩,⟨(R (R Z2877 u117 117) u127 127),Z6975,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4279 u90 90) u107 107),Z7789,(R u7 Z312 7)⟩,⟨(R u71 Z1161 71),(R Z5371 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2057,Z6188,Z2057,Z2057⟩,⟨(R u126 Z3201 126),Z7113,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z4559 u106 106),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1499,(R Z5577 u117 117),Z1499,Z1499⟩,⟨(R Z2345 u111 111),Z6416,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3470,Z7288,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z736 71),Z4968,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1736,(R Z5683 u117 117),Z1736,Z1736⟩,⟨Z2623,Z6668,Z2623,Z2623⟩,⟨Z3696,Z7488,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,Z7703,(R u65 Z66 65)⟩,⟨Z1051,(R (R Z5273 u106 106) u117 117),Z1051,Z1051⟩,⟨Z1931,(R Z5843 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2949 121),(R Z6999 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4388 u107 107),Z7828,(R u7 Z336 7)⟩,⟨Z1196,(R Z5392 u90 90),Z1196,Z1196⟩,⟨(R u57 Z2091 57),Z6236,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3317,Z7146,Z3317,Z3317⟩⟩,⟨⟨Z628,(R (R Z4608 u107 107) u117 117),Z628,Z628⟩,⟨(R u63 (R u27 Z1571 27) 63),(R (R Z5608 u106 106) u107 107),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨Z2454,(R Z6493 u28 28),Z2454,Z2454⟩,⟨Z3566,(R Z7333 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z788,Z5000,Z788,Z788⟩,⟨Z1766,(R Z5717 u107 107),Z1766,Z1766⟩,⟨Z2664,Z6890,Z2664,Z2664⟩,⟨Z3739,(R Z7527 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4108 u117 117),(R Z7734 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5308 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1971,Z6052,Z1971,Z1971⟩,⟨Z2965,Z7026,Z2965,Z2965⟩⟩,⟨⟨Z387,Z4443,Z387,Z387⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5512 u107 107),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u47 Z2194 47),Z6302,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3372,(R Z7217 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z657,Z4656,Z657,Z657⟩,⟨Z1637,(R Z5628 u117 117),Z1637,Z1637⟩,⟨Z2507,(R Z6542 u28 28),Z2507,Z2507⟩,⟨Z3615,Z7409,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z843 65),Z5034,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z5745,Z1819,Z1819⟩,⟨Z2694,Z6919,Z2694,Z2694⟩,⟨Z3786,(R Z7588 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3839,Z7629,(R u1 Z11 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5225 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u68 Z1857 68),(R Z5781 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2825,(R Z6949 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z292,(R Z4240 u117 117),(R Z7764 u28 28),Z292⟩,⟨Z1129,(R Z5356 u90 90),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6136,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3119,Z7077,Z3119,Z3119⟩⟩,⟨⟨(R Z464 u12 12),Z4523,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5552 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2285,(R Z6362 u28 28),Z2285,Z2285⟩,⟨Z3441,Z7261,Z3441,Z3441⟩⟩,⟨⟨Z705,Z4930,Z705,Z705⟩,⟨(R u65 Z1701 65),(R Z5665 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2598,Z6610,Z2598,Z2598⟩,⟨Z3665,Z7459,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3878,Z7683,(R (R u65 Z34 65) u67 67)⟩,⟨(R u20 Z983 20),Z5250,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1897,(R (R Z5812 u107 107) u117 117),Z1897,Z1897⟩,⟨(R u56 Z2897 56),(R Z6982 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4291 u90 90),Z7798,(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R Z5376 u90 90) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2069,Z6200,Z2069,Z2069⟩,⟨(R u126 Z3205 126),Z7124,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z4567 u106 106),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u126 Z1541 126),(R Z5588 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2382 126),Z6432,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3509,Z7295,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z748 71),Z4977,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,(R Z5689 u117 117),Z1744,Z1744⟩,⟨(R Z2638 u59 59),Z6688,(R Z2638 u59 59),(R Z2638 u59 59)⟩,⟨Z3712,Z7500,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4083 u106 106),Z7713,(R u65 Z70 65)⟩,⟨(R Z1072 u117 117),(R Z5279 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5855,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z7004,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4396,Z7842,(R u7 Z343 7)⟩,⟨Z1210,(R Z5398 u90 90),Z1210,Z1210⟩,⟨(R u57 Z2102 57),Z6248,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3321,Z7154,Z3321,Z3321⟩⟩,⟨⟨Z635,Z4624,Z635,Z635⟩,⟨(R Z1600 u91 91),(R Z5612 u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2472,Z6512,Z2472,Z2472⟩,⟨Z3572,(R Z7354 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z796 76),(R Z5014 u106 106),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1787,Z5725,Z1787,Z1787⟩,⟨(R u20 Z2670 20),Z6894,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3756,Z7544,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4192 u90 90),(R Z7740 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,(R Z5333 u90 90),Z1106,Z1106⟩,⟨Z1975,Z6068,Z1975,Z1975⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7037,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4456 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5516,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2204,(R Z6312 u28 28),Z2204,Z2204⟩,⟨Z3378,Z7226,Z3378,Z3378⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4667,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1649,(R Z5634 u117 117),Z1649,Z1649⟩,⟨(R u57 Z2524 57),(R Z6552 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3619,Z7419,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z851 65),Z5040,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,(R (R Z5755 u106 106) u107 107),Z1824,Z1824⟩,⟨(R (R Z2714 u84 84) u120 120),Z6924,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3803,(R Z7592 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R Z7643 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5235,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u68 Z1862 68),(R Z5791 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6961 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z296,(R Z4260 u90 90),Z7771,Z296⟩,⟨(R u7 Z1139 7),(R Z5361 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z6162,Z2030,Z2030⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7090,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,(R Z4539 u117 117),Z493,Z493⟩,⟨Z1484,Z5561,Z1484,Z1484⟩,⟨(R (R Z2289 u106 106) u107 107),Z6382,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3447,Z7273,Z3447,Z3447⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z4935,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1712,(R Z5670 u106 106),Z1712,Z1712⟩,⟨Z2607,Z6634,Z2607,Z2607⟩,⟨Z3671,Z7466,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R Z7690 u28 28),(R u1 Z42 1)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),Z5256,(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1919,Z5821,Z1919,Z1919⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6988,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4308 u90 90),Z7810,(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R Z5382 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2078,Z6208,Z2078,Z2078⟩,⟨(R u126 Z3209 126),(R Z7132 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4583 u106 106),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u27 Z1554 27),(R Z5594 u117 117),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u126 Z2394 126),Z6448,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,Z7300,Z3521,Z3521⟩⟩,⟨⟨Z774,Z4984,Z774,Z774⟩,⟨Z1757,(R Z5698 u117 117),Z1757,Z1757⟩,⟨Z2647,Z6710,Z2647,Z2647⟩,⟨Z3726,(R Z7512 u28 28),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4091,Z7722,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z5285,Z1076,Z1076⟩,⟨Z1954,Z5950,Z1954,Z1954⟩,⟨(R u121 Z2957 121),Z7012,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4408 u117 117),Z7851,(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5404 u90 90) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2145,Z6268,Z2145,Z2145⟩,⟨Z3325,Z7166,Z3325,Z3325⟩⟩,⟨⟨Z646,(R Z4633 u117 117),Z646,Z646⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5618 u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2497,Z6520,Z2497,Z2497⟩,⟨Z3589,Z7383,Z3589,Z3589⟩⟩,⟨⟨Z800,(R Z5022 u107 107),Z800,Z800⟩,⟨Z1791,Z5730,Z1791,Z1791⟩,⟨(R u20 Z2675 20),Z6899,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3763,Z7567,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z263,Z4208,(R Z7744 u28 28),Z263⟩,⟨Z1114,(R (R Z5342 u90 90) u106 106),Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z6093,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7055,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4475 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1358 27),(R Z5522 u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2244,Z6322,Z2244,Z2244⟩,⟨Z3385,Z7243,Z3385,Z3385⟩⟩,⟨⟨Z682,Z4687,Z682,Z682⟩,⟨Z1655,(R Z5643 u117 117),Z1655,Z1655⟩,⟨(R u121 Z2542 121),(R Z6566 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,Z7440,Z3635,Z3635⟩⟩,⟨⟨Z859,Z5049,Z859,Z859⟩,⟨Z1832,(R Z5761 u106 106),Z1832,Z1832⟩,⟨(R (R Z2718 u84 84) u120 120),Z6928,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3809,Z7598,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7651 u28 28),(R u65 Z22 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5239,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1871,(R Z5797 u107 107),Z1871,Z1871⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6969,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4268 u90 90),Z7780,(R u7 Z303 7)⟩,⟨(R u7 Z1146 7),(R Z5366 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2044 56),Z6176,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3197 126),Z7102,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4548,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1495,Z5567,Z1495,Z1495⟩,⟨(R (R Z2320 u46 46) u61 61),Z6408,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3455,Z7281,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z722 7),(R Z4946 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5675 u107 107),Z1726,Z1726⟩,⟨Z2612,Z6648,Z2612,Z2612⟩,⟨Z3689,Z7479,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4055,(R Z7696 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1038,Z5266,Z1038,Z1038⟩,⟨(R Z1923 u117 117),Z5830,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6993 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4379,Z7822,(R u71 Z331 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2082 u120 120),Z6218,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3302 126),Z7140,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z609,(R Z4595 u107 107),Z609,Z609⟩,⟨(R u27 Z1564 27),Z5600,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u63 (R u47 Z2411 47) 63),Z6468,(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3531,Z7307,Z3531,Z3531⟩⟩,⟨⟨(R Z783 u12 12),(R Z4992 u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1762 u106 106),(R Z5710 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,Z6886,Z2660,Z2660⟩,⟨Z3733,(R Z7522 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4096,Z7728,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1088,(R Z5294 u117 117),Z1088,Z1088⟩,⟨Z1960,Z6040,Z1960,Z1960⟩,⟨(R u121 Z2961 121),Z7018,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4427,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5413 u90 90) u117 117),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2160,Z6292,Z2160,Z2160⟩,⟨Z3333,Z7197,Z3333,Z3333⟩⟩,⟨⟨Z651,Z4643,Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5623 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u111 111),Z6532,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3595,(R Z7401 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z811,(R Z5027 u107 107),Z811,Z811⟩,⟨(R (R Z1815 u67 67) u107 107),Z5736,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u20 Z2681 20),Z6910,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3780,(R Z7578 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z270,(R Z4220 u107 107),(R Z7750 u28 28),Z270⟩,⟨Z1119,(R Z5346 u90 90),Z1119,Z1119⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6108,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),Z7061,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨Z436,Z4491,Z436,Z436⟩,⟨(R (R u27 Z1367 27) u59 59),Z5530,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2250,Z6332,Z2250,Z2250⟩,⟨Z3413,(R Z7248 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z689,Z4704,Z689,Z689⟩,⟨Z1659,(R Z5654 u107 107),Z1659,Z1659⟩,⟨Z2560,Z6584,Z2560,Z2560⟩,⟨Z3644,(R Z7445 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z873,(R (R Z5198 u90 90) u106 106),Z873,Z873⟩,⟨Z1845,(R Z5768 u106 106),Z1845,Z1845⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6936 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3828,Z7612,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,Z7623,(R u1 Z5 1)⟩,⟨Z882,(R Z5203 u90 90),Z882,Z882⟩,⟨(R u68 Z1853 68),(R (R Z5775 u106 106) u117 117),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u126 Z2816 126),Z6942,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z289,Z4232,(R Z7759 u28 28),Z289⟩,⟨Z1126,(R (R Z5353 u90 90) u106 106),Z1126,Z1126⟩,⟨(R u71 Z2007 71),Z6126,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3115,(R Z7072 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z460,(R Z4516 u106 106),Z460,Z460⟩,⟨Z1464,(R (R Z5547 u106 106) u117 117),Z1464,Z1464⟩,⟨(R Z2264 u12 12),Z6356,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3425,(R Z7255 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z702,(R Z4927 u106 106),Z702,Z702⟩,⟨(R u65 Z1692 65),Z5661,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u54 54),Z6596,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3654,Z7454,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z7678,(R u65 Z31 65)⟩,⟨(R u20 Z971 20),Z5245,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1893,(R Z5805 u107 107),Z1893,Z1893⟩,⟨(R u56 Z2884 56),Z6976,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4283 u90 90),Z7792,(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2058,Z6192,Z2058,Z2058⟩,⟨(R u126 Z3202 126),Z7116,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R Z4561 u106 106),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u126 Z1530 126),Z5579,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2346,Z6420,Z2346,Z2346⟩,⟨Z3471,Z7289,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z739 71),Z4971,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1737,Z5685,Z1737,Z1737⟩,⟨Z2632,Z6672,Z2632,Z2632⟩,⟨Z3707,(R Z7491 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4076,Z7704,(R u65 Z67 65)⟩,⟨Z1054,(R Z5275 u106 106),Z1054,Z1054⟩,⟨Z1937,Z5845,Z1937,Z1937⟩,⟨(R u121 Z2950 121),(R Z7000 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4391,Z7829,(R u7 Z337 7)⟩,⟨(R u56 Z1197 56),(R (R Z5393 u90 90) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2093 57),Z6240,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3318,Z7147,Z3318,Z3318⟩⟩,⟨⟨Z629,(R Z4615 u107 107),Z629,Z629⟩,⟨(R u63 (R u27 Z1572 27) 63),(R Z5609 u106 106),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R u47 Z2459 47),(R Z6494 u28 28),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3568,Z7338,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z790 76),Z5004,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1767,(R Z5718 u107 107),Z1767,Z1767⟩,⟨Z2665,(R Z6891 u28 28),Z2665,Z2665⟩,⟨Z3741,(R Z7529 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4115,(R Z7736 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5327 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1972,Z6056,Z1972,Z1972⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7027,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4452,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5513,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2196 47),Z6304,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3373,Z7218,Z3373,Z3373⟩⟩,⟨⟨Z663,(R Z4659 u117 117),Z663,Z663⟩,⟨Z1638,Z5630,Z1638,Z1638⟩,⟨(R u57 Z2509 57),(R Z6548 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R Z7413 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z845 65),Z5036,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,(R Z5748 u117 117),Z1820,Z1820⟩,⟨Z2695,Z6920,Z2695,Z2695⟩,⟨Z3787,(R Z7589 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,Z7632,(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5227,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1858,(R (R Z5784 u106 106) u117 117),Z1858,Z1858⟩,⟨(R u56 Z2826 56),Z6953,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z293,Z4247,(R Z7765 u28 28),Z293⟩,⟨(R u7 Z1132 7),(R Z5357 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z6142,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3120,Z7078,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z467 76),Z4524,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5555 u107 107) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u76 Z2286 76),Z6368,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3443,Z7263,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),Z4931,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R Z5666 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,Z6614,Z2599,Z2599⟩,⟨Z3666,Z7461,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z7684,Z35⟩,⟨(R (R u20 Z992 20) u28 28),Z5251,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1899,Z5817,Z1899,Z1899⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6984,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4296 u90 90),Z7799,(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R Z5377 u90 90) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2071,Z6202,Z2071,Z2071⟩,⟨(R u126 Z3206 126),Z7126,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4571 u106 106),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1542 126),(R Z5589 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2384 126),Z6434,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3510,(R Z7297 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z754 u111 111),(R Z4981 u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1750,Z5691,Z1750,Z1750⟩,⟨Z2644,Z6694,Z2644,Z2644⟩,⟨Z3713,(R Z7502 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4084 u106 106),Z7714,(R u65 Z71 65)⟩,⟨(R Z1073 u117 117),(R Z5280 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5858 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z7005,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4400,Z7844,(R u7 Z344 7)⟩,⟨Z1222,(R (R Z5399 u90 90) u117 117),Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z6252,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7158,Z3322,Z3322⟩⟩,⟨⟨Z637,Z4627,Z637,Z637⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5613 u106 106) u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6513,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3574,(R Z7357 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5017 u106 106) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1788,Z5726,Z1788,Z1788⟩,⟨(R u56 Z2671 56),Z6895,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3757,Z7557,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4200,(R Z7741 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z5338 u90 90),Z1108,Z1108⟩,⟨Z1976,Z6080,Z1976,Z1976⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7046,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4463,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),(R Z5517 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u47 Z2207 47),Z6316,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3380,(R Z7228 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z679,Z4668,Z679,Z679⟩,⟨Z1651,Z5638,Z1651,Z1651⟩,⟨(R u57 Z2525 57),(R Z6554 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3620,Z7422,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z853 65),(R Z5043 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,(R (R Z5756 u106 106) u107 107),Z1826,Z1826⟩,⟨(R (R Z2715 u84 84) u120 120),Z6925,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3805,(R Z7593 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z7646 u28 28),(R u1 Z18 1)⟩,⟨Z917,Z5236,Z917,Z917⟩,⟨(R u68 Z1863 68),(R (R Z5792 u107 107) u117 117),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6965,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z297,(R Z4261 u90 90),Z7772,Z297⟩,⟨(R u7 Z1141 7),(R (R Z5363 u90 90) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2038 56),Z6164,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7093,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4540 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1485,(R Z5562 u117 117),Z1485,Z1485⟩,⟨Z2295,Z6386,Z2295,Z2295⟩,⟨Z3449,Z7274,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z716 7),(R Z4939 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1713,(R Z5672 u107 107),Z1713,Z1713⟩,⟨Z2608,Z6636,Z2608,Z2608⟩,⟨Z3674,Z7469,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R Z7692 u28 28),(R u1 Z43 1)⟩,⟨Z1023,Z5260,Z1023,Z1023⟩,⟨(R Z1920 u117 117),(R Z5824 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6990,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4371,Z7813,(R u71 Z325 71)⟩,⟨Z1182,(R (R Z5383 u90 90) u107 107),Z1182,Z1182⟩,⟨(R Z2079 u120 120),Z6212,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3210 126),(R Z7135 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R Z4584 u106 106),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R u63 Z1557 63),Z5596,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u47 Z2402 47),Z6452,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3524,Z7302,Z3524,Z3524⟩⟩,⟨⟨(R Z779 u12 12),Z4985,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1759 u106 106),Z5700,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2648,Z6712,Z2648,Z2648⟩,⟨Z3727,Z7517,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4092,Z7723,(R u76 (R u68 Z178 68) 76)⟩,⟨Z1077,(R Z5288 u117 117),Z1077,Z1077⟩,⟨Z1955,Z6030,Z1955,Z1955⟩,⟨(R u121 Z2958 121),Z7014,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4413,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5406 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2151,Z6272,Z2151,Z2151⟩,⟨Z3327,Z7172,Z3327,Z3327⟩⟩,⟨⟨Z647,(R Z4635 u117 117),Z647,Z647⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5619 u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2500,Z6525,Z2500,Z2500⟩,⟨Z3591,Z7388,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z803 76),(R Z5023 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1797,Z5732,Z1797,Z1797⟩,⟨(R u56 Z2677 56),Z6900,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3775,(R Z7568 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z267,Z4212,(R Z7746 u28 28),Z267⟩,⟨Z1115,(R (R Z5343 u90 90) u107 107),Z1115,Z1115⟩,⟨(R u47 (R u7 Z1986 7) 47),Z6094,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨Z3071,Z7056,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R Z4480 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z5523 u107 107),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2245,Z6324,Z2245,Z2245⟩,⟨Z3386,Z7244,Z3386,Z3386⟩⟩,⟨⟨Z683,Z4688,Z683,Z683⟩,⟨Z1656,Z5645,Z1656,Z1656⟩,⟨(R u121 Z2547 121),(R Z6568 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3637,Z7442,Z3637,Z3637⟩⟩,⟨⟨Z864,(R Z5052 u117 117),Z864,Z864⟩,⟨Z1835,(R Z5763 u106 106),Z1835,Z1835⟩,⟨Z2731,Z6930,Z2731,Z2731⟩,⟨Z3823,Z7601,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z7654,(R u65 Z23 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5240,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1874,(R (R Z5798 u107 107) u117 117),Z1874,Z1874⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6972 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4271 u90 90),Z7781,(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5367 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2046 56),Z6178,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 Z3198 126),Z7103,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R Z4553 u106 106) u107 107),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1496,(R Z5568 u117 117),Z1496,Z1496⟩,⟨Z2339,(R Z6409 u28 28),Z2339,Z2339⟩,⟨Z3456,Z7283,Z3456,Z3456⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z4947 u90 90),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1729,(R (R Z5676 u107 107) u117 117),Z1729,Z1729⟩,⟨Z2613,Z6652,Z2613,Z2613⟩,⟨Z3690,Z7481,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4056,Z7697,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1044,(R (R Z5268 u106 106) u107 107),Z1044,Z1044⟩,⟨Z1924,(R Z5833 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4380,Z7823,(R u71 Z332 71)⟩,⟨(R u56 Z1191 56),(R (R Z5388 u90 90) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2083,Z6220,Z2083,Z2083⟩,⟨(R u126 Z3303 126),Z7141,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z620,(R Z4596 u107 107),Z620,Z620⟩,⟨(R u27 Z1565 27),Z5601,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6472,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3534,(R Z7322 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z784 u12 12),(R Z4993 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1763 u106 106),(R Z5712 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2661,Z6887,Z2661,Z2661⟩,⟨Z3735,(R Z7524 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,Z4100,Z7729,Z194⟩,⟨(R Z1097 u30 30),Z5296,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1963,Z6044,Z1963,Z1963⟩,⟨(R u121 Z2962 121),Z7020,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4433 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),Z5509,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),Z6294,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3335,Z7198,Z3335,Z3335⟩⟩,⟨⟨Z652,Z4644,Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5625,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u111 111),(R Z6534 u28 28),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3596,Z7404,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),Z5029,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u67 67) u107 107),Z5738,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u56 Z2683 56),Z6911,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3782,Z7582,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z271,Z4224,(R Z7752 u28 28),Z271⟩,⟨Z1121,(R Z5347 u90 90),Z1121,Z1121⟩,⟨(R u7 Z1993 7),Z6112,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3102,Z7063,Z3102,Z3102⟩⟩,⟨⟨Z440,Z4496,Z440,Z440⟩,⟨(R u76 Z1439 76),Z5534,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2253,Z6334,Z2253,Z2253⟩,⟨Z3415,(R Z7249 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z692,(R Z4715 u117 117),Z692,Z692⟩,⟨(R u1 Z1663 1),Z5655,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6586,Z2576,Z2576⟩,⟨Z3645,(R Z7446 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5199 u90 90) u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1846,(R Z5769 u106 106),Z1846,Z1846⟩,⟨(R (R Z2741 u54 54) u61 61),Z6937,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3829,Z7613,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,Z7625,(R u1 Z7 1)⟩,⟨Z897,(R Z5206 u90 90),Z897,Z897⟩,⟨(R u68 Z1854 68),(R Z5777 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u126 Z2818 126),Z6944,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z290,Z4236,(R Z7761 u28 28),Z290⟩,⟨Z1127,(R (R Z5354 u90 90) u107 107),Z1127,Z1127⟩,⟨(R u71 Z2010 71),(R Z6130 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3117,Z7073,Z3117,Z3117⟩⟩,⟨⟨(R Z461 u12 12),(R Z4519 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5549 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2267 u12 12),Z6358,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3427,(R Z7256 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z703,(R Z4928 u107 107),Z703,Z703⟩,⟨(R u65 Z1698 65),(R (R Z5663 u106 106) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2589,Z6600,Z2589,Z2589⟩,⟨Z3661,Z7456,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,Z7680,(R u65 Z32 65)⟩,⟨(R u20 Z974 20),Z5247,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1894,(R (R Z5807 u107 107) u117 117),Z1894,Z1894⟩,⟨(R u56 Z2885 56),Z6980,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4284 u90 90),Z7793,(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R (R Z5374 u90 90) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2061,(R Z6194 u28 28),Z2061,Z2061⟩,⟨(R u126 Z3203 126),(R Z7118 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4563 u106 106),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1535 126),(R Z5582 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2347 u111 111),Z6424,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3472,Z7292,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z742 71),Z4972,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1738,Z5687,Z1738,Z1738⟩,⟨(R Z2634 u59 59),Z6674,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3708,Z7497,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4079,Z7707,(R u65 Z68 65)⟩,⟨Z1060,(R Z5277 u107 107),Z1060,Z1060⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5848 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z7002,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4392,Z7832,(R u7 Z338 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5395 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u57 Z2095 57),Z6244,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,Z7148,Z3319,Z3319⟩⟩,⟨⟨Z631,(R Z4616 u107 107),Z631,Z631⟩,⟨Z1581,(R Z5610 u106 106),Z1581,Z1581⟩,⟨(R u47 Z2461 47),Z6500,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3569,Z7348,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z791 76),Z5010,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1770,(R Z5719 u107 107),Z1770,Z1770⟩,⟨Z2666,Z6892,Z2666,Z2666⟩,⟨Z3752,(R Z7530 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4116,(R Z7737 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5328 u90 90),Z1103,Z1103⟩,⟨Z1973,Z6060,Z1973,Z1973⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7032,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4453 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5514,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6308,Z2198,Z2198⟩,⟨Z3375,Z7220,Z3375,Z3375⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4660 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1639,Z5632,Z1639,Z1639⟩,⟨(R u57 Z2512 57),(R Z6549 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,Z7416,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z847 65),Z5037,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,(R (R Z5753 u106 106) u107 107),Z1821,Z1821⟩,⟨Z2700,(R Z6922 u28 28),Z2700,Z2700⟩,⟨Z3789,(R Z7590 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R Z7633 u28 28),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),Z5228,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u68 Z1859 68),(R Z5789 u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6955,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z294,Z4248,(R Z7768 u28 28),Z294⟩,⟨(R u7 Z1135 7),(R Z5358 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6152,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3121,Z7080,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z477 76),Z4527,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1475,(R Z5557 u107 107),Z1475,Z1475⟩,⟨(R u76 Z2287 76),Z6374,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3445,Z7265,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),Z4932,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R Z5667 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,Z6622,Z2602,Z2602⟩,⟨Z3668,Z7463,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R Z7688 u28 28),(R u1 Z40 1)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z5253,(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨Z1902,Z5818,Z1902,Z1902⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6985,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4299 u90 90) u117 117),Z7801,(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2074,Z6204,Z2074,Z2074⟩,⟨(R u126 Z3207 126),(R Z7128 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R (R Z4575 u106 106) u117 117),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u126 Z1546 126),Z5591,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2388 126),Z6436,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3512,Z7298,Z3512,Z3512⟩⟩,⟨⟨Z758,(R Z4982 u107 107),Z758,Z758⟩,⟨Z1751,Z5693,Z1751,Z1751⟩,⟨Z2645,Z6698,Z2645,Z2645⟩,⟨Z3715,Z7506,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4087 u107 107),Z7716,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5281 u107 107) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1951,(R Z5864 u117 117),Z1951,Z1951⟩,⟨(R u121 Z2955 121),Z7010,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4404,Z7845,(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1229 u84 84),(R Z5401 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),(R Z6256 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z7163,Z3323,Z3323⟩⟩,⟨⟨Z641,Z4628,Z641,Z641⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5615 u106 106),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2491,Z6516,Z2491,Z2491⟩,⟨Z3575,(R Z7360 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z798,(R Z5019 u106 106),Z798,Z798⟩,⟨Z1789,Z5727,Z1789,Z1789⟩,⟨(R u56 Z2672 56),Z6896,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3759,Z7562,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z247,Z4203,(R Z7742 u28 28),Z247⟩,⟨Z1110,(R Z5340 u90 90),Z1110,Z1110⟩,⟨Z1977,Z6084,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7048,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4464,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5519,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2242,Z6318,Z2242,Z2242⟩,⟨Z3382,Z7232,Z3382,Z3382⟩⟩,⟨⟨Z680,(R Z4679 u117 117),Z680,Z680⟩,⟨Z1653,(R Z5639 u117 117),Z1653,Z1653⟩,⟨(R u121 Z2535 121),(R Z6562 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,Z7437,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z854 65),Z5045,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1829,Z1829⟩,⟨(R Z2716 u84 84),Z6926,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3806,(R Z7595 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R Z7647 u28 28),(R u65 Z20 65)⟩,⟨(R u27 (R u20 Z919 20) 27),(R Z5237 u106 106),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R u68 Z1864 68),(R Z5794 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u63 Z2836 63),Z6966,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z298,(R Z4263 u90 90),Z7777,Z298⟩,⟨(R u7 Z1143 7),(R (R Z5364 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,Z6172,Z2041,Z2041⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7097 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z4545,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z1487,Z5564,Z1487,Z1487⟩,⟨(R u47 Z2306 47),Z6394,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3451,Z7276,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z719 7),(R Z4940 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R Z5673 u107 107),Z1723,Z1723⟩,⟨Z2610,Z6638,Z2610,Z2610⟩,⟨Z3675,Z7470,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R Z7693 u28 28),(R u1 Z44 1)⟩,⟨Z1024,Z5261,Z1024,Z1024⟩,⟨(R Z1921 u117 117),Z5826,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2935 57),Z6991,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4372,Z7817,(R u71 Z326 71)⟩,⟨Z1184,(R (R Z5384 u90 90) u107 107),Z1184,Z1184⟩,⟨(R Z2080 u120 120),Z6214,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 (R u47 Z3231 47) 63),(R Z7136 u28 28),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4591 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5598 u106 106),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z6456 u28 28),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3527,Z7303,Z3527,Z3527⟩⟩,⟨⟨(R Z780 u12 12),Z4986,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1760 u106 106),(R Z5703 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2649,Z6884,Z2649,Z2649⟩,⟨Z3729,Z7518,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z4093,Z7725,(R u76 (R u68 Z182 68) 76)⟩,⟨Z1079,Z5290,Z1079,Z1079⟩,⟨Z1957,Z6032,Z1957,Z1957⟩,⟨(R u121 Z2959 121),Z7016,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4415,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5408 u90 90) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2157 u46 46),Z6276,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3328,Z7173,Z3328,Z3328⟩⟩,⟨⟨Z649,(R Z4636 u117 117),Z649,Z649⟩,⟨Z1606,(R Z5620 u107 107),Z1606,Z1606⟩,⟨(R Z2501 u111 111),Z6526,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3593,Z7390,Z3593,Z3593⟩⟩,⟨⟨Z804,(R Z5024 u107 107),Z804,Z804⟩,⟨(R (R Z1813 u67 67) u107 107),Z5733,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u56 Z2678 56),Z6901,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3776,Z7572,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z268,(R Z4216 u106 106),(R Z7747 u28 28),Z268⟩,⟨Z1116,(R Z5344 u90 90),Z1116,Z1116⟩,⟨(R u7 Z1987 7),Z6100,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3092 u59 59) u64 64),(R Z7058 u28 28),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4487,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z5525,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2247,Z6328,Z2247,Z2247⟩,⟨Z3390,Z7246,Z3390,Z3390⟩⟩,⟨⟨Z686,(R Z4695 u117 117),Z686,Z686⟩,⟨Z1657,(R Z5648 u117 117),Z1657,Z1657⟩,⟨(R u121 Z2548 121),Z6576,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,Z7443,Z3641,Z3641⟩⟩,⟨⟨(R u20 Z868 20),(R Z5195 u90 90),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1843 u4 4),(R (R Z5764 u106 106) u117 117),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2735,Z6931,Z2735,Z2735⟩,⟨Z3826,Z7603,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,Z7656,(R u65 Z28 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5241,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1879,(R Z5800 u107 107),Z1879,Z1879⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6973,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4272 u90 90),Z7783,(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R Z5368 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2047 56),Z6180,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3199 126),Z7105,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4555 u106 106) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1497,Z5570,Z1497,Z1497⟩,⟨(R Z2342 u111 111),(R Z6410 u28 28),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3458,Z7285,Z3458,Z3458⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z4950 u90 90),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1734,(R Z5678 u107 107),Z1734,Z1734⟩,⟨Z2619,Z6656,Z2619,Z2619⟩,⟨Z3691,Z7482,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4060 u90 90),Z7698,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1046,(R Z5269 u106 106),Z1046,Z1046⟩,⟨Z1925,(R Z5839 u117 117),Z1925,Z1925⟩,⟨(R u57 Z2947 57),(R Z6996 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4383 u106 106),Z7825,(R u71 (R Z333 u67 67) 71)⟩,⟨(R u20 Z1193 20),(R Z5390 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2086 57),Z6226,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3306 126),Z7143,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z621,(R Z4604 u107 107),Z621,Z621⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5602,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u63 (R u47 Z2418 47) 63),Z6476,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3563,Z7327,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z785 76),Z4996,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1764 u106 106),(R (R Z5713 u106 106) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2662,Z6888,Z2662,Z2662⟩,⟨Z3737,(R Z7525 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4104,Z7732,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5301,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1965,Z6046,Z1965,Z1965⟩,⟨(R u121 Z2963 121),Z7023,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4435 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1244 57),Z5510,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2162 u46 46),Z6296,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3339,Z7200,Z3339,Z3339⟩⟩,⟨⟨Z653,Z4649,Z653,Z653⟩,⟨(R (R Z1630 u30 30) u64 64),Z5626,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2505 u111 111),(R Z6536 u28 28),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3613,Z7406,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),Z5031,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1817 u67 67) u107 107),Z5741,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6912,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3783,Z7584,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z272,Z4227,(R Z7753 u28 28),Z272⟩,⟨Z1123,(R (R Z5348 u90 90) u117 117),Z1123,Z1123⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6114,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z3105,Z7064,Z3105,Z3105⟩⟩,⟨⟨Z446,(R Z4499 u117 117),Z446,Z446⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5535,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2254,Z6336,Z2254,Z2254⟩,⟨Z3420,(R Z7250 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z699,(R Z4716 u117 117),Z699,Z699⟩,⟨(R u1 Z1666 1),Z5656,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u54 54),Z6588,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3647,(R Z7448 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z877 20),(R Z5200 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1847,(R (R Z5770 u106 106) u117 117),Z1847,Z1847⟩,⟨(R (R Z2743 u54 54) u61 61),Z6938,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3830,Z7614,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33849 ok33849)
