import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34331 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770967367708) (lf 7453250302382673575962) (lf 90117)) (node (lf 123708011454621) (lf 918828887084204072) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 1117015860944044090) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909419) (lf 13960151157) (lf 909419) (lf 909419))) (node (node (lf 106507) (lf 136347495333899) (lf 114361558679590) (lf 106507)) (node (lf 3288670245) (lf 7114244136) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 1117004865827717196) (lf 112713566560397) (lf 112713566560397)) (node (lf 140754200477880) (lf 7305586267904576503816) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3422740499) (lf 1117002668079775816) (lf 8781541996272953114686) (lf 3422740499)) (node (lf 105564995944592) (lf 1035922479409578028) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711950553) (lf 1130511267736879112) (lf 16711950553) (lf 16711950553)) (node (lf 3244315) (lf 999917873659576328) (lf 3244315) (lf 3244315))) (node (node (lf 711654513434574986) (lf 774704901304713244) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12886466742) (lf 7527136373262611120182) (lf 12886466742) (lf 12886466742)) (node (lf 1062975421309026468) (lf 1130514567479771162) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490125) (lf 6272586620770541846548) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335431) (lf 100064886702120) (lf 936839992695898144) (lf 1335431)) (node (lf 11476983971) (lf 126450682724392) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 8486421113790339317824) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040902862) (lf 1130522266879852612) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552868493) (lf 100062672109575) (lf 7305703380186586021930) (lf 112711552868493)) (node (lf 1417261) (lf 819749693805723692) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1035953265466703958) (lf 13893198023) (lf 13893198023)) (node (lf 25636552766) (lf 6493992579054663139336) (lf 25636552766) (lf 25636552766))) (node (node (lf 1286293) (lf 126450683002891) (lf 122060287901784) (lf 1286293)) (node (lf 1499191) (lf 136347495383092) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 1130507969470382092) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 999880490532110348) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638235) (lf 7379517370382741323804) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197695665) (lf 8412634131997808754742) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108012517094375590) (lf 122056529059872) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490145) (lf 7453232284685629177876) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 126453166161960) (lf 7305658340891777351716) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 5771837480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119310502109321) (lf 1026926275271098432) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056439) (lf 16846143696) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590002182) (lf 126453166161978) (lf 8781505959779352690736) (lf 81605370723245044590002182)) (node (lf 130303739125925) (lf 94565114003500) (lf 130303739125925) (lf 130303739125925)) (node (lf 941365585509941392) (lf 8486529217773582450784) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3449251) (lf 6494019600652427411464) (lf 3449251) (lf 3449251))) (node (node (lf 14563860629) (lf 136348502523994) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651925142) (lf 1035940071326974004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401323098144) (lf 1130507970007253012) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3424565) (lf 7010483400919983849484) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 9150449837458353291292) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 1026920777712959542) (lf 15235326147) (lf 15235326147)) (node (lf 991305) (lf 138001058676774) (lf 991305) (lf 991305)) (node (lf 3252619) (lf 828753600967917590) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 1035922481624170540) (lf 7969885242734605287460) (lf 319495)) (node (lf 88859811120682653817520134) (lf 109956934729768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385855918090) (lf 1117002666804461640) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147479) (lf 8781280757807751200776) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 1035933474257109003) (lf 122058945527876) (lf 3288473609)) (node (lf 3154468903) (lf 9150485875051465343020) (lf 3154468903) (lf 3154468903)) (node (lf 14094467220) (lf 138001997799494) (lf 14094467220) (lf 14094467220)) (node (lf 3244303) (lf 7453340364479616499720) (lf 3244303) (lf 3244303))) (node (node (lf 972865490509791368) (lf 126453166194790) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953559197) (lf 125351439925300) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 1130511268676403222) (lf 6913040483) (lf 6913040483)) (node (lf 3473729) (lf 999892585160196108) (lf 3473729) (lf 3473729))) (node (node (lf 53328528777233) (lf 1008892084881145884) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369543875) (lf 1026930672914726970) (lf 15369543875) (lf 15369543875)) (node (lf 1941613) (lf 138002669322282) (lf 1941613) (lf 1941613)) (node (lf 3359103) (lf 7010483408616565243930) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 155659) (lf 1026906486276390940) (lf 122058139975706) (lf 155659)) (node (lf 1335331) (lf 1026915279751708712) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1117019159478976570) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927759) (lf 138004682702958) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155211) (lf 864791188308672523) (lf 7305766428382346068006) (lf 1155211)) (node (lf 58827831877675) (lf 126450683035688) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 9150593979034708475980) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 893021) (lf 8781325793804024987656) (lf 893021) (lf 893021))) (node (node (lf 12013707411) (lf 1008918473160097803) (lf 999917877283455038) (lf 12013707411)) (node (lf 12886352016) (lf 900819985864507444) (lf 12886352016) (lf 12886352016)) (node (lf 2040025) (lf 122054918447112) (lf 2040025) (lf 2040025)) (node (lf 3178785) (lf 5903624713299868942348) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 819740897712701468) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8412580088802280210486) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 138003608715290) (lf 7449927719) (lf 7449927719)) (node (lf 3178841) (lf 936833394820726804) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597579) (lf 105557411561483) (lf 7305703374689027883040) (lf 1597579)) (node (lf 15235113123) (lf 864791188308672552) (lf 15235113123) (lf 15235113123)) (node (lf 5973286981) (lf 1008911876090413120) (lf 5973286981) (lf 5973286981)) (node (lf 202317522370608) (lf 138002669551686) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 6346382602072256233604) (lf 1116992772206690358) (lf 122058140106794) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 1026915279751774252) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 1117019159478976598) (lf 16040714439) (lf 16040714439)) (node (lf 141303889002688) (lf 7969732104954111623176) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 47832446984211) (lf 136348502523990) (lf 47832446984211) (lf 47832446984211)) (node (lf 65425170161687) (lf 105560230330420) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510321741) (lf 114358605488140) (lf 6510321741) (lf 6510321741)) (node (lf 3375405) (lf 6125012663782550487052) (lf 3375405) (lf 3375405))) (node (node (lf 103914386137229) (lf 8412535038512355262492) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 100061598629942) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121016421) (lf 1130496975964553252) (lf 8121016421) (lf 8121016421)) (node (lf 3359083) (lf 999907978860085268) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000343173) (lf 94561490010123) (lf 828759099465662500) (lf 10000343173)) (node (lf 94569074278532) (lf 126450682773544) (lf 94569074278532) (lf 94569074278532)) (node (lf 972888033719779464) (lf 1116998268758081600) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056419) (lf 1130534362850115672) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 9329000506) (lf 972891880533196848) (lf 1695889)) (node (lf 130304007577765) (lf 864785692495446060) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 1117015860944126048) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 999892584891760648) (lf 3211529) (lf 3211529))) (node (node (lf 14563860617) (lf 1035951068658057312) (lf 14563860617) (lf 14563860617)) (node (lf 12953526455) (lf 125351037157428) (lf 12953526455) (lf 12953526455)) (node (lf 123710025179345) (lf 114359142359060) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 6493992581253686394892) (lf 3424567) (lf 3424567))) (node (node (lf 14966595743) (lf 8412616103305648078876) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 1116992771199942710) (lf 14161633475) (lf 14161633475)) (node (lf 13282196221107966115880) (lf 1130514568285077542) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3449251) (lf 855785094336987158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 100064886702132) (lf 936842192121839654) (lf 1368199)) (node (lf 100066766635142) (lf 1035937872303685672) (lf 100066766635142) (lf 100066766635142)) (node (lf 927853687049044106) (lf 1026930673317609544) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974903) (lf 6124985639985762959368) (lf 974903) (lf 974903))) (node (node (lf 11879456909) (lf 105562445267008) (lf 1071965575314260038) (lf 11879456909)) (node (lf 7449468967) (lf 918828889097732140) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 138004682154094) (lf 47834326425623) (lf 47834326425623)) (node (lf 3424531) (lf 7305793433487435923464) (lf 3424531) (lf 3424531))) (node (node (lf 972878685320413320) (lf 136347495776267) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 35738356244527) (lf 136347495776308) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789603) (lf 138003608682518) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 7453340366678639755276) (lf 3178821) (lf 3178821))) (node (node (lf 10625756967207516225564) (lf 1116978477548650524) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13490495621) (lf 112156226453562) (lf 13490495621) (lf 13490495621)) (node (lf 7315742765) (lf 1130507971886301232) (lf 7315742765) (lf 7315742765)) (node (lf 3473791) (lf 6272631660065350516762) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235967004) (lf 936859783502839834) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 100059182432296) (lf 3422871587) (lf 3422871587)) (node (lf 927851487757353094) (lf 900825484630753344) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076833871) (lf 138002669486142) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1155085) (lf 100064618528822) (lf 7969885243834116915238) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1035951066443415592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1035940071595622476) (lf 1695823) (lf 1695823)) (node (lf 2056381) (lf 7010456377123196321800) (lf 2056381) (lf 2056381))) (node (node (lf 14161207443) (lf 1035940073810214988) (lf 972891881875374148) (lf 14161207443)) (node (lf 3959873587) (lf 1035927976698888244) (lf 3959873587) (lf 3959873587)) (node (lf 16711885001) (lf 1130485979237498892) (lf 16711885001) (lf 16711885001)) (node (lf 3178789) (lf 6493920523659648335884) (lf 3178789) (lf 3178789))) (node (node (lf 18143888187405) (lf 918820090991247388) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 7527172402059630149686) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 65428391780391) (lf 1130496975696117792) (lf 65428391780391) (lf 65428391780391)) (node (lf 3391835) (lf 7305631310497920057364) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 9060401192) (lf 972878685319921696) (lf 7158066364012550996100)) (node (lf 55528088969251) (lf 100061598367784) (lf 55528088969251) (lf 55528088969251)) (node (lf 114912455614661) (lf 1008911876090445888) (lf 114912455614661) (lf 114912455614661)) (node (lf 958515) (lf 1130534361642156102) (lf 958515) (lf 958515))) (node (node (lf 7527046286980775231620) (lf 105562444922938) (lf 7969885246033140170794) (lf 7527046286980775231620)) (node (lf 11068532859376786292772) (lf 819749696221659180) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085573325) (lf 123152416637018) (lf 123709085573325) (lf 123709085573325)) (node (lf 3219847) (lf 828753600028393480) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546408279781031942) (lf 123154631229530) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 109957203165236) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269275294) (lf 1130534357749841932) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522861) (lf 7010456379322219577356) (lf 3522861) (lf 3522861))) (node (node (lf 846763051944411276) (lf 900805692213379100) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1597507) (lf 1008906378532306998) (lf 1597507) (lf 1597507)) (node (lf 843849) (lf 1130507971080994852) (lf 843849) (lf 843849)) (node (lf 3539307) (lf 828747003898052630) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074117765) (lf 94567328596012) (lf 7453277329477995986980) (lf 11074117765)) (node (lf 1026915284114751620) (lf 105558888153128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033081294923) (lf 8486421118188385828936) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859763) (lf 6051162634893771505672) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 900825487650652224) (lf 891817192172601406) (lf 1695879)) (node (lf 8707655931444491223180) (lf 864785693569187884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 137998105485324) (lf 1728707) (lf 1728707)) (node (lf 3326217) (lf 936845488643506184) (lf 3326217) (lf 3326217))) (node (node (lf 14563942549) (lf 1117015861950873696) (lf 14563942549) (lf 14563942549)) (node (lf 136352328261814) (lf 123151745499188) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345490593) (lf 1130488178931875862) (lf 141302345490593) (lf 141302345490593)) (node (lf 3506491) (lf 6272640659568023879692) (lf 3506491) (lf 3506491))) (node (node (lf 12819095703) (lf 8412634117704157593628) (lf 12819095703) (lf 12819095703)) (node (lf 11953832472922519257092) (lf 105559156588602) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61030076801099) (lf 138003608813606) (lf 61030076801099) (lf 61030076801099)) (node (lf 3219847) (lf 936857584211116054) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061023700435124228) (lf 105562444922932) (lf 7305703377987562766374) (lf 9740061023700435124228)) (node (lf 1035927981061849222) (lf 112156226453544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 1117002666804592712) (lf 1679437) (lf 1679437)) (node (lf 16712130791) (lf 936830095480487944) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940553) (lf 109960223178824) (lf 130855843856494) (lf 14026940553)) (node (lf 35737416622121) (lf 1035922479141044268) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348809) (lf 1130488177992351752) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162391) (lf 7969885227341442498568) (lf 3162391) (lf 3162391))) (node (node (lf 50029725442067) (lf 819740897712603164) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592287) (lf 100061329965110) (lf 4362592287) (lf 4362592287)) (node (lf 6778806309) (lf 1130494776270176282) (lf 6778806309) (lf 6778806309)) (node (lf 3211591) (lf 936859782563315724) (lf 3211591) (lf 3211591))) (node (node (lf 106113677910173) (lf 9150611967044938924060) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311429) (lf 7114244154) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693645) (lf 138002669371440) (lf 7315693645) (lf 7315693645)) (node (lf 136348770959367) (lf 6272640667264605274138) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 1335429) (lf 94560953106443) (lf 6272640670563140157472) (lf 1335429)) (node (lf 11208532131) (lf 5771788328) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 900825485704495168) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958118) (lf 1071961172771455038) (lf 1958118) (lf 1958118))) (node (node (lf 81000833945388945089052676) (lf 100064886997046) (lf 999917875672842278) (lf 81000833945388945089052676)) (node (lf 94569476931722) (lf 1117018059967332392) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448523) (lf 126450683035734) (lf 14027448523) (lf 14027448523)) (node (lf 140754267504828) (lf 6125039683181291503624) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1243008891726479364) (lf 9060434006) (lf 999917877820325958) (lf 1243008891726479364)) (node (lf 12282388627) (lf 6040272948) (lf 12282388627) (lf 12282388627)) (node (lf 1558296054712647754) (lf 1130494775330652172) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3227943) (lf 7305577262904345001996) (lf 3227943) (lf 3227943))) (node (node (lf 10478164980977407000588) (lf 85769020932124) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691389089) (lf 8486403093894271664182) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805189808295) (lf 1130511269347491872) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539291) (lf 6272640663966070390804) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483101701) (lf 125353386082344) (lf 999907979665391648) (lf 2483101701)) (node (lf 29139809902597) (lf 100062672109608) (lf 29139809902597) (lf 29139809902597)) (node (lf 114912455614601) (lf 1116998268757950528) (lf 114912455614601) (lf 114912455614601)) (node (lf 811091) (lf 1130534361910591562) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 6040272907) (lf 122058140155952) (lf 647185)) (node (lf 103915728511147) (lf 9150404810258172526636) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085556881) (lf 1117018059967332442) (lf 123709085556881) (lf 123709085556881)) (node (lf 3285391) (lf 936839991085285384) (lf 3285391) (lf 3285391))) (node (node (lf 819742003734659206) (lf 126453166162010) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 109958276907060) (lf 105015642742935) (lf 105015642742935)) (node (lf 14966964382) (lf 1130493676355878932) (lf 14966964382) (lf 14966964382)) (node (lf 3260721) (lf 999883789067042828) (lf 3260721) (lf 3260721))) (node (node (lf 2214846487) (lf 1116978477548388380) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 1116992771199811638) (lf 6644359235) (lf 6644359235)) (node (lf 991333) (lf 138003608797220) (lf 991333) (lf 991333)) (node (lf 3482023) (lf 6125057705276382412822) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 94564040146955) (lf 114361558663204) (lf 13221798021)) (node (lf 30239724199971) (lf 1035933474257109032) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979639883) (lf 109958277021768) (lf 58829979639883) (lf 58829979639883)) (node (lf 958565) (lf 7010393326728413020168) (lf 958565) (lf 958565))) (node (node (lf 1140957193) (lf 105559156588555) (lf 122058542874686) (lf 1140957193)) (node (lf 3288719403) (lf 900814489514475564) (lf 3288719403) (lf 3288719403)) (node (lf 14564237461) (lf 137999716098084) (lf 14564237461) (lf 14564237461)) (node (lf 3260685) (lf 891813890416492552) (lf 3260685) (lf 3260685))) (node (node (lf 14563942537) (lf 125353654567012) (lf 14563942537) (lf 14563942537)) (node (lf 1414164371814629402) (lf 1026943867054456884) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1013431976446263456) (lf 1130496975025029142) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 6494019602851450667020) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 85767947468828) (lf 1318945) (lf 1318945)) (node (lf 13490495683) (lf 105560230330426) (lf 13490495683) (lf 13490495683)) (node (lf 13355938164705535475786) (lf 1130507971483648042) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3441021) (lf 122059750555670) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740205152083120300038) (lf 9328869428) (lf 855785095410728998) (lf 9740205152083120300038)) (node (lf 26940786663433) (lf 1117004865827602472) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939107644646129676) (lf 1008918473160212556) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1693419988264583256) (lf 6051207670890045292552) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1204243) (lf 1035937872303685643) (lf 936856487383826494) (lf 1204243)) (node (lf 4362477613) (lf 9150593961442522431532) (lf 4362477613) (lf 4362477613)) (node (lf 1549291054346977352) (lf 1130496974085505032) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3293463) (lf 999910177078067208) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 1008892084880736284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341791) (lf 1035927976698921014) (lf 4228341791) (lf 4228341791)) (node (lf 130307497435301) (lf 138001058578458) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 122059750473740) (lf 3195211) (lf 3195211))) (node (node (lf 10805813393) (lf 819749693805658152) (lf 10805813393) (lf 10805813393)) (node (lf 47833655337027) (lf 136347495645242) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906676909) (lf 1130534360165761072) (lf 15906676909) (lf 15906676909)) (node (lf 819740903416971292) (lf 999890387076431898) (lf 819740903416971292) (lf 819740903416971292)))))) (node (node (node (node (node (lf 155653) (lf 85767678558219) (lf 936842191316533274) (lf 155653)) (node (lf 15100813457) (lf 94563771711528) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 125351439925306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960527) (lf 16846028984) (lf 7449960527) (lf 7449960527))) (node (node (lf 221195) (lf 136348770959412) (lf 972878685722574886) (lf 221195)) (node (lf 2751766537) (lf 136347495612456) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323589) (lf 8412724216084984234060) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153058410315055288) (lf 936831194992132104) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 82814444134824463330082835) (lf 112159246434380) (lf 8781560010671462629438) (lf 82814444134824463330082835)) (node (lf 12886352044) (lf 9150620983040286703660) (lf 12886352044) (lf 12886352044)) (node (lf 1843417) (lf 1130512367248523272) (lf 1843417) (lf 1843417)) (node (lf 3277083) (lf 1071978766232567816) (lf 3277083) (lf 3277083))) (node (node (lf 86871888846986) (lf 7084324429206577840156) (lf 86871888846986) (lf 86871888846986)) (node (lf 12886466718) (lf 864791189785149494) (lf 12886466718) (lf 12886466718)) (node (lf 129757741613220) (lf 114359545012250) (lf 129757741613220) (lf 129757741613220)) (node (lf 3359063) (lf 828747003763834900) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597575) (lf 3892641803) (lf 999890387479085088) (lf 1597575)) (node (lf 12013854883) (lf 7113965608) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 918839884214009920) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 138003609059396) (lf 909421) (lf 909421))) (node (node (lf 95118293049477) (lf 100064618692662) (lf 7453277332776530870314) (lf 95118293049477)) (node (lf 26941055131685) (lf 864785690750517292) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 125351439925334) (lf 14966972619) (lf 14966972619)) (node (lf 17249018081) (lf 828752500516749320) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220741) (lf 126453166162006) (lf 1220741) (lf 1220741)) (node (lf 34638307680279) (lf 900825483422728244) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321755) (lf 1130511268005314572) (lf 6510321755) (lf 6510321755)) (node (lf 3244331) (lf 8781316788803793485836) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 7527091322972686172188) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197630113) (lf 8486421108292781178934) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720617126) (lf 138003608764448) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3514795) (lf 999890386673778708) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 9329000488) (lf 7969741127546529169444) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 6040272936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013001) (lf 9150611986836148224064) (lf 119311039013001) (lf 119311039013001)) (node (lf 2023651) (lf 130855843307630) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 7114014727) (lf 936857585955946544) (lf 1187979)) (node (lf 130303739125901) (lf 1116987273641410604) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322190992) (lf 1026943867457142880) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3482023) (lf 7010528434717234380808) (lf 3482023) (lf 3482023))) (node (node (lf 10805764233) (lf 136347495645195) (lf 10805764233) (lf 10805764233)) (node (lf 9076626847213796245654) (lf 112157300195380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556802080) (lf 1130511268542185492) (lf 193520556802080) (lf 193520556802080)) (node (lf 3473717) (lf 7305631306099873546252) (lf 3473717) (lf 3473717))) (node (node (lf 10805829787) (lf 7527172387765978988572) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 9150611981338590085174) (lf 13624729795) (lf 13624729795)) (node (lf 991273) (lf 1130507971215212582) (lf 991273) (lf 991273)) (node (lf 3375481) (lf 999890386807996438) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 94567328989228) (lf 122059750670372) (lf 581639)) (node (lf 88859811120685952419553286) (lf 109957203165224) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 8412724213885960978504) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 5534689829625983565832) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 1035933476740448320) (lf 114362498351174) (lf 3288604689)) (node (lf 4228243499) (lf 8265060173910305767468) (lf 4228243499) (lf 4228243499)) (node (lf 14497120404) (lf 138002266234954) (lf 14497120404) (lf 14497120404)) (node (lf 3260687) (lf 936853185225015304) (lf 3260687) (lf 3260687))) (node (node (lf 972878685320429716) (lf 1117019159478976523) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12684992669) (lf 1117018059967332404) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 1130512368188047382) (lf 7181475939) (lf 7181475939)) (node (lf 3506497) (lf 7010555458514021908492) (lf 3506497) (lf 3506497))) (node (node (lf 53330676293661) (lf 1026906483659063324) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758963909) (lf 1035937872303685690) (lf 13758963909) (lf 13758963909)) (node (lf 893035) (lf 138003608846378) (lf 893035) (lf 893035)) (node (lf 3383707) (lf 7305631313796454940698) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 1035913683047514123) (lf 8781505947684724785178) (lf 286739)) (node (lf 2617548835) (lf 1035922479140667432) (lf 2617548835) (lf 2617548835)) (node (lf 113812943986883) (lf 136347495776314) (lf 113812943986883) (lf 113812943986883)) (node (lf 909391) (lf 1130511271360757822) (lf 909391) (lf 909391))) (node (node (lf 1269899) (lf 864791193341919286) (lf 999903582021468198) (lf 1269899)) (node (lf 58827831894059) (lf 7114276904) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062963875027697804) (lf 8486529206778466173004) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 208914994790492) (lf 6051225685288554807304) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 14161191059) (lf 1008918476045942860) (lf 1071978769856446526) (lf 14161191059)) (node (lf 3691421747) (lf 918834384642424884) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930377) (lf 138003608567816) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211553) (lf 6051198665889813790732) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 85765799706652) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 8486367065097252634678) (lf 35738356162593) (lf 35738356162593)) (node (lf 6912794663) (lf 1130534358689366042) (lf 6912794663) (lf 6912794663)) (node (lf 3277145) (lf 6272613642368306118676) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335443) (lf 105562444922920) (lf 936845490254118944) (lf 1335443)) (node (lf 8338730055520019054755) (lf 900819985864507432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 1026926274868330560) (lf 48933166948361) (lf 48933166948361)) (node (lf 974965) (lf 1130522267014070342) (lf 974965) (lf 974965))) (node (node (lf 7526974222789667537028) (lf 1116992772475125814) (lf 999903582289903658) (lf 7526974222789667537028)) (node (lf 59926403964965) (lf 1116987273641361452) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040845519) (lf 136347495776342) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 999889286356828168) (lf 3162371) (lf 3162371))) (node (node (lf 10256632915856606773254) (lf 136347495612427) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578662) (lf 1116998268757737524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321693) (lf 138002669076492) (lf 6510321693) (lf 6510321693)) (node (lf 3391789) (lf 6272586616372495335436) (lf 3391789) (lf 3391789))) (node (node (lf 720662262378037388) (lf 8486322014807327686684) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933595480224) (lf 1026920777310191670) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913040457) (lf 792723702222815268) (lf 6913040457) (lf 6913040457)) (node (lf 3391851) (lf 122059750539284) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074084997) (lf 819749693805658123) (lf 7010555471708161441828) (lf 11074084997)) (node (lf 125355869642914) (lf 7114014760) (lf 125355869642914) (lf 125355869642914)) (node (lf 972891882211819656) (lf 918844281186779208) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2056403) (lf 130856782831726) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 136348502523962) (lf 122059750768688) (lf 1302667)) (node (lf 130304007577741) (lf 8265006130714777223212) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 9150621013826612281444) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 828759097586614280) (lf 3227913) (lf 3227913))) (node (node (lf 14564139159) (lf 1035951066443415563) (lf 14564139159) (lf 14564139159)) (node (lf 136902151184567) (lf 126450683002932) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025179297) (lf 138002669142036) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359035) (lf 7010501415318493364236) (lf 3359035) (lf 3359035))) (node (node (lf 10671579287) (lf 9150485866255372320796) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 900825483422728250) (lf 15235375299) (lf 15235375299)) (node (lf 61030211084363) (lf 114360350318630) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506553) (lf 972878684648833046) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1630343) (lf 9060171828) (lf 999892586905026598) (lf 1630343)) (node (lf 126455045701766) (lf 109958276907048) (lf 126455045701766) (lf 126455045701766)) (node (lf 113263389532298) (lf 9150611991234194735176) (lf 113263389532298) (lf 113263389532298)) (node (lf 7986798679) (lf 6493920521460625080328) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 1116998269764829248) (lf 122059348181066) (lf 14026940557)) (node (lf 7449600047) (lf 9150503889449974857772) (lf 7449600047) (lf 7449600047)) (node (lf 12618104419557713788950) (lf 1130480481410842632) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3178773) (lf 936856483759947784) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 136348770959466) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 864791188308705334) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007363) (lf 1130534358420930582) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 8781505939988143390732) (lf 3195205) (lf 3195205))) (node (node (lf 87046201075363972919820304) (lf 8412724189696705167388) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907571875973) (lf 1026932871938015290) (lf 125907571875973) (lf 125907571875973)) (node (lf 893029) (lf 1130512369932877872) (lf 893029) (lf 893029)) (node (lf 3506559) (lf 6493992588950267789338) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 1116978478555529244) (lf 122059750588442) (lf 1106053)) (node (lf 6644097059) (lf 105557411659816) (lf 6644097059) (lf 6644097059)) (node (lf 8486430125394151096454) (lf 8265042170506912530496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960527) (lf 1130522266477199422) (lf 7449960527) (lf 7449960527))) (node (node (lf 42333143932933) (lf 100061329932299) (lf 999907980068044838) (lf 42333143932933)) (node (lf 90068884532267570048622602) (lf 1117015860944044072) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 9150621000632472748108) (lf 5302214727) (lf 5302214727)) (node (lf 2105581) (lf 7305604282303086018568) (lf 2105581) (lf 2105581))) (node (node (lf 14161240211) (lf 112157300195339) (lf 936859786455629894) (lf 14161240211)) (node (lf 3959840803) (lf 100062672109620) (lf 3959840803) (lf 3959840803)) (node (lf 51133398278219) (lf 1130488178260787212) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195173) (lf 828743704692031500) (lf 3195173) (lf 3195173))) (node (node (lf 51129505521685) (lf 85767947190300) (lf 51129505521685) (lf 51129505521685)) (node (lf 175926222913568) (lf 900819986804178998) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 1130500274231050272) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 936836693355659284) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 5771689995) (lf 7305793446681575456800) (lf 1089541)) (node (lf 55528894275619) (lf 1008906378532012072) (lf 55528894275619) (lf 55528894275619)) (node (lf 119310502125765) (lf 1026926274868363328) (lf 119310502125765) (lf 119310502125765)) (node (lf 974947) (lf 138002669584458) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 109955995090955) (lf 891813893100847152) (lf 139275)) (node (lf 11068532859376786292748) (lf 8412535047308448284716) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123709085573321) (lf 1117015860944044122) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227907) (lf 7010510420318724866056) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 125353654517850) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 1008916274136809524) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034212510) (lf 1130485979774369812) (lf 15034212510) (lf 15034212510)) (node (lf 3178801) (lf 7305604284502109274124) (lf 3178801) (lf 3178801))) (node (node (lf 846764701413179532) (lf 918820090991296540) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4765294659) (lf 1026920777310224438) (lf 4765294659) (lf 4765294659)) (node (lf 843817) (lf 1130512369127571492) (lf 843817) (lf 843817)) (node (lf 3285391) (lf 936833394954944534) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 936845490522554404) (lf 13221601413)) (node (lf 125355869642884) (lf 105559156588584) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829174317131) (lf 9150503904843137646664) (lf 58829174317131) (lf 58829174317131)) (node (lf 1728691) (lf 6124949611188743929864) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 105562176667712) (lf 909831590682116158) (lf 1695903)) (node (lf 8707709976289488486540) (lf 9150449846254446313516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728659) (lf 137998776573974) (lf 1728659) (lf 1728659)) (node (lf 3178765) (lf 7969786148149640167432) (lf 3178765) (lf 3178765))) (node (node (lf 12416360585) (lf 1117015860944044043) (lf 12416360585) (lf 12416360585)) (node (lf 34638576115739) (lf 125351037190196) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709622460577) (lf 1130491477466808342) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522875) (lf 828753600296828940) (lf 3522875) (lf 3522875))) (node (node (lf 14966579351) (lf 8486421093999130017820) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 1008911876090232890) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076801067) (lf 1130534359494672422) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375485) (lf 7969885235038023893014) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9740205138888510980100) (lf 109960223064116) (lf 936845490656772134) (lf 9740205138888510980100)) (node (lf 26940786663461) (lf 1008918473160097832) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 1026932871938097228) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 7969660047360073564168) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879587985) (lf 109960223211592) (lf 122060287705176) (lf 11879587985)) (node (lf 4362477615) (lf 1116987273641672748) (lf 4362477615) (lf 4362477615)) (node (lf 66526963769431) (lf 1130491476527284232) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 999907978054778888) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 900805692213231644) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 100061598400566) (lf 34638576148527) (lf 34638576148527)) (node (lf 7315693605) (lf 765696606900404250) (lf 7315693605) (lf 7315693605)) (node (lf 3227975) (lf 999910177346502668) (lf 3227975) (lf 3227975))) (node (node (lf 123705863954589) (lf 1035913683316555804) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369543813) (lf 136347495612474) (lf 15369543813) (lf 15369543813)) (node (lf 7315693613) (lf 122057602801712) (lf 7315693613) (lf 7315693613)) (node (lf 85771235426332) (lf 828753601236353050) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 1597573) (lf 94567328481320) (lf 828753601639006240) (lf 1597573)) (node (lf 11476967587) (lf 6040223784) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 9150485886046581620800) (lf 1646665) (lf 1646665)) (node (lf 16040902862) (lf 1130534361105285182) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000834017446539126980612) (lf 1008906381418037302) (lf 8781623047872106397734) (lf 81000834017446539126980612)) (node (lf 11544125578) (lf 126450951569448) (lf 11544125578) (lf 11544125578)) (node (lf 14027448519) (lf 136347495645270) (lf 14027448519) (lf 14027448519)) (node (lf 7986864191) (lf 936836692550352904) (lf 7986864191) (lf 7986864191))) (node (node (lf 10182836931262867980292) (lf 123154362794070) (lf 8781623065464292442182) (lf 10182836931262867980292)) (node (lf 1387172460461703204) (lf 123151745237044) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558296054712647706) (lf 1130496974353940492) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3260711) (lf 7453151215494289850380) (lf 3260711) (lf 3260711))) (node (node (lf 10478164982626875768844) (lf 1116978477548339228) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691323553) (lf 900819988146356278) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846534) (lf 1130512368859136032) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3318163) (lf 6494001592850987663380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 125353654517800) (lf 999917875270189088) (lf 4630585349)) (node (lf 55528894308389) (lf 1116992771199516712) (lf 55528894308389) (lf 55528894308389)) (node (lf 119310502125705) (lf 8486511185782886891584) (lf 119310502125705) (lf 119310502125705)) (node (lf 811059) (lf 118761215402072) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 9328869434) (lf 7453340386469849055280) (lf 253963)) (node (lf 97318390292621) (lf 864785690750566444) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085524113) (lf 126450951569498) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293443) (lf 7969741112153366380552) (lf 3293443) (lf 3293443))) (node (node (lf 10805764245) (lf 7114276875) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322647) (lf 1117002666804314164) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 8781343810401557757964) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 7379562406379015110684) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 8412724203990356328502) (lf 13356277955) (lf 13356277955)) (node (lf 827465) (lf 1130534359360454692) (lf 827465) (lf 827465)) (node (lf 3359091) (lf 6493992586751244533782) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1105927) (lf 94567328858156) (lf 122058140057636) (lf 1105927)) (node (lf 56628540203047) (lf 105560230330408) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979607107) (lf 1117002666804428872) (lf 58829979607107) (lf 58829979607107)) (node (lf 958517) (lf 7453115184498247565320) (lf 958517) (lf 958517))) (node (node (lf 2214731789) (lf 105562445135936) (lf 1071961177267748926) (lf 2214731789)) (node (lf 3288719399) (lf 8412616112101741101100) (lf 3288719399) (lf 3288719399)) (node (lf 14497235140) (lf 138000118751274) (lf 14497235140) (lf 14497235140)) (node (lf 3293453) (lf 114361558433800) (lf 3293453) (lf 3293453))) (node (node (lf 14564139169) (lf 1117018060974129252) (lf 14564139169) (lf 14564139169)) (node (lf 1414164371814563866) (lf 123152416636980) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1153045214564909216) (lf 1130500273559961622) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375425) (lf 828755799320117260) (lf 3375425) (lf 3375425))) (node (node (lf 35736342749213) (lf 1026906483659030556) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907571876035) (lf 1116998268757737530) (lf 125907571876035) (lf 125907571876035)) (node (lf 13355938164705535475754) (lf 1130511270018580522) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3473789) (lf 999917874599100438) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13490069641) (lf 126452897726516) (lf 882806693175001126) (lf 13490069641)) (node (lf 3288670247) (lf 6040502312) (lf 3288670247) (lf 3288670247)) (node (lf 12249124504285601103884) (lf 1026932871938129996) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 141303956299961) (lf 6124994647185017716744) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1543675923) (lf 1035937874786959432) (lf 936857586895470654) (lf 1543675923)) (node (lf 4362477609) (lf 8486529189186280128556) (lf 4362477609) (lf 4362477609)) (node (lf 1549304248486510664) (lf 1130500272620437512) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326231) (lf 972891877848842248) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897477251082) (lf 1026906483658653724) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 100062672142390) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 129757741859012) (lf 1130507970409906202) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342667) (lf 999917873928011788) (lf 3342667) (lf 3342667))) (node (node (lf 12953329821) (lf 94561892663336) (lf 12953329821) (lf 12953329821)) (node (lf 47834058006599) (lf 1026943867054456890) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906480301) (lf 138001461477438) (lf 15906480301) (lf 15906480301)) (node (lf 900805696441352220) (lf 6494019610548032061466) (lf 900805696441352220) (lf 900805696441352220)))))) (node (node (node (node (node (lf 286725) (lf 85767946993675) (lf 8781415875692177211418) (lf 286725)) (node (lf 15101075617) (lf 94564040146984) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821732469624815622) (lf 1117018059967332410) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960495) (lf 138003206307928) (lf 7449960495) (lf 7449960495))) (node (node (lf 352267) (lf 100059450884107) (lf 122058140074022) (lf 352267)) (node (lf 3288670217) (lf 123151745499176) (lf 3288670217) (lf 3288670217)) (node (lf 114912724033677) (lf 8486511192379956658252) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905708208312) (lf 7969669054559328321544) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10134659219) (lf 112156226453515) (lf 972891881472720958) (lf 10134659219)) (node (lf 11879678096) (lf 1116987273641803820) (lf 11879678096) (lf 11879678096)) (node (lf 16711885001) (lf 1130514566271811592) (lf 16711885001) (lf 16711885001)) (node (lf 3490077) (lf 5534689831825006821388) (lf 3490077) (lf 3490077))) (node (node (lf 85772310036618) (lf 8412490002516081475612) (lf 85772310036618) (lf 85772310036618)) (node (lf 105565935550622) (lf 864791190053584950) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892455) (lf 138002669191194) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 7010456383720266088468) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1204363) (lf 9328607272) (lf 7453250305681208459296) (lf 1204363)) (node (lf 15235080355) (lf 136347495333928) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 9150503900445091135552) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976881) (lf 1130534361507938372) (lf 7449976881) (lf 7449976881))) (node (node (lf 112711552835717) (lf 100062672109579) (lf 855785095679164458) (lf 112711552835717)) (node (lf 26941055131661) (lf 900814488306352172) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1117018059967332438) (lf 16040714443) (lf 16040714443)) (node (lf 17249018049) (lf 7305649318299359805448) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537312389) (lf 7114244107) (lf 10537312389) (lf 10537312389)) (node (lf 30239992635415) (lf 1026926274868150324) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869901) (lf 1130512367516958732) (lf 6241869901) (lf 6241869901)) (node (lf 3260715) (lf 936831195260567564) (lf 3260715) (lf 3260715))) (node (node (lf 88521223348365) (lf 819740900128636956) (lf 88521223348365) (lf 88521223348365)) (node (lf 7121298999747529801888) (lf 918834386655871030) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870067985174806694) (lf 1130534359092019232) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 7453250299084138692628) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 136348502523944) (lf 6494019616045590200356) (lf 4630814725)) (node (lf 125905692565667) (lf 123151745237032) (lf 125905692565667) (lf 125905692565667)) (node (lf 972891882211819716) (lf 1035933474525855808) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2023635) (lf 138004682899566) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 9060565050) (lf 7969885249331675054128) (lf 1187975)) (node (lf 103915728511141) (lf 7379562415175108132908) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322158224) (lf 9150612004428334268512) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3383707) (lf 7305676339897124077576) (lf 3383707) (lf 3383707))) (node (node (lf 12416458903) (lf 136348770959450) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651826838) (lf 1117004865827602484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556769312) (lf 1130512368053829652) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522869) (lf 7453205258689818394636) (lf 3522869) (lf 3522869))) (node (node (lf 10805829783) (lf 900805693421453340) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 1035927976967716918) (lf 14161600707) (lf 14161600707)) (node (lf 598057) (lf 1130511269750145062) (lf 598057) (lf 598057)) (node (lf 3408249) (lf 936845489583030294) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 6494019617145101828134) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 1008916274136809512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 9150593976835685220424) (lf 113813212455107) (lf 113813212455107)) (node (lf 974951) (lf 5903624711100845686792) (lf 974951) (lf 974951))) (node (node (lf 9731940489) (lf 105560230330375) (lf 972886383511928902) (lf 9731940489)) (node (lf 7449468971) (lf 8412634126500250615852) (lf 7449468971) (lf 7449468971)) (node (lf 48934106587207) (lf 16846028917) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293455) (lf 999903580008202248) (lf 3293455) (lf 3293455))) (node (node (lf 972878684649324680) (lf 1117019160754192486) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564735) (lf 126450951569460) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 1130514567211335702) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 7453277316283856453644) (lf 3522881) (lf 3522881))) (node (node (lf 10625612834976808796176) (lf 1035913683048022044) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907840344261) (lf 109958276907066) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742821) (lf 1130534359763107882) (lf 7315742821) (lf 7315742821)) (node (lf 3408255) (lf 936836693758312474) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548883) (lf 1035913685531148316) (lf 936857584479551514) (lf 548883)) (node (lf 2885984291) (lf 94565113888808) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 7527172407557188288576) (lf 127007486189767) (lf 127007486189767)) (node (lf 909359) (lf 1130512370872401982) (lf 909359) (lf 909359))) (node (node (lf 1400971) (lf 900819990092513334) (lf 8781505954281794551846) (lf 1400971)) (node (lf 58827831861283) (lf 136347495645224) (lf 58827831861283) (lf 58827831861283)) (node (lf 1062962225558880396) (lf 1026932872340865100) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105595) (lf 6125012661583527231496) (lf 2105595) (lf 2105595))) (node (node (lf 10403111059) (lf 1026932874555457612) (lf 936857587298123844) (lf 10403111059)) (node (lf 3959857203) (lf 100061598367796) (lf 3959857203) (lf 3959857203)) (node (lf 15101272265) (lf 1130534357481406472) (lf 15101272265) (lf 15101272265)) (node (lf 3244321) (lf 6124985642184786214924) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 864776894657495068) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 864791191127326774) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365639) (lf 1130493677161185312) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342681) (lf 828750302298767380) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597587) (lf 109960223064104) (lf 882806692772347936) (lf 1597587)) (node (lf 1351717) (lf 918834384642424872) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 1035933474257289280) (lf 4899512329) (lf 4899512329)) (node (lf 958563) (lf 122059079196742) (lf 958563) (lf 958563))) (node (node (lf 7527046280383705464964) (lf 105557411708935) (lf 8781505956480817807402) (lf 7527046280383705464964)) (node (lf 59926403964941) (lf 819749694074175532) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297862) (lf 1026943867054456922) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3187075) (lf 6272640657369000624136) (lf 3187075) (lf 3187075))) (node (node (lf 10256777031044682629126) (lf 136348770959446) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544503578646) (lf 918844280247222324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241755165) (lf 122055186882572) (lf 6241755165) (lf 6241755165)) (node (lf 3440941) (lf 6493947545257412608012) (lf 3440941) (lf 3440941))) (node (node (lf 846764701413228692) (lf 819740901202378780) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933327044768) (lf 1035927976699150390) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913040425) (lf 1130500274499485732) (lf 6913040425) (lf 6913040425)) (node (lf 3457387) (lf 999917874464882708) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221568645) (lf 819749699509993516) (lf 7231916400593078714404) (lf 13221568645)) (node (lf 1026915284114751620) (lf 136347495383080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882211803272) (lf 8265060189303468556360) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2056371) (lf 138004683014254) (lf 2056371) (lf 2056371))) (node (node (lf 1695883) (lf 136347495383051) (lf 999917876343930928) (lf 1695883)) (node (lf 6936768500368374268044) (lf 8412580083304722071596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151171) (lf 1117018059967381604) (lf 5839151171) (lf 5839151171)) (node (lf 3260681) (lf 7010555456314998652936) (lf 3260681) (lf 3260681))) (node (node (lf 10805747849) (lf 1035951068926492768) (lf 10805747849) (lf 10805747849)) (node (lf 16711622839) (lf 7114244148) (lf 16711622839) (lf 16711622839)) (node (lf 141302345490641) (lf 138003608666132) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 7453223273088327909388) (lf 3391803) (lf 3391803))) (node (node (lf 12819095707) (lf 918820091930968092) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 918839882200645690) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030211084331) (lf 138002669289510) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539321) (lf 122058139942934) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122313) (lf 3892740107) (lf 828759099599880230) (lf 1122313)) (node (lf 1035927981061849222) (lf 1117002666804314152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112163810721930) (lf 1035937872572366920) (lf 112163810721930) (lf 112163810721930)) (node (lf 7986798647) (lf 828743704423596040) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 1116998270033264704) (lf 118761215950936) (lf 10805715081)) (node (lf 1450033) (lf 1035922479141011500) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 1130484879457419272) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195157) (lf 7969876220142187741192) (lf 3195157) (lf 3195157))) (node (node (lf 32437673631771) (lf 774704900767809564) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592315) (lf 900819985864540214) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 1130491477735243802) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 936857583540027404) (lf 3227973) (lf 3227973))) (node (node (lf 10625756967207516225552) (lf 8486511165991677591580) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369609413) (lf 112157300195386) (lf 15369609413) (lf 15369609413)) (node (lf 893005) (lf 1130514568956166192) (lf 893005) (lf 893005)) (node (lf 3539327) (lf 828752501724708890) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 1116978478823964700) (lf 999917874867535898) (lf 1138821)) (node (lf 3422904355) (lf 109955995041832) (lf 3422904355) (lf 3422904355)) (node (lf 1035937878814244998) (lf 8412616123096857378880) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927759) (lf 122058542325822) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217805837) (lf 100064886964278) (lf 972891879862108198) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 1035953265466703912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 1117004865827848268) (lf 7449731147) (lf 7449731147)) (node (lf 2105533) (lf 999883788798607368) (lf 2105533) (lf 2105533))) (node (node (lf 7748434236364146507923) (lf 1117004866834595916) (lf 972891882009591878) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 1116992771199516724) (lf 3959840787) (lf 3959840787)) (node (lf 51133398212635) (lf 1130491476795719692) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162407) (lf 7010429357724455305228) (lf 3162407) (lf 3162407))) (node (node (lf 51129505521677) (lf 1008892084880834588) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691421881) (lf 8265042165009354391606) (lf 106115691421881) (lf 106115691421881)) (node (lf 127008828350631) (lf 138001058627616) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473755) (lf 6125057704176870785044) (lf 3473755) (lf 3473755)))) (node (node (node (lf 872488965) (lf 9328869416) (lf 936857584882204704) (lf 872488965)) (node (lf 29140078370853) (lf 1026920777309929512) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 1035933474257322048) (lf 110514274869385) (lf 110514274869385)) (node (lf 974931) (lf 122059347632202) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 9060401210) (lf 114361558761520) (lf 253969)) (node (lf 11068532859376786243596) (lf 8486322023603420708908) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085556937) (lf 1035953265466703962) (lf 123709085556937) (lf 123709085556937)) (node (lf 3252619) (lf 7305658325498614562824) (lf 3252619) (lf 3252619))) (node (node (lf 12282224791) (lf 126452897726554) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 1026930672914726964) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269275294) (lf 1130488178797658132) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211569) (lf 7453178237092054122508) (lf 3211569) (lf 3211569))) (node (node (lf 1302559) (lf 85767947239452) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1035927976699183158) (lf 5033730115) (lf 5033730115)) (node (lf 8121016361) (lf 1130514568150859812) (lf 8121016361) (lf 8121016361)) (node (lf 3408241) (lf 7305631311597431685142) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074183301) (lf 864785695783780396) (lf 7969786163542802956324) (lf 11074183301)) (node (lf 1368103) (lf 1008911876090232872) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 1026930672914841672) (lf 50032947060803) (lf 50032947060803)) (node (lf 1126035161941164210) (lf 6272523563778688778248) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 927828394321723526) (lf 105558888153099) (lf 114361961480254) (lf 927828394321723526)) (node (lf 8707709974640019669132) (lf 7527172396562072010796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564352197) (lf 137999045009434) (lf 14564352197) (lf 14564352197)) (node (lf 3195149) (lf 999895883426693128) (lf 3195149) (lf 3195149))) (node (node (lf 14564139157) (lf 1117015862219309152) (lf 14564139157) (lf 14564139157)) (node (lf 34638576050203) (lf 7114276916) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345375905) (lf 1130493676490096662) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244351) (lf 7305658327697637818380) (lf 3244351) (lf 3244351))) (node (node (lf 14966841503) (lf 918820093004709916) (lf 14966841503) (lf 14966841503)) (node (lf 11953940559313576148996) (lf 1026926274868150330) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076604459) (lf 1130500274902138922) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391869) (lf 999907978994302998) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79791760605864921497911300) (lf 9060401204) (lf 7969786164642314584102) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 1026932871938015272) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601153092) (lf 1035940071327055948) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577781943) (lf 999880490263674888) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027071633) (lf 1026930675263766600) (lf 1071975470918910040) (lf 14027071633)) (node (lf 35737416605737) (lf 8412724198492798189612) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882121) (lf 1130493675550572552) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227927) (lf 8781541966586139164680) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 918820090991149084) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 1008906378532044854) (lf 4228341815) (lf 4228341815)) (node (lf 6778560549) (lf 1130496975293464602) (lf 6778560549) (lf 6778560549)) (node (lf 3260743) (lf 8781559983183671934988) (lf 3260743) (lf 3260743))) (node (node (lf 12953329823) (lf 9150620974244193681436) (lf 12953329823) (lf 12953329823)) (node (lf 8412634141899923931268) (lf 126450683035706) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315497005) (lf 138003608895536) (lf 7315497005) (lf 7315497005)) (node (lf 85770967089180) (lf 7305658335394219212826) (lf 85770967089180) (lf 85770967089180))))) (node (node (node (node (lf 1138823) (lf 9328558120) (lf 7305658338692754096160) (lf 1138823)) (node (lf 12013838499) (lf 123151745187880) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 8265060184905422045248) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958094) (lf 1130512371275055172) (lf 1958094) (lf 1958094))) (node (node (lf 81000834017453136398098442) (lf 1035927976698888203) (lf 1071978768245833766) (lf 81000834017453136398098442)) (node (lf 94569476931722) (lf 1117019159478976552) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966989007) (lf 1035951066443415638) (lf 14966989007) (lf 14966989007)) (node (lf 25636552814) (lf 6125057697579801018376) (lf 25636552814) (lf 25636552814))) (node (node (lf 1220755) (lf 125353386082390) (lf 1071978770393317446) (lf 1220755)) (node (lf 1387172460461703188) (lf 126450682773556) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1558296054712582170) (lf 1130500272888872972) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3309863) (lf 936830095748923404) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397525) (lf 819740897981153308) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557171377) (lf 9150485880549023481910) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365720846502) (lf 1130514567882424352) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408225) (lf 828753600833699860) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 126452897726504) (lf 6494001601647080685604) (lf 1409392645)) (node (lf 55528894341157) (lf 105557411708968) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013061) (lf 9150593972437638709312) (lf 119311039013061) (lf 119311039013061)) (node (lf 679987) (lf 138003206504536) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 125353654517818) (lf 936853187909369904) (lf 385055)) (node (lf 130304007577771) (lf 900814488306401324) (lf 130304007577771) (lf 130304007577771)) (node (lf 1008921229322191048) (lf 1117019159478976602) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3318163) (lf 999890385868472328) (lf 3318163) (lf 3318163))) (node (node (lf 10134659209) (lf 9329000538) (lf 10134659209) (lf 10134659209)) (node (lf 7010591510958326464662) (lf 1008918473160097844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555800609) (lf 1130496974890811412) (lf 53332555800609) (lf 53332555800609)) (node (lf 3375413) (lf 6272613637970259607564) (lf 3375413) (lf 3375413))) (node (node (lf 2080595991) (lf 864776896402423836) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 9150593966940080570422) (lf 13624713411) (lf 13624713411)) (node (lf 827433) (lf 1130496976098770982) (lf 827433) (lf 827433)) (node (lf 3391859) (lf 936838892513165334) (lf 3391859) (lf 3391859)))) (node (node (node (lf 73735) (lf 1008900883859898412) (lf 936853187104063524) (lf 73735)) (node (lf 88858040197222780681601030) (lf 1116998268757737512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 1008916274136957000) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 936825697433911304) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1026926277217255488) (lf 891820490707484740) (lf 3288473613)) (node (lf 4228259887) (lf 8486403088396713525292) (lf 4228259887) (lf 4228259887)) (node (lf 14497235092) (lf 138000521404464) (lf 14497235092) (lf 14497235092)) (node (lf 3162383) (lf 122058139828232) (lf 3162383) (lf 3162383))) (node (node (lf 14564139145) (lf 1117018061242564708) (lf 14564139145) (lf 14564139145)) (node (lf 1414162721943142426) (lf 1117015860944044084) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1153045214564843680) (lf 138001058545686) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408193) (lf 7010528436916257636364) (lf 3408193) (lf 3408193))) (node (node (lf 53328528793629) (lf 1035913683047989276) (lf 53328528793629) (lf 53328528793629)) (node (lf 13758931139) (lf 109956934729786) (lf 13758931139) (lf 13758931139)) (node (lf 13355938164705535279146) (lf 1130512369530224682) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3506557) (lf 6272613645666841002010) (lf 3506557) (lf 3506557)))) (node (node (node (lf 900799099506311300) (lf 126450682724363) (lf 891813892429758502) (lf 900799099506311300)) (node (lf 2751782921) (lf 125351037157416) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082885) (lf 1035940071327088716) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303956054201) (lf 6493929528659879837704) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1812111379) (lf 109960223342664) (lf 7969885257028256448574) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 1026915280154820652) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1549304248956297288) (lf 138001058430984) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3162395) (lf 122059750440968) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897410068490) (lf 1035913683047612444) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691372703) (lf 1116992771199549494) (lf 106115691372703) (lf 106115691372703)) (node (lf 129757741858980) (lf 1130511268944838682) (lf 129757741858980) (lf 129757741858980)) (node (lf 3375437) (lf 936831195797438484) (lf 3375437) (lf 3375437))) (node (node (lf 15100813469) (lf 864785690750451752) (lf 15100813469) (lf 15100813469)) (node (lf 56630151028807) (lf 1035951066443415610) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 138001998348358) (lf 1957999) (lf 1957999)) (node (lf 900805696709787676) (lf 828755800259641370) (lf 900805696709787676) (lf 900805696709787676)))))) (node (node (node (node (node (lf 548869) (lf 85771235835932) (lf 909828290133966874) (lf 548869)) (node (lf 8265006124671624773776) (lf 1008900880973791272) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768226848774) (lf 126450951569466) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909415) (lf 16846143672) (lf 909415) (lf 909415))) (node (node (lf 614411) (lf 100064886734902) (lf 1071957877524906022) (lf 614411)) (node (lf 1400875) (lf 125351037190184) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 1008918473831350348) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140754200232120) (lf 999881589775319048) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10403094675) (lf 112159514902604) (lf 122059750883390) (lf 10403094675)) (node (lf 105564995944592) (lf 100059450884148) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777865) (lf 138002669043720) (lf 1777865) (lf 1777865)) (node (lf 3522845) (lf 5682263784414951669772) (lf 3522845) (lf 3522845))) (node (node (lf 86871821664394) (lf 9150359765465805717532) (lf 86871821664394) (lf 86871821664394)) (node (lf 12819284126) (lf 8265006136212335362102) (lf 12819284126) (lf 12819284126)) (node (lf 7449927751) (lf 122056126406682) (lf 7449927751) (lf 7449927751)) (node (lf 3490135) (lf 7305604288900155785236) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335435) (lf 105562176487464) (lf 936842191719186464) (lf 1335435)) (node (lf 12013887651) (lf 100059450884136) (lf 12013887651) (lf 12013887651)) (node (lf 4899528713) (lf 105559156768832) (lf 4899528713) (lf 4899528713)) (node (lf 909361) (lf 1130514570432561222) (lf 909361) (lf 909361))) (node (node (lf 112711552966797) (lf 100064887128118) (lf 909828291207708714) (lf 112711552966797)) (node (lf 59926672416811) (lf 1008900880973856812) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972615) (lf 126450951569494) (lf 14966972615) (lf 14966972615)) (node (lf 17248821441) (lf 936838891573641224) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237015) (lf 9329000534) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1035933474257109044) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869853) (lf 1130514566540247052) (lf 6241869853) (lf 6241869853)) (node (lf 3309867) (lf 6051225687487578062860) (lf 3309867) (lf 3309867))) (node (node (lf 103914654638221) (lf 8264961085922410414108) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595545776) (lf 9150503894947532996662) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 843877) (lf 1130494776941264932) (lf 843877) (lf 843877)) (node (lf 3309929) (lf 936857584076898324) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9463472261) (lf 136348770959400) (lf 7010528450110397169700) (lf 9463472261)) (node (lf 125905692565637) (lf 125351036928040) (lf 125905692565637) (lf 125905692565637)) (node (lf 7969930299079227113608) (lf 9150620994035402981440) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2023603) (lf 138003609223256) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 7114014731) (lf 999907980739133488) (lf 1302673)) (node (lf 97318390243469) (lf 864785692227010604) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229187940496) (lf 9150621011627589025888) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3178761) (lf 7453250292487068925960) (lf 3178761) (lf 3178761))) (node (node (lf 12416376969) (lf 1026943869671735392) (lf 12416376969) (lf 12416376969)) (node (lf 9076653868811560468630) (lf 6040502324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401323098144) (lf 1130514567077117972) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3359031) (lf 936836692818788364) (lf 3359031) (lf 3359031))) (node (node (lf 12819112095) (lf 8265042150715703230492) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 9150620988537844842550) (lf 15235342531) (lf 15235342531)) (node (lf 8120770601) (lf 1130512369261789222) (lf 8120770601) (lf 8120770601)) (node (lf 3424633) (lf 999895884366217238) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1237127) (lf 100064618266676) (lf 828755801064947750) (lf 1237127)) (node (lf 127005875298467) (lf 1026930672914726952) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 8486529204579442917448) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974935) (lf 6051198663690790535176) (lf 974935) (lf 974935))) (node (node (lf 10805715085) (lf 105560230330379) (lf 122059079745606) (lf 10805715085)) (node (lf 4228243495) (lf 8486421102795223040044) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 16846143605) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 8781505937789120135176) (lf 3326223) (lf 3326223))) (node (node (lf 972878685320429704) (lf 136348502524010) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 35738356244535) (lf 1117019159478976564) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 138002669158422) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 936845488911941644) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884652048) (lf 85769021243420) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369576645) (lf 1117002666804314170) (lf 15369576645) (lf 15369576645)) (node (lf 7315742797) (lf 138001058758704) (lf 7315742797) (lf 7315742797)) (node (lf 3441023) (lf 6125057707475405668378) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548899) (lf 85769020735499) (lf 999907979262738458) (lf 548899)) (node (lf 2886000675) (lf 1116987273641295912) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 900825484362317888) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449960551) (lf 1130514569895690302) (lf 7449960551) (lf 7449960551))) (node (node (lf 1663115) (lf 900819990360948790) (lf 936857585284857894) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 1026943867054456872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062963875027648652) (lf 9150611993433217990732) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056429) (lf 6493947543058389352456) (lf 2056429) (lf 2056429))) (node (node (lf 12013723795) (lf 1035940071326973963) (lf 7969885260326791331908) (lf 12013723795)) (node (lf 3557187619) (lf 1026920777309929524) (lf 3557187619) (lf 3557187619)) (node (lf 16711950553) (lf 1130484879725854732) (lf 16711950553) (lf 16711950553)) (node (lf 3277089) (lf 6272559594774731063308) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 900805692213329948) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 9150449851752004452406) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808365607) (lf 1130494776672829472) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359067) (lf 7010483405318030360596) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 109960491499560) (lf 891813892027105312) (lf 1597603)) (node (lf 29139809902627) (lf 100061329932328) (lf 29139809902627) (lf 29139809902627)) (node (lf 5973286921) (lf 1116998268757917760) (lf 5973286921) (lf 5973286921)) (node (lf 958547) (lf 138003609075782) (lf 958547) (lf 958547))) (node (node (lf 7527046286980976582794) (lf 105557411708939) (lf 7453367404769078444074) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 7084369473998944649260) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858317001) (lf 1035951066443415642) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195139) (lf 6494001586253917896712) (lf 3195139) (lf 3195139))) (node (node (lf 10256777044239291965446) (lf 123151745499147) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091751) (lf 109956934729780) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034212558) (lf 138003608600588) (lf 15034212558) (lf 15034212558)) (node (lf 3457325) (lf 828747003226963980) (lf 3457325) (lf 3457325))) (node (node (lf 846764701413228684) (lf 864776894657544220) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602263833815416992) (lf 1116992771199778870) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 991335) (lf 138001058660388) (lf 991335) (lf 991335)) (node (lf 3506539) (lf 6051225692985136201750) (lf 3506539) (lf 3506539)))) (node (node (node (lf 10000375941) (lf 94561892663307) (lf 7305703376888051138596) (lf 10000375941)) (node (lf 125355399856260) (lf 900825483422728232) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 8412634141893413404744) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 5460866824533992112136) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 136348770959418) (lf 1071978768916922416) (lf 1302663)) (node (lf 8707709976289488486564) (lf 8486367059599694495788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151123) (lf 1117019159479009382) (lf 5839151123) (lf 5839151123)) (node (lf 3293449) (lf 7305703361494888349704) (lf 3293449) (lf 3293449))) (node (node (lf 12416458901) (lf 123152416636939) (lf 12416458901) (lf 12416458901)) (node (lf 16711688377) (lf 136347495612468) (lf 16711688377) (lf 16711688377)) (node (lf 123710025113761) (lf 1130534358286712852) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473723) (lf 999889286625263628) (lf 3473723) (lf 3473723))) (node (node (lf 14966579355) (lf 8265060165114212745244) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 105558888153146) (lf 1613893) (lf 1613893)) (node (lf 59930564976683) (lf 1130522264866586662) (lf 59930564976683) (lf 59930564976683)) (node (lf 3187075) (lf 999903580947726358) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926016521) (lf 105557411659787) (lf 7010555472807673069606) (lf 40134926016521)) (node (lf 126456052375686) (lf 112155958018088) (lf 126456052375686) (lf 126456052375686)) (node (lf 113263322349706) (lf 9150620998433449492552) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986667575) (lf 7305577260705321746440) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 918844284206678088) (lf 14899871928) (lf 11879456905)) (node (lf 35737416622125) (lf 1116987273641639980) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 1130485978969063432) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 936857583271591944) (lf 3227925) (lf 3227925))) (node (node (lf 32437539397651) (lf 85765396955164) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592311) (lf 918834384642457654) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 1130493676758532122) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 7969885229540465754124) (lf 3162439) (lf 3162439))) (node (node (lf 10805829789) (lf 9150593952646429409308) (lf 10805829789) (lf 10805829789)) (node (lf 13758931077) (lf 1117004865827602490) (lf 13758931077) (lf 13758931077)) (node (lf 892973) (lf 114361021407280) (lf 892973) (lf 892973)) (node (lf 85771235328007) (lf 999889287564787738) (lf 85771235328007) (lf 85771235328007))))) (node (node (node (node (lf 1204357) (lf 94560953106439) (lf 7305649331493499338784) (lf 1204357)) (node (lf 6644129827) (lf 112155286732840) (lf 6644129827) (lf 6644129827)) (node (lf 1035941177416278150) (lf 8486403099391829803072) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040902862) (lf 138003609010238) (lf 16040902862) (lf 16040902862))) (node (node (lf 80999653353768227677749252) (lf 100061598367751) (lf 122059750686758) (lf 80999653353768227677749252)) (node (lf 94569476931722) (lf 125351439925288) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731143) (lf 125351037190230) (lf 7449731143) (lf 7449731143)) (node (lf 1941693) (lf 8781343808202534502408) (lf 1941693) (lf 1941693))) (node (node (lf 1220629) (lf 1117004867103031372) (lf 122059750948934) (lf 1220629)) (node (lf 12282388643) (lf 105557411708980) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 1130493675819008012) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 7231790286609372577804) (lf 3211559) (lf 3211559))) (node (node (lf 51129237020685) (lf 1026906483658752028) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115691389105) (lf 8412616117599299239990) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143297191) (lf 1130507970812559392) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 6493992585651732906004) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 123154362794024) (lf 7969885240535582031904) (lf 1409359877)) (node (lf 55528357437477) (lf 1035927976698888232) (lf 55528357437477) (lf 55528357437477)) (node (lf 119311039013063) (lf 105560230543424) (lf 119311039013063) (lf 119311039013063)) (node (lf 974899) (lf 138003609108554) (lf 974899) (lf 974899))) (node (node (lf 385041) (lf 9060433978) (lf 972878686393663536) (lf 385041)) (node (lf 97318390292645) (lf 819749697295401004) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724066449) (lf 125351439925338) (lf 114912724066449) (lf 114912724066449)) (node (lf 3260675) (lf 7453232278088559411208) (lf 3260675) (lf 3260675))) (node (node (lf 100615985488019) (lf 126450683035659) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 1035937872303685684) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269275294) (lf 1130491477332590612) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244337) (lf 936833394283855884) (lf 3244337) (lf 3244337))) (node (node (lf 2214846491) (lf 85769020981276) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 100062672404534) (lf 5033746499) (lf 5033746499)) (node (lf 6912811049) (lf 138002669273124) (lf 6912811049) (lf 6912811049)) (node (lf 3457393) (lf 999887088273063958) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221666949) (lf 94563771711499) (lf 999895885305741348) (lf 13221666949)) (node (lf 56628540153895) (lf 1026926274868150312) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 1035937872303800392) (lf 58829979623499) (lf 58829979623499)) (node (lf 991349) (lf 6493884492663606050824) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 105559156588551) (lf 972881985465417790) (lf 1187857)) (node (lf 8707709976289488437388) (lf 900814489246040108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14161584277) (lf 137999447662624) (lf 14161584277) (lf 14161584277)) (node (lf 3244301) (lf 882806691161735176) (lf 3244301) (lf 3244301))) (node (node (lf 12416458889) (lf 1035953265466703883) (lf 12416458889) (lf 12416458889)) (node (lf 1414164371814629418) (lf 136347495645236) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1153045214564909264) (lf 1130494776001740822) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277119) (lf 7453232280287582666764) (lf 3277119) (lf 3277119))) (node (node (lf 8191210140627843104918) (lf 9150503880653881835548) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342723) (lf 1035933474257109050) (lf 112713432342723) (lf 112713432342723)) (node (lf 58830516477995) (lf 138001058709546) (lf 58830516477995) (lf 58830516477995)) (node (lf 3416479) (lf 936859783234404374) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205152082650513412) (lf 9060433972) (lf 999895885439959078) (lf 9740205152082650513412)) (node (lf 2751782949) (lf 1035940071326973992) (lf 2751782949) (lf 2751782949)) (node (lf 12249124504285601153036) (lf 1117004865827684428) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2039929) (lf 8781316786604770230280) (lf 2039929) (lf 2039929))) (node (node (lf 14027202705) (lf 1035937874518523976) (lf 130856783380590) (lf 14027202705)) (node (lf 3288703017) (lf 1008900881645305900) (lf 3288703017) (lf 3288703017)) (node (lf 66526963769417) (lf 1130494775062216712) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 936859782294880264) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 85767947091996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341807) (lf 1026920777309962294) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 1130500273828397082) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342663) (lf 972891878117277708) (lf 3342663) (lf 3342663))) (node (node (lf 15100813471) (lf 1116978477548781596) (lf 15100813471) (lf 15100813471)) (node (lf 1630279) (lf 7114276922) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 1071953476190060592) (lf 15906676941) (lf 15906676941)) (node (lf 85771235524636) (lf 7453232287984164061210) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 1204359) (lf 100064618266664) (lf 7453232291282698944544) (lf 1204359)) (node (lf 15235063971) (lf 125351036878888) (lf 15235063971) (lf 15235063971)) (node (lf 4899528773) (lf 8412634137495366893632) (lf 4899528773) (lf 4899528773)) (node (lf 16040902862) (lf 138002669535300) (lf 16040902862) (lf 16040902862))) (node (node (lf 95118293082253) (lf 1035927979182309430) (lf 7010555475006696325162) (lf 95118293082253)) (node (lf 11476942986) (lf 136347495776296) (lf 11476942986) (lf 11476942986)) (node (lf 16040730831) (lf 1117015860944044118) (lf 16040730831) (lf 16040730831)) (node (lf 210014640652350) (lf 6272631650169745866760) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10537312403) (lf 126452897726550) (lf 999917878088761418) (lf 10537312403)) (node (lf 1387172460461588500) (lf 7114014772) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765561280206010400794) (lf 138001058463756) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162411) (lf 7969660049559096819724) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397517) (lf 7084369465202851627036) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 918834385582129206) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071983720075411622) (lf 138002669240352) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440993) (lf 7305658332095684329492) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 126450682626059) (lf 828753601907441700) (lf 2483134469)) (node (lf 55528894275589) (lf 109955995090984) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912455598217) (lf 8486529200181396406336) (lf 114912455598217) (lf 114912455598217)) (node (lf 13651122103079349665842) (lf 14899871861) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647215) (lf 126450682773515) (lf 999903582692556848) (lf 647215)) (node (lf 95119232770189) (lf 1008900880973905964) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265082710607389065360) (lf 136347495776346) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3350935) (lf 8781397851398063046664) (lf 3350935) (lf 3350935))) (node (node (lf 12416376981) (lf 136347495645191) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 1026932871938015284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556802136) (lf 1130500273425743892) (lf 193520556802136) (lf 193520556802136)) (node (lf 3391797) (lf 828750301761896460) (lf 3391797) (lf 3391797))) (node (node (lf 4228112411) (lf 864776897476165660) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 8486529194683838267446) (lf 14161584323) (lf 14161584323)) (node (lf 8120999977) (lf 1130500274633703462) (lf 8120999977) (lf 8120999977)) (node (lf 3424627) (lf 6494001593950499291158) (lf 3424627) (lf 3424627)))) (node (node (node (lf 188423) (lf 1026915282369413164) (lf 999903581887250468) (lf 188423)) (node (lf 88859811084653856798556166) (lf 918844280247222312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 1026930672914874440) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991351) (lf 999876092217098248) (lf 991351) (lf 991351))) (node (node (lf 2214731785) (lf 1035933476472012864) (lf 114362364133444) (lf 2214731785)) (node (lf 7449485359) (lf 900814490588217388) (lf 7449485359) (lf 7449485359)) (node (lf 118761350267028) (lf 138001460928574) (lf 118761350267028) (lf 118761350267028)) (node (lf 3211535) (lf 7305766411889671651336) (lf 3211535) (lf 3211535))) (node (node (lf 828750302433935496) (lf 126450951569419) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559213) (lf 1035953265466703924) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214162190496) (lf 1130507970141470742) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3440961) (lf 7453250294686092181516) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293663) (lf 1116978477548617756) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907840311491) (lf 1008916274136809530) (lf 125907840311491) (lf 125907840311491)) (node (lf 13355929156955920744490) (lf 1130514568553513002) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3539325) (lf 828750302701420570) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1138699) (lf 136348502523956) (lf 909828290939273254) (lf 1138699)) (node (lf 26940786647049) (lf 126450683002920) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 112157300310092) (lf 114912724082829) (lf 114912724082829)) (node (lf 140754200477912) (lf 7010438362724686807048) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1812127763) (lf 1117002667811340360) (lf 999907981678657598) (lf 1812127763)) (node (lf 106114751766673) (lf 9150611975841031946284) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272265) (lf 1130507969201946632) (lf 15101272265) (lf 15101272265)) (node (lf 3195163) (lf 1071971069651173384) (lf 3195163) (lf 3195163))) (node (node (lf 711654513434574986) (lf 1116978477548240924) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935550622) (lf 7379562420672666271798) (lf 105565935550622) (lf 105565935550622)) (node (lf 125909249589412) (lf 1130512368456482842) (lf 125909249589412) (lf 125909249589412)) (node (lf 3457357) (lf 999881590580625428) (lf 3457357) (lf 3457357))) (node (node (lf 123705863938193) (lf 900814488306286632) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 123152416636986) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960551) (lf 138002266783818) (lf 7449960551) (lf 7449960551)) (node (lf 918820095219302428) (lf 7010528444612839030810) (lf 918820095219302428) (lf 918820095219302428)))))))
set_option maxRecDepth 524288 in
private def p34331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34348f4881904f247046e94819a3d648646d2921f1b1647a4190921d1a1a017408d82c71bf20afc6f282d924421ab4378871523ca374c19c8d6b1032488e0de812aa44347ac08d82c71bf2487468680e1057e379416c82a10e660bf41c48382a43f067c8fd51e9a43236948f48380a43b48646d281571c11461e17e918704b9486e3e78714a43307648f5811b058e1a44346838707060d241d75217a372476c1c152158fa21bfa8f5d1eb0236476c909c6910d1e484616982d7241b0234906520b82361a4434780c3018e0e0c17f920b05a6483e16b920d84360a7a905c0eb1c8948262518538a40f1f3c3b752058fa21b7a1cdc1c707360e0a08dc11b1c11480e38481e6a4031c543e78708a3ff0e0c06a8389092247f60f280c123ba1c228fdc08b030547668ec818d011234c28ddc64d0c82019c03483432375046e8fb811b1bf20e5c1c180c7060147de0e383990705046e8e78de502360a8c6dd82a51a62014404482d91b4a479c8fd8d0d23fa062405480c7237a060c1908331065e362c6b58dd301fe083c8fb51fda3720b64042838707060cbc1c48dd3041e0ff28fdc05101121a440728249015200ac0a981ad23f307348e243fd84f2038c8f3806103ca1c2438686ad0d6a1b7438a86cb0182097c03c80710b0a0ff401d8e311c8a14cc71251f780c209e48fac12b04ba47ce37b87b30e3547c6095807123df1bc48f6c7cf0d8d10ce3e886ec823747ac70483971bf246e408d8433049636ec1398dd3065e0e1a8f5d1b9070547a61cc8e08a3b70e5c70451cf811a0a6a57dc47f08d5206607c80ff239d205e35e871c823746e408d83828e6b1f5c3d5411b9c120e2450689fb10360a6c6f2828b102e2064502811b07320e5c6d28df901c639148ef849108b2476c7268e390a6a12e423542538e3a030435e86e48237479c6d2811b1b1606f46b5819d1c11092e125801904a5067619883990701046e8f38da5036a02ec05a843315f6022c0c18187033a06240cf8017005603e46a78d31007a025c36a86d70d621ad439a86ef23d209346dd823b023547a68f38da5036a02f405a838307120e6c17e8df8a3cf06d40db81b91b1635ac8f0c08b23c14796107825ca3c714e472651e1821a061a8efc2fd01821ccc8eec7cf0db9476e07182fd0e721ae43878e4d0a6a14ec0f5818923b2060c6c551d98312062c0c68d4f1a62475e02780a8a39738c48c68e38a377033c1c34433886646ea8dfcb011b7546f60638386a31f01a4580c21904d110ce219868d0c822b761a686808f6f01a410c826a8d871b0c3db45b7875e0e0a219d1bd0b6e170434786490af619042d78add0b3610cc8c74add95ba21845808af107ca0f6c8df8ae68b6f1924347857b0c82472c5708a0f0b6e2c0c8e0859ca39721945798b0507ca0f6c8e551bd8d1e1a3432486411c9246f48e4857d0af619fc02c8ae1085e39148ad8d0ca3ab01ac1dd8414a3a7006c0178248a3a301348ad51cfa38a362a8e6c69f0d8b1f8436287d38fa61a2a8e5caeb237f11b422b8e38a37b46fc8de51c98c96471e1f384daa38b022c0c351bda382392432486411ad616748de84e71c9a38c40ea91c3894e14e28decaed0b6a280a57dd1bb237a2bfc57d91c1865e38228dfc3311c112bee32486410b3a16bc57d51bda37a14048dd868d0c820d3434151bd8a5e39328ddc3872373075472651a3a3461d2a8dbc223044a19528dac5050cfd46ce32f86a0a3631f5c39f51af87c6136a3a0c68b0a861d043ea51ad8ce61a941a58682a3570874018475b8d8a1d6a8d4c6690d41469e3ad87478fc61d1a3a0c7d70f391b063a0838f0d821d7a8d2c7e123471f8c39e51a1863a45e634591790e81467e32b8678a33b0c2c12b832a8f7f1efc31f478f8fc61e3a8cdc2010abd4666360874906591e0e3f18782a32f1f243a051958bee0fb424351938c861e7e28086a30cfd131e3e387c90f3d12f625e80c9098d4646334836f0655463e2e085c313fd0a66046821b0531119e1e18466a31b023c25083c308dd46268c48efaa3171a8c343518988463bba8c3c7150f9e1cca8c2c0c7019214c28c1c1d30a6146061af8698a2ff01ac208517d8f661bda8bdc0cd01a200c23d2c68b0f4a45e63e487d8843b087410f8654a2ef01ac2508410a2eb01ac33f8671083145ce25580d49eff3eb47bf84e71f5145c60e48530a2df1a94343516d8ce21a128b5c0c5019e081a8b4c50b0d0d459e03280ef00f945960799163873e0c22233c08f0942119a2aac5550d3145862a68698a2bf12748aec4c5018e14d28a9c08f077a454a299c49b00d610c41dd84128a5f14cc069852ea29f126c8a7515b80ca03c421f807ca2b307242a79157893a14d28aac065093610e4209515388fa12642335151893610e4208514f887213128a6c68b071a1f543eb875ca29717ec325914986c61a628a3c3610d31451629284570bce450e28c868b0f1e45063f187d2a27f088414b513d85621a2c39787b90fb544ee3298645039607341a051398a4a115c28f51378a46146a89ac7c322671f8c3f051318c8a44be351834d0a1e1a0a0c0c113030144b632b86630cf144ae26884d30061181630186050181442e88590ff0b26422a894c523224f132c28c51258bda14a423a4c29985213cc27a8c129853303c27b8c28a24730bc61e84f11835) (ReplayFast.packedGroup 6 0x4a9e95392bda56e4aee069861ca573124430e52b7870e0d241c152b59b3a06e46b252b3861a4a1a93dd27b1aa206dc6a952b1836a36440db81b91aea47846ac52af8c02046a953c27b254d4ab60ae864b2557054c26e52a9825603fc07d8d348c2b0184371871b0182185413252a7a52e046a949c29101824814390471f8f9e1c7a93cd29324f2346a952d27f006a01c2951cddf231a377235ac06105be030437086b50e32181c92052a18c022a6a8f6c08d05360a7c150820923d94a7e01a8098a53b083c2c98264a5371f0438c52998256356294bc60114194a56139827919e94a4e15782a51b514a2e38692838f821b2a93acd05231a340a356c06104f249d20cec11b05be16dc946928325161ab40e891e1066206746b883811b1e0e240db8147027e33dc69d805d031647f2356c5b725164a0c6ab86ad0372363c6e891591b994a2e03f8083010a35c46de81cd247d4a0e071928b1b1d1ab62db8d572506017c08d928d05be030436e86e10d5a1ad438486f52526363c1cc8381064204aa949d28300be04ac1908381071207b429d852f1ba14a462ea8dc8a51f06240f2528d892a125c6e4918d1b8d04c602f80c1245e04c2945c0e102ae33da941c0f901fe4a0a944c5391ba14a1e18d91a306b14a163f1874aa50747e46b8528181a60e1a93fc08f231a11ac692847f1c5149f607180e119e549ee0dc81bd1ad949e61518d16a4ef181c5e25275806e01c2939c64d0c82071c8fb8343070d49c66e485931c4d1b563e886d4a4df0c848f2526d9ae236042c9918d1afd450631f868b22821eea935c6c50d4149a671491c31c81499e075926580a202a2931c7d10e411cee39d8718a4c30184920525f836e0634060809924bb1b743e786d2a4b7022402380a8a4b3180460352578d22050c92ac13d0359494e3488047009206c257dc49915f5494624a84971c4d1afe3bb80c10d7e1b9a927c6e1018148c606086dd0dc21ab435a86c70ee648c403a524d8182100c370924b8f821dca924c2bf0535491e03080631b8d4916104829ea487368c0ce8e06a483083c12f4afb81122bea91fd1c500560a7a91ed21f1b2548ee24a84971bcf37b48c68dea8d63463471745b78b6e484c8e7811b0d62375c08d85b70d621a443468de7075e48e41c151eb81fe1ae26f3cde7023616dc3589213038e47ac68f522780e2000c09551eb80d20a948f5922701aa380c24e8e06a44f03d470151eb811e218c2ea8dfe9bcf046c2db86b11bcd206624c80d48d63484c8e78069065e47dc1c382690196034c0da81d5005e082410c846f23d637d402f8de31c6e1ac415182a51a2d16de03488190432489c2db923983aa381a35cc6b9018148de3e086f4a46b180452d522f8dea1cee3e086e08d731ae437145b78b6e20640448069245e035235ec6bd0e7548ce0de8d68a463001c201522fa45e126c2538e40a45f086403486490c82166c135521d8baa359290bc083010a35d28bdc05104912066044920b00d2046c348868f0d1a193432582cf1032485c1c1838707120cbc19c85b7075e035490f921d034a04549178dd71aba379c6bc82e5037a020c24880890c96192402f91df01c2380c67e80470932126c056917b090a0f32917cde7245e36ba0d2c089034a475a917c2a31bad48963e786f0a43b0e1c1979225008e487290bc1d51b72075490b8df4a45b017c01c80df00e248ae06091dda3ba1b1a90bc11b0112482c40c9217041a071c0e881d5036a034c03482a3244e02246ae8e0300be1ac457d8dfea45301a4913c32f04d1485e0348269065e375a40cc6910d1e022490582cf02360064015802f23f2206491280c701a606d40ea81c7015211bc0d68de30412485c02f8db9244e37d2381c7b30e05489e13f82a30d6237fc0a98d048d630b9404284950baa0a4439086b10dbe03040718da2a44b1a44347808924160b3c3468383070e0cbc2db83af03f602a290ecdaf1bce09fc67e5217a3d60e1c19783391ab947ae0ea81d11ad12066348868f0112482c167811b10320cbc13391eb242e29246eb45b78d221a3406380e70b6d485e3038a9a94930a243078a48a3d728343078a0a903300bc044920b070e034c0ea846f0d221a3c1678de31c6e17545068db9054637d208dc6910d1e046c8f58089103246e490b9219859e482e110829ea3eb10c41fa4045841a0214242847f1c4a38e402283b50021479e1cb832f070146e640c8dbb1ba609dc40c8dbb1ba6082c030811b054246e405a80bd036a479c6d2839b1bf20e1c1c191db86420e248c351b9903236ec6e9820b00c247ac044920b023648646fc82bb1bca021417091db23720e1c1c18321072e097438c87c123761b8406a84910181476e6e9811b23d648646fc82bb1bca0b8440c86490c9a08ac1cd8da51b76082c044920b01be34347228047243a07440e68d6b1b1603fc8fa91db070147d6030832123e9488638d86b98d721bdc095521d80ca193432586490c820e1c1c180d5072e126424d915b06860f34099917aa43320646dd8dd3041647ac044811b05421a4434782ed059e0a7c01591f91b16020c90c91ed01c636948fb8e08a43347ac044829f0042482c24891b901a947b616d80610182477c37083890d6a0e0438c832104b920668dc8818a3d30e241908380a38347b438a4819a3d6046c1638df9243a)) (q (ReplayFast.packedGroup 6 0x1d32954c05d01be06e40f2812b246e1c3255bc0c70611052e0a58d35156e4aa46784ab78f0e2adc1428d76a553054c6bc52a78d1a14bc29c84b30abd2ade55b92f1156e07a4326864126022adc0a593031a694996035849b24330eec2084ab7956e0c2266ac79b0db52ade07b8d84918b35bc452c0e9058e0c020a5c1e90f0e35e41a4814b02ae33c41428d77066303cc184414b9af207a46b6814b037649ec1988d7a8297052c6bb8691022e06b46bc81e90692229495f88a11ade03a40448321156e35ec66a83331aa2482c180805f255235d490b82a10dee0b8c10687b3118933560f48d7906921e1c6b892f304ea051c6784ab7829635dc3488117035a35e40f48349114a4afc4508d6f01d20c8419783311ae23544180806104164aa415082bb0dee35d490b87b305c223163928290914b26644df89b7061a0db4976414b822e192c26e81171ada038c0f48d79069a0d241908787029605746a8927b19e2017c954803704f21bc46b887cf065e1b1c6bd80730716170462448a1811203a416392648e970e6c6bb4239840a157a117d2ff0ebd07a6462874b06ea1a4498881d9254e07a469a8cd50e962b4497a868d06ca0ea432584dd029605746a8930d19e107a611c81cf238a03e4045818303121e1c3a588c5254e4c44117837511422b440dd812b0de21f3c38481e906ef14ec29742398f0e1d2c46292a7262208bc1ba91e10d222b4497a868d06ca07641d4864b1a9a339c986930f1a1508be1ba837723c2076411792190d1a1a4456892f506ca076498483aa845f2edc45288a123c2022c346869115a24bd41b283ab1aaa2c4c1178239046a2adc98e8183238a06cc053802d01f20aec5d2846d1ab2359414884550d771c9c008879b0d754c768f09218a6370b1c18253198d161f143eb87d4a62f0fb42c053118e9623141ba874b15a24bd4453931103f607d40c18d89262b45646c251dd818247740395311a54e1d2c56892f506ca1a4434683a91ada335c69b91e11aa64c349888cf2a627005c02381b303094c46325930f82ba1372986c0fb0d221d2c56892f50d1a0d941d488c506f20ddc45288a1254e1e1c036812b069e058437b8b13179213bc3d9830d0cbe19e439287c50fae1cfc3a6831b06ba08bc11a8290a54f4a9c045810702420612983c7b30dc54a9e3a5836515a24bd458f8cf1118a4a9c1ba88a2a54f1e1c141827d1ade2c046b84b1f8d221a340a68153075123163a58ad125ea0d944628b1f1aa24a9c981c6910d1a04fc09d83a8a54f2c7c95352d58a06137258fd1e1118a2c7c08391c52433073c6b44cd38c3a35aa58fc8c523c2334c5bd86690c96137458f92d518152c7e280852f1ad123165bd866911921d2c56892f506ca231490c834f163e302c32d92d597ee192c26e84ef0a062fc433c8bff09961f143c89136a4331a443468d79260e0ea2462c74b16f60c9c46288c90f0e048408e81851af235c40a98cf116020a0c6b744c7898e15023a5c7870e9648646bd92d50c961374981852f1c2d4c0e287850d1816171c5f252d5820e4c2c8e252198e962c7c46288c90f0e486496f92a78c9613742819302a4331a4434792bd1af2337c6bb92d51ade08d413992a7243235c296ad2bd19be35dc5808d7104f2054c6784cdf872e0e023a5c74b25be337a943c65b061a08d49434cdfa61a0e1a3a5d2d51626337c96a87870c921a3c18683590e961f8c39e831b045a08ec2be8bc0a61b07546c4530b839e385a984c08b030e060c348802b002e041c12482c7036506760ce8dbea5f31f943c8c7d70f214b568d487e50fae1d3496c4a5b85f60e323c3d2d514961e1c52d836d03b20e3c97c875c8f0f4b543c393091af60e646bc5309a5aa210c983c1c303f6060a3c3c787024e292c326864106ca0dd451c930186920d0297fc7c90f8d2a0637280c08f0f1e1c5114a0d9af647846af4787a5aa4bfc0a28a4b061a196c98092ff063a045c18d822d25aa1a44347864b1aa2070c90f8d1109ba1e1c1cf8d5b05ae0abc506478789de292c5458a5b06da1e1c54053058736484a980d30125fd4c0e2978d88a603292c186873d0fc61d2c1ac836d14b64b641a48a38a5ab292c348868d25aa0d941b6837514b628e41a483a8a5ff357497ed1e11af11e1e33384cb09d61a843c387a30fd54b565258a810cce1a843f287d70e9a4b5297cc7d70e9a4be297dc65b061a0c7297cd2d514954bde2378e0ea5df0a7c6ec52eb9816300c2d48c0695a30e2497792ea95832b041b68ad0a5eb4bbc5ec52f39ae235ec32686411aa20d1c19392ef16f54bc61cb8d78a5df0dd41b68b8ca5db0d643adc38d0eb61d2a975c36f16f54ba692086178b0a185a973c6670d414b96186831aa5c7383c24a8e1aa5c3022c14d52df839a0e1a96ec1c3243d47860e591e0a5b7022c08381a303094b66188837506b1069607381a4a5ab0d641868a22a5a3127c30e47e18fc61f848d95297a5a2046c96a9296a5af35d42ea8d80a5ab0bb496885b7254e09ec6e052d382ea3622968d2a7259f381c966c4ab0c394b2e24f80d4a5930b6416d8dbca58f4aec1c352c584fe369a961c0e524b54af608391f8a54f0bb495392bd03394b0610c8248a3af031c06591d6a57f4afc9608d0f0316344a960c191031a34d295fcd371ada063c68a52ab82ba4aaa959c65b2565) (ReplayFast.packedGroup 6 0xe041938d7b024e037c02e807300f200e413c931d266d4ca637f87d10e164c8e1bb81e69a6f0e24178832107020dbc6e142f18712037c09481b5018e017469b82611ae2020c56086f10dee1f3c3d986d30d8e1b8c99180c105e2369c01c807104fe36fc6e0830126520a849ac8d1885e3037c06380cb00ba0bc40388033006a346445080a91b7e0afc96442f1825235c4041838901be031c1788dbf11420c0468c82a126c300d49ac4261825206d4063935f04c20c246bb4261836a4d7c13080df00ba020c56086f10dee1f3c3d986c70dc61c6c55b8d1d267600d413a8070a6bf037c13c82db23e14d660c68096918b379414e8dba84c3037c0da80c700ba23140418ac10de21bdc3e787b30d8e1b8c38d826104f209d4184933b836a034c6d6820f05c20304132923b0b0a4cce3108df89a6f0e240ec81290d2206bc69b88c501061a440ec8129035e01740da88c515821bc43e786c70dee1ecc38d826104ea09e437a87c10e0203fc0c48177263a36b46fa828703aa4c4298ed325114a36e46d481d5266636c2130c0df036a034c02e91f100e20b6c17082e9000a00e46d68261264a16143108de4918b037c09481b5118a47c416d82e11aee4c946ba48c5825209e413a88c51aed34de34881d9025206bc0c480df024e06d402e8d71010603fc56086f70dea1ecc3e086e30e0205dc0bc8d371b922bec6e64d37810606d432686411ba207541a38dc315a20da422c80c08253073c69b81291ba11dbe0428081010e346c6ef8afb1bc109c617182d91bd104a69848129263a070c0e781cd036a031c065805d1c2e368c6f180df010a0b8c13880c10dba1b843e787c10da61c2437a933b02560e241c580f9000603ec6fa81851a9a0c040c492db0542025c6974271839e034c9ae8e37231a38bc24b861d1c9904a698e8d370386073c0e681b501a6033c065805d0642374470b8da32612037c6f1808505c64d2c6dc8039041a4d6491680710d8e1f3c3b786ab26ba38dc8c6846f1c5e00bc1d883bd04e20044711858502521084202535d81a6124c24a8e2f1c9a4d6e2cb8620a6b3073c1908d371ba24d2c1418db8a6af175471b5355806a00dc68c92db1a754d4e02e803b085a01ca9a8c2eb1bc94d3e984934b1b514d366d4828324594d2e0678b00a37f0c8406791bea693165c1418db2a67b108420153398b0a09aa913c389061134de98e81c300da34dc91380df24fa364a913cd37039e489c99ac2791be9489e99e81b526720b9c8f852218196479412e92451b2147c602e92210f361c7412e800b000a47c269bd33d039e06d4065805d266a4ce41738d3724421e6c38e91e504ba49146f1522180ba1b3c37c92269a6f4cd499c82e7267a070c0da805d01be036468a92db264a34dc6c880fb2442479239dc73b04c54d1e1b68b72a68b36748c68d9aa66b031c18481c304ea4d040e78389266a36e40e7829d1bc54d0e6c8829d1b194d0606380df01b2363498d8d14a66b4cf40b585c70386073c0da80d300ba4cd43d986f70e1e368c99dc1b50196017409581e501f24cea99ed33d26394cfe1c482a106014cf61939338a67706240c25339839a4c2a99bcde9064e356a99ac2e1041e0214371871b018209942c286110c423932999c0ff037a02141aa832702ee2b0491b8700a41b2b445ec52058022030490286ae8e4f1e6c3934dad9b5a48346ea532fa65e362a14ec21b05394cc62378db4a65f0d546f2532d88de37b23b6c7c10ed94cae10d82d28eef1d643bb532981d24c946de82e31b860e5c184532581120aec14d532389224a3430e8dd2a4bb4974060531f8dbe0302988cdd506aa37a2984c08d24154c160748300856f06240c688a11a3d0a7604682b7053948a610c9228a607015496052b786aa05da69cc035006e34e468788a11a7d2f9694186d6958303fc09547c786aa0a3a3c3c5230996146a3adc1cd07051cfe30e8df88cf3021414745c78c9a19043c381e90296478456092b7260a0a142e38347039a4c2413e8dbe8b8f1e1c0f4931102962b0495b9323260a4c0c03692bd06920a14990824f0d1e19242bd865f0cae478404580690b8e1cfc33c84ef02c2041c01883db17ca30643ad8b388e7f1f143e387d70f921cfc3af931f071a0db41f38be4a60f4c1c060531f97b24b945945305a3c2022c348864d0c821a3c0e1921f260a4c7c1a052b79582052c04592b70386471490f802b26194ade988814b23c23554560808b03d20c843c3805d00da1a4432686410d1e4c0c95e8d8d01be06e495b834724160b5496d8d39006e03ec09586f10f9e1b1c2e3807295834c440a581e90f0e01b49928ac1257a0d2499452b7839a4ada994c183050a36b20c1c08b0d220c0406380e903064c9e8e2810703652b060a59311264a4b84045878703d2070c0c1921f1b5e07ec0fc93271b622b0493c83011b594c9e1cd832f1b5a09e46d35325829607a49908249264747843268641005608648fc8346a643022c348801700aa01440c28187038606ca98fc34724164594169531185061e1a987c36d07194c36348868f053e0b52981c14b03d201b498192bd069a2da2981c1e9029601b495e834d06921e1c6248c0b0eb70db43ad530187ce15ea3adc30d25660d6413f875aa57b4784326864102be4af41a052ff8c3a3692979c4851c814bb63f2874d8fae))) (q (q (ReplayFast.packedGroup 6 0x19041a381b501a60174302825f0b0a18443108d5b1ad6164c6b1918d1aca125406086dd0dbe1f3c3e886d30e420bc46ac83550baa0a52308c615025235440418d5f036a1a4434682ed07564bd495d8d6b0c224d9230ac0cb0412083c14f8d588c0b017413081d303aa357c0948d510392354c06f80830c9a19041a381b501a61a44346871d0f361b9430a83ab25ea1814669461583a609840e48d5301be04a46a880831aae07546af82e7036a017438e879b0dca030438c87c10e461b6c06982f11ab2083c1aa82950c26334a178c12903a6354404181c91aa6037c065829b264a0a849b08d1084c306d402e864d0c82049c13082f126764d1c1b282e7064e0d1c30a86170e4a4bfc06c8cd503921c6c9108d150e324c943e08d910eaa34da66ac327024e335297fc3270c2a185c0938cd5036a0c9c17386150c2e020c069805d0392488438e879b0dca030497f9341892a125c9a24cd586ca04a40eb8e071bea0e7c1b98cd516d51c9613082f126764d1c19381270c9a19041b283470c2a185c02e82ed01c24aec38d87251c991c6e30b83650d221a340e483ab0e351c9604182e70e4a378c1aa8a268e4b06d406980cb053e0a6c01782a108de477c24a8e368c2f04a45c2461582522e1413a8279064e0b9c0da80d300ba020c3928d9326824d0c107835506f61d543ab87c10f661c6430a82650c2e3692392c27903921c94703839f1be94da62ea8dd8a6cb0ba402e80e101821b843e087190c0e097a9a3c12704c24d9c9a3533b84c24cec9b29367839207546cb5365824e098499d9346a6c7104c20d80748f7b1f5c3de863ea68f385c9398da2a6770e241788261024e04a4326864106ca0c9c1a38b850e361c9498e4cd581060b9c065805d06aa05cc6f1829f05364c9410482a11a5e097406c8035012e335438e531d86da289a392c0c704f20c246fa471b81060c9c17381b5018e01740e48ac10dee1ecc38d8725244209e413a8d9326860c04107835525e70a841474bb78f821bd45604b859b1207246b64b718aa61cde21b84c48c130dbc5b843fd86de4d1a1b9cb8506ea2f42178c2611b1e07246e8426185e20dcc13081d51ba109860ea80df00ba098439b870d0e1e1f043d986cb0e321b8c39c83fd266a01c21fed3351bea00d400280010066037c0da80d300ba0b6c5db80c104be0624304861d07f92ede0da80d3018e032c16d82fd0182097c150860901521874698473784c2075499a81b501be07940c4931d04c2075409480c7019601746c4818d176e1cdc3e08d2f1b721b2c02880ab00e200ec9798e22a63b098406f8129036a032c13a931b0d961f04386873703ca2edc6bb82db05fa0a84151829b1ae92ede0c481d5031606346fa8d2f1a9a0b6c17e86f18542475a130c2610642075466f8e0684c304a40da935f0de235dc6bc839704c11bc60da935f01be017404180ff15824aa437886f7031206343e787b304c21b1c371871b26364cec1cb8bb6a637017413a803900e12ede68f88a11b5d0dce17880df025206d402e837326364d7c5db8d7b1bd203fc56092a90de206240c687cf243234843638073114200e46d84bb7a6360dcc093864d0c820d1c178812901a62edc2e3861d0c02362a5dbc1b501be0b9c8f8827503b2034c02e86910d1a020c07f8ac125521bdc37a87b30f8209843718755075603041bd861d06aa05cc4628603176d4c6e1b981d9024e04a40eb82f101be06d402e8d711b8603fc560931d25521bd468c818903161f0469d875523ae4d8c6de82e31a6f0d541bd437383b2049c09481d70c9a19041a382f101be017469b8d711b864c7468c837303124c6c6e186910d1a0eac97a92bb0c02374a9b1c2a100ba4c9415f8dbf1b4e0b7413f803905fa01c4941873686e74c7468c81291ae20bc406f81b501960794977870f06e60d543d98dbd0e720a7c14d932504360a846df8da704fe0bf298ec1291ae2020c17880df036a032c0c681e525de1c3c1aa87b31b7a1b6414d82a1006a025a98dc083036a034c99288a11b7a369c1718355041a4bbc0c58d3b23ae0a84147861d0e42374c3e8928d263d4bbe07f8083265205da69bc1d90252037c0da80d3019e0174348868d064e35ec94f808301fe34dc0c481af263a07941d5870d0e1e4c943e087b31bb21acc36586f50dc60b8409680c125de01cc008841b07f60ec42088e0ca5df031c01c931b1b6134de19392ee85e30e241788321070234dc193931d25df4a7c7089219025235ec07f808303b2049c0eb80df01a6032c02e936300e61b1c3e786ab00220ec4237852f1c1e14ec9775363818e032c0198035007634849ac8e0aa5df04a46bd808301be06d402e80730d8e1b2c3e787c10d561c3400881e7076a4d8c705529f8196082410792eea4330764093812903ae106c70892191c1610ac70985490a5d48660948d7b01fe020c0ec812703ae037c0da80d3018e017490c812d0de21f3c369870926c6079c29d84bf08e2121494f8d20a6c7031c065818b031a3504690804f26b31214055521981a6033c29785491c26139c90c8e0ca63b04a41908381064e35ec07f81d9024e075c06f81b501a6033c02e818926b2079c38687c10d961bd498e812d083614bc70885491c26139c2158e0d2432382a9acc1d902520c841c0812706ee075a98ec69103b204a40d781890642) (ReplayFast.packedGroup 6 0x1f3c3b486c725ee0a9c09482612612485c06380cb00ba06240c588a11a7a36a40278039267602ac6ed8471084211741e9807502e208c40085227a5760ca49a2812904c24c2490b92f7036a017499680c10dbe1f443908355244e0a3c150934ea44f4aec194934506aa04a41309309242e4bdc0da805d265a030437187b30eae0a9c06380cf04124c24996837b84d20c84913837aa69f0a9c9a5c0c706094cfe02e80c10dc61ecc3ab86e10f821dcc36f87d10e4210841d984030b0a09ac137820906420a3c99f837aa68f35a46a68d2f01fe063c0bb534584c24c2409493438b8e4d0696b8d8aa67b1754231533b818e032c9ac533986a64502998c12904c24c246ba81b500ba4cc2999c261261236440948d75036a017468d818d1bc64cc60e98d5915824bbc1b381e4a65b0b8c9a84329a5ee4aec09482612612485c0da80d3019e032c02e844f08d611bc23e8afb08e20ca46f28ddb05d635840604329876200bc1944d618dc21f043b983b1005e0174210933908050ca609482612612485c97b81b500ba0b8c06086e10f821dcc0678d6103924ce41944d6182520984984921725ee06d402e82e301821b743e787691ac2366401d842107a1358617192f702520984984921700ba35840e98d891c464cc46974d6185c64bdc09482612612485c02e932d1ac234446a893318076497a996c12904c24c2490b92f7036a017417180c10dc21f0437a86dd0f9e1b1c067932d1afa00ec2108072a65b2b0497fc32104d14bde95d83f704c24c2409481b5092e48846c58de5023639347228afb1c3607240e98d3106aa36946b5818d25dd2ede9b38e17038e368a39fd1e71c0d0a9e153873f1bd207546fa473f854e034c5db923b0e7d2ede1309309054e375417181291aee0d5466e9217036a034c02e80c10dbe1f4437f87210ef22edc6f5918d1bda116c9ad8df90baa2fdc14a829308be1a6c28a85172463085c10a85f52281116e1718355001a003c0be845b05292ede09482612612485c1538dd505c606d402e80c10dc21f043b980d30196109c5db840307620edc9964bb781a616142c39332854f034c30e82a68e370a14213861580ba48c2153c71b04c216dc5db82a704c24c242db86170e3604a490b81b500ba1a4434692f7254a030497f86e11ada36441d587c106aa2f643b985d50c294a9624a92a4a5ff072438d82610b6e4c2430b82a70252485c0da805d01821b7437187cf0f661ccc3ab8b851bc60d541bd8321269636e413f82a305f90a9e38d82a725ef36940e48e4c854f017409482610e3616dc9848617176e485c0da82a725ee175495280c10dc21f043b98615a54a034c065805d0c1e0ca40e48d9d231a11bc6cd83b1077a100c2108d988653034c065805d1c6e46342378e2f07620ef430a432386520c8c8a042a7a42e052c15392f79b2248d60e48de2854f06d406380cb06aa1a6c15392350e421f4436f80c1254b4d0424b81c90d6149468c68e36a46b0a4c17a8a4a854f2fdc24a85150a2e030436f87d10dfe1c843bc82950526003c0058217042a0a8415282a708be05dc8a08471031202bc6684bb7a6ce385a3aac26126123764094921701a6032c02e8039041a004414883b10baa4bda38dc26101a618742db871b0716189c70d471b84c2034c30e85b70d1a1a440ec83ab246a4c2430b81290d1e1c6c9288d8b1bca1c94167821904c24c24094932f1b1606d4067805d04d23824190833306f635ac5db8754a4a304a41309309242e06d406980cf0196017430591df04fe4944134934f25ea00bc10c85d52661494609482612612485c0da805d0c16030437187b30eae1b743e7870906420dec300814b186e05cc0f2471b825209849849217036a01746bd8e1b0c16030438d91dea46b034c30e82f905ee494491a8e1aa4a30bdc17c8a3d05ee0be4069861d025209849849235265d1c6e13f86e11b621c6c3e0934b1abe1bd41908ac0a443494471884931c71335670b81d31abd334e36e80c08e4b0e2c1aa8aba8e3736c46fd83332695185e13882dd1bb10986069861d04c10bc690b8d75041e094a130c26103a20bc4302c60505d20bac6e146059ba60b9c70d42f185e2181472646119a622bec72246058c0a09840e882f10252374470b8d890c22378c1aa86170db7125424b86b18d6238da30bc6111bc6083c0948d89010606d406980cb00ba030436f86e10fa21f043908773052a175471b918d08de38bc1d883bd0b26185699e8e228c2304a46c48083036a034c06780cb00ba0a7c0178209043611bc6dc8e3704ea00e424a8253018216142c986dd1c5e1f3c36393628c0b09840e282f101be368a130c2f104c235a2129c25304bd0bc613081290c9a19040ea81d3068e357c6a88d5705e209e413a8d5b1aaa0a746ac8355257635ac30282570c1e2dea302c26103a6355c17882791ab64aec0948d5103aa357c13a8d55053a35641aa861501060b9c0e48d5301be06d402e86051ad619243208295180e1c842d287d1231a1b7c6b28495018118160e98261257618046b542f184c2074c6ab81d51abe07246a9864d0c820d1c06982f115a20ff466986150252354404182e701be06d4069805d0c0a1c743cd86e50d9e030422c8497254a3592302c2e706de0972178c26103a6355c30a81291aa2020c0ea8d5f05ce07246a980df0c9a)) (q (ReplayFast.packedGroup 6 0x7b42e785d70b9a174c2ea8e0f19c60c8a2ebc12904c24c2490b805d052a2b44002921900e5173e1908ce91c36472c56885d70b9e0c8a69ccd331a2222849a74d238312366c0c5818d1a8a349445091d725e636ca3b4c12904c24c2490b81b500ba030437087c10dea1b743e78709054e37646c88d59266622849a6437b83120504153812904c24c2490b81b501a618849ad8d9b1ac63774706818d05c634944509349245a36ca118c141025209849849217036a01746f183d306f6075c3b4811b05ca030436e86e10f9e1f0438486f5046235a46b08da2846304a41309309242e05041e981b500ba378c1bd81d70ed2046c17280c10dbe1f44390818902e608c47174769854e098409481d723ce0504069935b1bf90dee130814107a64c246f18129242e06d402e81d11c2e0d5417180c106f61b7c3e886ff0e424aec0bb800b052a38bc7268755a31a4d5a1e9ce2f26ba49421bdc18904c24c240a08de303a2385c17183550252485c0da805d01821b7c3e88721257638bc72682319b4646340c5818d1c6e353469785d523ae0a841494141825209849849217036a017495d92f70282362c6ba83d305ca03020a0c14125760984984837b0ed208c45fb875503aa376470d8d230baa383a3aac37b0ed208c45fb8d39257604a495781d684630dec3b48d39028206d4118875503aa4d9c9778d5e8eab0dec69c92f7257604a41309309242e06d402e8d430eaa03026a1c23106f6350a118c37b02e208c21bdc14106f51da63b48d3902824bdc95d812904c24c2490b81b500ba36a4060875503aa376e6ec82e51c351d5613093090252075c3aa811a9b5305040da86dd0f9e1c246a1932326cd350e37087c10dea1b743e787091a720a9c1308129036a01740eb91e71b2a350c6b0c1e523d22b026a1cd691a73050409381d119a9348e09482612612485c97b81b500ba050495d8e1b1bb20b9406080d3019e032c2378d61077a382a3b4c14102de08c41bdc1d9176d08c611881d506f51d561728de286f708c4153873f04c108c60c4814125ee4aec153812904c24c2490b81b500ba376470d8d9705ca062c0c680c11a82348436f88a123ae1f446d882a10d5e1c843aa4141a5ee4aec153812904c24c2490b81b5019e01741b2932d01821b7c3e886ff0e420f4c0a081c503920dec118876902ee378c00580fd01fe0a3c69982a11a7206946aa82a91a211da6130930906aa48d21bdd21706f605f407f8d6886f70d546f14231831204a41309309242e4bdc0da805d25764cb406083d3028207240e282310dbe1f4439086ff054e05cc6f1837b0ed24d1c69182a11b51348e06980c701961a3c05480af0036014c23784868ed322849a3437b819e031c0da826102524c2490b82a725ee4aec996805d01820f4c0a081c50392378c99f82310dbe1f44390836501a6032c3478d391a861da46ed8da90542475c691837b091536a609482612612485c147820d1b71350e0678261054e4aec0949309242e4bdc0da805d265a03041e98141006a031c0e48de3267e08c46a184251c7a136470f4d4382520984984921725ee06d402e92bb265a477269cc64d0c822c04672d16506810f4e97b92bb04c204a406980cf01964d142378d61077a35f20a0c12904c24c2490b92f7036a017495d932d01821b843e086f50dba1f3c384814119ca0f4c6c84ce5828204a41309309242e4bdc0da805d25764cb406086df0fa21c8437f82a7018e0d540bb800b051e1bc61508304865311c4235414182520984984921725ee06d402e92bb265a030436f87d10e421bfc15380c7019e032c0c4814106524afc3788355267e05f400580fd051e350c150805301511bc66c8818b1a790ca60a08189046204a41309309242e4bdc0da805d25764cb406086e30f661d5c36f87d10e421bfc15380c701961bc41aa832902fa489c0058769051e0a840548d2a8de308c413093091bc105060c4812904c24c2490b92f7036a017495d932d01821b8c3d987570dbe1f4439082a705da05cc19492270282001401c8d391b52345c378828e828308c434681410a7615740e993511b3e149c0b8812904c24c2490b92f7036a017495d932d01821b843e086f503164d6469984cb19c94d46118868d028215740e9853b04c24c24094921725764cb497b81b500ba030436f87d10e4205cc15386e10f821b8c3d987570652489c293817103121bd49a7935109d2367c672c23102520984984921725ee06d402e92bb265a030437087c10dea1b743e78709158207b41908ad11c8a378467285cd0ba60c8a0a0c52f02814d660c5933b1a654d4609482612612485c0da933b269f35646888d5523ae4bce10692f2a67701740965227831a36446c6820d05520a3a0a0d2bb25ee04a41309309242e06d402e932d018208c40b9817103121b7c3e887210d5e0d9406980cf01961a3c32581d71b46062c0c68d4d020a1da40a08ddb09b60f742378031091608248eb801105420edc1478dde9bb7031c06580ab1a5d1da6130930925764cb497b82a70252485c0da80c7019e015c0278d1b267e348a1bdc3bd08dd0ca61309309265a06d406380cf04320dea118c12904c24c2490b92f7036a017495d932d01821b843e086f50dba1f3c3848329268a489c6ef92351b224ccc11883d3a662378a118c3b70dbe1f443bc86af0dba) (q (ReplayFast.packedGroup 6 0x1b9439980c105fa06dc6fa839b1b450c8e2eb8e4d092a020c02e81bf05d6030436f87d10dfe1c843bc8bf12612378c2ea835506460a54005817697e3175c7268495010606fc02e82eb01821b7c3e887211ba22fc46f185d506aa083c14a4bf18bae393424a8083037e017417580c117e2189c6fa45918ba245022c7c5910b1e45025f8c08d0dbe1f4435786dd0f9e1b4c041805d264a0a6c14f8d2f0542082401a84558e02025c22a817182e20042194c2a506521c025f6c37b0736367a0cec19d1b810dee047837a96e303a4247437b893203dc1bd846e914b1804303925902e627ca3b4c11b1c351d5602e8dd31c6237e471282790076108403a4723811e011406b80e101b2378c14f802101aa12646f893251a551c0601a809a8763037c07083b11b391aee06483088baf4b44720445381c2124c38d4451872e381a208c0e101b234721e9c27904a50ec61cd8dec8283023414f80210d221a3c046829b053e035410d814086f7008c06a4261894a18720a0c0eb05ad04a6046829f005e1294237404581a604a402280d90282344c6c28afb0c3a4d12118d3091bc5050602280d901a6050493f8231039238dc0a082310392034c130861d1c9a4c246f181c71c2e0d540e2864d0c821754717837b1c8e2fc40fa81f717b22ffc56884f306820d34605437b8392390406980c716e10a9e2a984c4828308c40e4804501b203840f88e37028237d20f8cd2f15f639020a0c2612612011406c82310392378c0e38e1706aa07146b480ff257602dc0949217076e393469785d5028236e445081f1114908c602280e101be09846c9823123ce3652118c04501be036468a8d9f15f6367413093091b224aec6d285d51b2e08c41aa83b517ee366422a848517d908c602280df01b234546cf8afb1b3a09849848d91257636942ea80e11b2602dc09492171b2e0d546d181d31aa603fc0a08d8d04320b1c8bd414180ba00e410686bb05290116130812901a605040228d7f231a4d6c9a24045828204a41309309242e06d4069805d046201140e281c703921c8c1e980c10dbe1f4437f87210ef20dec9ad837b231a378c153876901fe05f41aa8e16854f35ac1538e1a86f7358c6ee8e0d054f03fc1aa817c808b08c40a0812904c24c2490b81b501a601741d881d503a61c8c95d804508a24634153837b0dfe1f4436f80c119d24b8c1aa8bf725de184c6d2437b82f205ec07f83551abd0a9e06982610282075439181292612485c0da805d06f6175c0604045a5760ec40e981d50462050409482612612485c0da80d300ba062420882a70d96463467492e301fe0d545fb817d0c261c046d291cb0f82063422986b30dea34c45608e4517d201148df46cb9b3648840c6927e854f062420892bb01a609840a083b103aa1c8c0e98231054e04a49849217036a031c02e80c10dba1b7c3e787d10d8e1bfc39087790d961d548c6876901fe05f41aa8d971c1e486499e800700e51da66af8d6508b64cf23aace0d06aa348a208d2bb01a609840a083b103aa1c8c0e9930906f61da21d8c26126120ec495d80d302821c8c08d82e5054e479c6eb43b1a5760984153814107a608c40949309242e06d402e80c10eaa479c08d8d3919c6463409482612612485c0da805d01821b7c3e887790dba1f3c363823107624cf46ff43b181a6033c02e83b1000e104420d80729a7305046fe4ce384c24c246eb47558dbe1f443bc87210dfe485c0da875502f605e40068de306aa383470d918d267a383a3aac1b5018e032c0c48de30d961d547068d97231a062c0c68e0f1a8234842ea804f08c211c4055475586aa348c3aa8bf68d97369470d91d906aa0a840be800b051d174e37380c08463050409482612612485c0da80d300ba08c40e281c70392385c3918de307a60d5406086df0fa21bfc3908779257638bc8c68e4d1ad2174c07f81768ba738dc191c52706aa175428b845b05260a5422f8ce70d3648c2118c14104c206d4069823103aa074c19187230d96338c228918d26b64b8c1aa8ce925de174a674cd6b092a3592228c1d303aa050409482612612485c0da8d9b26521142671d3091bba4d6c1bd47238e460b8c1728e0d26b6386a391d3091bb237749ad932c8d970c8c11881d303aa050409482612612485c0da80d300ba030436f87d10dfe1c84228918d26b6175c3658177001603fc14a921d1ad51b2e11883230bae1b743e7870903aa06d41aa93231b2d175e37087c10dea1b743e7870903aa09849848dd926623642228cd631bba383407f92b686470c8c95d84510ba74a946d2445184c24c240a0837b017e05c40b98189054e04a490b80d3018e033c02e818b031a114424a927f1a8e349c71388a123ae36d41508039041a0a3c39187c10d661b2c00880730762106c2084451831a02fc0b8817323964764698845908a20a841638e4517da0a4c6dd80450e46173e3e086b286f74a8c24a8de4864708c40e981d504c24c241bd83230b9b4cb46ed4323846207540e9837b02e606240a082a7025209849849217036a031c065805d01821b7436f86e10f9e1f443e086c70e121bfc39087790dea1da4691918d064636949b38d9d08b6175422f829308e2025415080af1a290c8e0b8852702e606240e981d502820a9c09482612612485c0da805d0316063469c933b1582132c190852f0a76) (ReplayFast.packedGroup 6 0x1141c183971b82011422d838706420e0c1cb83890736020c02e82e90b26030439d86dd04ea1f3c6ca8daf0e120adc0f24e1d808a116c1c18397093e380a39dc73b01811b2e0db8da288b7116c70880f700de0114365861d0ed21b6c706806b231a386e70780d51bb702349b4893c8db71da46e186490c820fdc6ed46cb88b638446e1806f0c92190424d849f1c36383222dc04508b6124429c86da88d71244022853500de05ac34892211c52023c2358afb22a645642a484b5035e38743658e2b0856271236dd2b90db6393222dc45b1a4a01bc3248641093a129c25586e5052a376c6e6445b9ba2392430e860500de46fc1fb918d08b6472c8ebc35526ae2fda8e5c06b008a23167208de301ee389222dc1bf0106017406086df0fa21de439086ff00de391446291cb01ee0d54107845b08ba22ec0bd828f08e202540c482a1015e34c28dfc06f0c9219042d28e2f1b9e3932724ce470c0a3924717917b89363902724c6490c820fdc2d28dd1037e020c02e80c10dc21f0438c80cd00de39342c98bf506aa0dd46f1924504c9391e24f8e408ee31dc471ec7d10ef1389604680d49c47023c2354e219b86373c3b44e1f9b7a4c9468c4e1b8ed2376e2d28dcf8b26180465d4dc59a424c946ec41f18c3a1da2037c1f1008a01bc29c4db99c2245646cb4db382d606dc93d8d9706720e1a6cdd1590736384268ac08f08dd33668dd80d480df07c414a806f03e212ac3b484a7093a19243208e1119b237c42db8dcd0b4a164c13c92a099b3011403781f1093a38441c183971c052f8e30392588c2336749548d6482e30b7c1748dbe80df07c4022817101be01bc93491592386366a2a5c327090317545bd4295893a129c714406f83e205c406f80d91a2a02240708cd116e20d5406b804500da192432083f700de14d46a3861d19b218442d28afb08d6367c6e684810a96164c14a844717c5351e03480d480df07c4251806e9a2b34ac8ac8d1499b30fdc32486410c3a169422f91591b3a36946c785d50d69117e7198e450baa117a668cd9322b237c25b8c73322b236449928d148e6734ac9928de0817337949928d3080df05c406c80e1017207c402e849d0dca38cc6f88d2b076e4c946f083550baa02c43e8877100de181c201406f80de292a058c6ff0e421de4058445f87ee192432087331b990a5621284211c4105c60f88045241205c2149c08f08de0ef4011846b0d1e0dec5b880d482e307c40228171092214e210bc38b17b1085610a8538826306fc0418130842b129c2558e3082e307c4022853902e20b8c04181bf00ba030436f87d10dfe1c843bc8d47016207c424e8e32841b032418240b186aa0b8c0df80830a2e145422d85d508be0a54464829308e217d4005820d042e0854150869b02ee062404a914119a2336402880b08f571eac3eb8da98fca1a726a3c1f1008a34ee29c86e5893a12ac722417183e205c4022920882e307c402286e51a8e07c40b88d239a46349602285389a474c242c7c49d1bc105c669182eb037e07c40228d6102e234942c78ce1a386389a2c7c1f1037e020c38885170a2a163a388c0452386371a2c7c2eb00ba0304046804505360a7c15082090436470c37087c10e321b743e7871105d601746708deb1b6609e401c82430482097c12e85eb0616163a692c2eb010606fc02e80c10dc21f0438c86dd0f9e1b1c1fb8d251b9249c46f6827904be00140384d258106017406083b708aa36fc68bc08d0dbe1f4435786dd0f9e1b1c041805d053e082410d8da7007209fc008807501fa10942108d3b1b9e13646e24455811a017402285930a72127414f8df104120f4a0b8c08d0106017406081f1008a0a74992829b053e0a8410481712386389c36f87d10d5e1b743e786d3010601746d98d25007211520b8c08300ba030436f87d10d5e1b743e786d31a2e00e46cc8dc91a320edc0b84d9980ba164c13a82529a2f1b7c3e886af0dba1f3c369808300ba36d468b83b7006a05c60b880969ac301146f08d4d893a14e2691c1f10dca01146918d47a3864882691cde5011a482c6e983650c0a06fc041804500ba030436e87cf0d8e23146fc82791a46470c7184d23808a348c2128e491c8a350e24e8d398a9214d2691c08d00ba01d401a80391a6249246dd48c58dba1f3c3638de5011a482c6e9931b1189347619391f08e3b0b741738dbe8dcb0114191c4ab0a7104c607f8327026107c62eb8323231a38bc37281f10e46385c2289233036e490a228ce4d0e3a0b9424b808300ba083c2288593266a094a391c1f1010606fc39141f181b207c2391ce4d05ca46347178497011e017406086dd0f9e1b4c68e8df51c822bec24c83291a5d1b962eb8e4d064646347178497011e020c6f1920b1ba20ba42c987230dca385c0df8d228e471c8c1914d23811e482c6e88d23231a38bc68e93350c29348e8c68e2f0842388c8a98e409a3b01145f8c37b1c810c8e19180df01c2368c5f88df499c7161c6034bf1a2ca381a39fcdd11c9a19243208e2f0e67169435ac593180d0c8e2eb8e4d1c6e12541918e170dca378c2ea86b50e3b374439f85b68d6b175c72686e51bc6020c0b584511bea09e435a92d314951146022845107051b96041804500ba023490591cf1ba20a7c1c3838305420ba4104821b06420e246dc827504ba1c7438a879b0f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x385c8c6849708d5118629c8e1686e70ff41b9445180060adc0378045033a0a3c14a8329092e12546cd86b086531a4434687691bca3934046920b22b2374c1d58da504f20e2c5294295800639147208497092a11ac8c68e32851f48ec6fc419da572000e15b806f230e000c007811b0b6e06740bd417da31a16920bdc601151502be02e82791b65003e8f3861c8007461c15b806f0106011402e91e900064c2430b80c10dbe1f4437f87210ef2114438d832902f638443b48e0d231a383c6ed85d5267a1184006800f08e205e4148818905420a9469080eb015d05ee14a861723d2020c1aa8bf7117605f40bd8755001603f40c4828f05420a94151927f1a2e175467091d686531c6c22891e9010601748c382b700064c2430b80c10dbe1f443bc86dd0f9e1b4c03787231c221da47158e0f011e2bec24c83291a411c8e38d845123d2020c02e9187056e000c984861701821b7c3e8877900de01141aa87550e4646fa68bcd4f1a6236ec02a8d248e471274391475597ee1804722471b88a2461c00193090c4e3792388c5391bc511468f4808300ba461c15b80032612185c06086df0fa21c8437f84510e22384424f862126b6161438d8e0c8e2301bc0418355117605f40bd800b01fa062414782a1054a0a8c9688d4b1a5636dc30e8055019202a2228d3091bc2127c310935b0b0a1c6c6ee4003a3d2461c037808300ba114430280c10dba1b7c37087cf0fa21f0436386ff0e421de438c87550e22000c7088e0d1b861da48c682791c1e490499e8585076a14cc705400380de0a1c14a860523d2020c1aa8bf702fa002c14782a524fe000c9488dd2800747a4041806f06aa05f4001805d04f201c2388c75523d2020c02e84510c0a030436e87cf0d8e461c3888e111c1a47746e1806b04f2345c2998e0b0076388268bc6490c821672388c7551a2e1c446e84d17a3d211443028d171ac1388603a841b082d35863aa845100de35848eb4d17811a39248c34755a3d2020c02e84510c0a030437087c10e321b7c3e887210dfe1b743e786c7230e01bc1fb91f11a2e1d541aa8dc30ed209e42c992408eab190432485a5056e01bc0418bf7117605f40bd8bf5001603f40c4860f051e353c3aa82a1054a015c6988d2581d602a268bc64108a219241fb85a500de3884037845123e247a4041805d0c0a03048c392091b7a345c6928dd09a2f126468b83b71b91482622892090c8219241fb85a500de373c90ccd251c994826037845123e247a4041805d0c0a030436f87d10ef2461c066849d0e46392614f8e49053547c6320864907ee16946e68dcf1c89114622891e9837e06dc6dc845a88a347a422882b704e2461c037808300ba030436f87d10dfe1c848f88dc306aa22ec0be817b0016062414782a1054a0a8c68c92671b4d47c637087c10e32127c02e827925d111468c3806f1b9a114470851e9a5a2461c6e68de11c220b9c046829f053606fc724c209054239220a0c49b028237548ecc5d504fa2a2a6d6c5b71b7e37e434886490c821a3c1fb85930b4a32ec5fa8a8904ea36b414385d5051237b45788afb05a5461e15b8df11bea1274692445184f211420cec27903393926041805d01821b843e0871900de09e48ef825d06420ff270dc777080105c63028171237136ce066829f0536082415091869a474b241708dbe88a30d5452142b780de011415b8069261211442488d230c3a36cc3b48495052603dc06a8613127936ce037804523ae366e8e1846a9a4712441fb849305260dec30e922085270a4c7194451856e011422881bf1b660e6c6cd845a88a30adc984806900de020c0b5804500ba1a442288d2307360e0c1c3838906420ce4724861d0236476417280c10dc21f0437a8e1b01ee0dec06a8089127a06bc2ea88071b3a063469351d9808a37846c88d5901ee03fc06a92a90112063468d4e498106017471e91cb05ca030437087c10dea386c24d8e489c3701745608d669a47114415b930900d201bc02282950c3a4764708876901ee0dec70d4295852a348c8eb91dd9c22126c70651cb9a46391424d8e309c7b378424d8ddc9a47127c2548e2888a30adc98480451a4638f430e853908a138f669182b7261201bc041805d23ce046c228849d0946378471982e5018238ac71e86de9a470adc984806f0106011402e8d230c3a173406086df0fa21de48e591dc9a470adc984808300ba479c2e680c11a46384424e8e169a471b7c3e8877923ce0adc984806f0106348c391849d09461b947158e32a3cf12ac72351dd9bb238443b4837b1c56383a8ecd30900de011429c91d79c5e378c726918d23ad472e36f87d10ef20adc9848045237f14e4391c06f010639346f187231c5638da724cac11ac538ae1db933c88a311446f14d23a612348c6f1445b837e385a15bc04508b60adc248861d0236125c24a926906f648846fed1c31c6d0ade22d804507060e5c8dd806f056e37f46e680f706f6187406a8dc90236023449e85d51b7937f622d806f056e187408d804507060e5c8dd8e2b1bfa380c8c680f71bfe0354046893d0baa375a715c2b708b601141c18397237601bc324864107ee187408d85a50b26380c49c80f701a90ade22d839b056e06dc3658e1d893a367a15bc45b008a0e0c1cb82b71bfa126c7014daf808a0e0c1cb839b1b290ade70e845b0236) (ReplayFast.packedGroup 6 0xca611880b9041e1814019841123c20ca42298de6865302e43028231041e00cc04591e1082201140c3802b01f2185c3268641068e000c2e386e5050e0ff4147849508b20ca472243fda5c20a84043808b008a061c07c91fb031210448f0805d01821b7437087cf0f821b4c36386f50ef21c6c1fe9355012e346403882bf25890ff6043805d01821b843e087190dba1f3c36982a10006171c13c91df0bfe0ff4129826308ae001410583270136355415f8d108e3701746ad87231b7d1b9638d92188067000c0228d8b0c2235dc6c08d7f1ae2021c24a8033238601ba019c27901c2000c2e3805d01821b743e786c70066354419385ff0e7500ce13c80e1000600cc08286ad1a6900ce035808d0006017498d80711ade00cc01d821b00620eec6be420f8172083c9848733008a1b9429c48b787160792399c0030b8e38dc22acde308a3175472643d38e6635aa1bdcded1baa17546fc420f8006083c03786e508a1083e11880b90c0a11540458045030e03e401591e10822185c29c80b90c0a08c422a808b23c210440228187005603e430b9289017208c4302845507a610441fb9221041e37d497082a106f50f4e0438e3686f709e41fb86410c92169402e8e4d23be164c92c83670e75083e22a808b23c210440228187005603e430b83f7244201741bd8de31c9a37b4042820f24e20f4a30bc29f116d11561fb92210006362c3088d811ae211540dd806f262a35b222ac087000635dc07084551b1102e605c861c88a737246b282791a39114600180450a7201ba208c04501be038491e841086f70edc24980870e3a011402e80c10dba1b7c37087cf0fa21f0436386af0e320dec944808b008a061c08380f923c201741078011006e34fc6998279064e47921bdc08b008a061c0838dd51a7a1ab46de40b98462000c022805d019a0344248849f095612a4228806f06f647840c3802b01f2041c14f8271017237ac7138d631a8a021c06086dd0dc21f3c3e086c70dea1ab409592ff1b8d02e611880cd008a0dec0c3802b053e09c400184ab00de127c06880b904d61614229427184e2185c6ea44539bc238cc6f8808508a502e6066804504620dec0c3802b053e041c07c91e1000612ac037849f08a2124402e871d0172021406086dd0f9e1b1c2288dcd1a961ab46f8437b8006127c6c242318006171c022800f06f635ec3b4808b030e00b411885d5118b383c23784991c2108c61bd82308e37022c022818701f2478400185c700ba021c24a85d51b7a3564193812b0dee1ecc37180c101be03646c8921f1a350dee1bd80450a720dec0228613052b1a4414a461180064d0a1bdc71b01a2003c984837b23c203340228187005603e48fd81890dca1934320826906420d045f880c90006171c8b28309071222ec46285d50c2123166b592a91b4922ee6ac92a91b210dee00185c7008a36146c5837b25ad1c6e00186e500de033400785c7008a181438d91cb117647840c3802b01f20a7c71e85d5118a46341bd8e28918b22dc228849b1c4d22ee6c2849b1afd1b9606680030b8e011424e86e50946361471981870baa00ac14f8de08e3701145f8800300de003c30280cd0b8e011445d91e1030e00ac07c829f116e037c06c8de30e3617546ce921f1a4d22ee24880cd0006171c6c58d711b024b5c043829d264a0a7c6b78d13041203646cc48b78922000c2e3805d0172021406086e10f821bd43bc85d51b921c8c6b2477980ba35ac3918dd281731244066805d017236f46ac8087064e030491792988eab07046b58d650e6717546ac4723864e04aa38dcda5243e34c237fcde50b2636f2309c0031b1111ae1738dbc852b022c8fd8187003e041c14a80d488a3000c02280df01b2367c695921f1b090ec697f812a852b03a407981b28527481c3634231800601146bd8dd90283022c91f40b9800601146c0923f1bbd01be0e08d6923c23622001c04500de000c06b80df01c202e411884111b2637c40448afb07620a4c08d85b71b5a36fc0a08dea8527127c8fb8cd8846302e400180df1b5d02e600180e101be08c400180b901be06766dc8e1681730114037800301c203640ce8293052a0dec05c80d706aa2fdc45d8d47093a4d5c022806f0006038406c819d0526035c14a88bb1a8e1274726429581720114037800301c203640ce8293052a34843b48dc315f6476470742b79b861da432486410b4a38342c98cba852b02e4143804500de000c07080d9033a0a4c06f835517ee0adc1fb918d052a17548eb91591b390a5603780b906aa067414a8dd2856f01bc05c8355033a192432085a517ea290c0ce806f17ee183c6e9800301be3694326864104ae38245b98145068d02e600180e101be02e4118ccd11be902e600180d901be2dc4118800301b2387c06f8b71033a02e4022806f056e1144717806b11891146324864107ee164c2d2893511890ade022806f0006038406c819d05261924320849b0b4a373c71742939be23844722873306aa2fdc72085d51c66128c149419da5a2067214ac27d1485067600180d901c2035c03780451be23844695873306aa022445b91e701a905ee2868556800701bc15b8003052a067408d85b7051e4a3413c817a852b000c15b806f0d221a34228819d051e0a54235835517ee184c7269159075636941c58bd088d7000c0ce92e30ed2)) (q (ReplayFast.packedGroup 6 0xce6019808d053e05d40224215864e37320f8c5cf0dad05d601580210c9a19040b8c147067e04e204dd25d013500ce3248641006605c417881bf08b6383c6e18dd90ed2470c2ea85a51c1a0adc2c98175180d05c60b88d7b259a01ba0b8d2cd08b500ce019800f05e20ce40b8821503e2118210acdfd0c9a19041a381f107ee085429c807483e3129c0f8421586aa2dec2ea82151c9905c619c800f05e2190400186490b4a05c467f8e0f1b8638343b4806501de164c2ea82b7180e05cc70b8dfb13e6494c03e815d02ae4a9a0b8c641001e19242d2833905e21934019834706aa05c46e48d651c7249c41938b7882e30ce400782f10c9a1904019834702e214e424e83fc88d726741b789ae88a70c9c6b18d6b07a61ad21fec35507fa10466e683271acd0ff632086490b4a2dec5bc85d51ba6162c71843b1800633dc677854b1a190ce600782f10c9a190401983471bb2377c6de8d59064e09848e18de28653011c03e42619bca336c32486411bba169437f8b79176a2f1405ec3530a2e145434d80af8ba2172c8a040759ba20c9c6b440458006342a019c07500660bc405e814300ea00cc17882610652470c05e80451c2e470c1fb82f1242e0ce4358835523860fdc24a85d511862fdc0588da30fa21b7c06080db1a5e49a421c80ae8673470c7264329817a050c32086490b4a02f434883291c1e370c70687690db6164c2ea8c0702e649544f9432987fa14e40b842f1a682052a130c075006602f41308295828e37fa130c6410066192403a80bd03e2470c2d2849d04c2370c70687690b26175415b8c0702e6495c4f9426186aa117c93441f1a2f638dc70b81719c9a0d542ea873e817b000c324864119ee33fc6828d0d06aa175468591c30b4a1ad468140338066050c05cd2d1016900ce019861c816b000c683407580ea1c42057c04701de019c03e40758b1e378a022c04505c60b846e1404588d63762019c6bb0d1a12ac34883a90006051c6854003808a00cc03a800307060e1c1c48321067202bc05a839b24f607c42518294816b02bc0018329006502be01986e5000700cc0228171011e000c8f08187005a11bc2518383070e49cc1c4832103e1000e0b8808f017201d405a80bd0066000c0228d711aee09846ba8383070e0a7c1c48321005e02bc23742618172000c6bb8d7104f205c48c6844f0066171c324864104c2046c2d2926d1492282c9098afb1b0905c602281710116061c015829f02e2022c0228187002e00ac8f080b90066000c2e382f102360dec1d8921f24264a5c1249278876301d400185c72562175495a42f1806601148f08383070e49cc1c48321064607c60458045030e03e48fd818923c235a49548da282e302e403a80b5017a00cc001804500ba35c46bb82790c2202348e7829f05420e0c1c3820923b501d601981f102e201d4178832984c216da178c03303e205c403a8045070e0ce4190838307124c24047839b05e247ec0c38329052a062407c84a511760b9408d42f1808a07c401981710c2601d20b8c033008a037c2298bed082101d60f8808f008a02e403a8187005a11bc24884a502e20ec203ac1f101724634019800300ba19243208d711afe35dc13c82db00ea046c2d284970b260bc441f91ec83e300cc0f886e5808a0e1c197838326121a44346861123f61b9438ac1fb075d1b96308804500660e1c036839b2579184600186110c2f4b446c24329811601140c380f9005647ec0c48033070e0ce4190838307124c24034805d07360a5445d80c9092202148ff80c10652354a309c387065e000c6bc41f18066193432081f108a6478420886038eb64b7c1cb834288a7038406f803300061d2c6b641f180660114326864103e20e0c1c383890642114c04591e123f6061c9398343031200ac07c8397053e348c45d4453806601141c180031ae20b6c9788d7683e307c401980030b8e114c301811a88a74ae40f8c1f10763022c022818701f200ac8fd818923c200cc02e8383070e49cc14f8389064222ec04280c10dba1b843e787c10e121bd40f2812b1aa507c605c803306ca000c6bb8d811ae20ec4248849503e10ec613c80031b02021c019804500ba03048f686e11aea1f0438c926f070d02e60198003008a19343208383070e0e5c97e83428067000c02280331af6022c0c3802d118a000c01985c70172370c9848dd90baa1da4118d2cd1c2d083e02e8329018102e60018033141a02e40dc819c817308c40198de9000635ec0458045030e041c6a084110d5a1b1c3e786dd05b6021c02e80c109221182019c033011e01141078003008a02e429c8d88841f061c016846f0932128c72040b98946184a03ad18d0006011402e84a50252345401683bd238a35f46bb8d7f1ae235d401d842101c209e403a86c70f9e1c5497440338006171c05c8033261218448f08755017200cc9848611011601140c380f9005608c420891e1265a01741078d651bbe02141d880c109220ff629c8e36876301a4194c05d0dc21f0437a83b0841f02e401993090c22022c0228187020e03e401582310822478400185c706f64cb402e8087041e0304248849523c5083e00185c7261201a402e86e10f821bd410785d525fe4a62107c6dd0f9e1b1c02e8d4f006e0a140384033841e02e41188003008a181401991e10652070403791c31ac5) (q (ReplayFast.packedGroup 6 0x14e41aa84a70647117c71441f18d221a3c169871d1bca336c6de8d911a3601841c5818d03e226f44c189af137e148c28b85e906a61a6c2c842178006343467c8cf30baa0d5410b428f8e3a0dec6df8dd526220a3c6fc88c317ee2f641b780b11bea1f4438b91c3253a37aa04dd2bb0d1e1a44019809b011a0a6c14f821b05ae0c8c073802101aa12ac1d8c45300890c8e019809b25761a3c348808d05360a7c10d82d700420a8438e81bf0106000c95c83230956035407283b119f50c8e38e81bf01060c8c1d880e51c8e03521d8c00319ee33cc93e929500c20e2c8ef4323800633ec07280d5093e37c204dd2bb01350a5621c807c80eb01d46e8409b81360c8c71b409b81360a541d8915908a7055c703443b8d221a340ab83a68763456402242958136127c019871d037e020c348868d07560a546de8dbf1b1e0d541c580e3115a2f645e884590182374436e85350f9e14ec38481ec852b026c24f853900e907c60df80831baa346c6c8818d01ba0e2c0f589bf137a1c3c22c9306833b1b8c060407580c21a34348803307561c740df8083008a378c1aa8df5033a368c1c580e317b2116406086e30f661d5c69b845300e90676346869107561934320819d06e6051c1a3419d8d221934320868d067e0e9c1b94171a4aa496a04dc3231c8100ce01980cb036a05c46bd8d811ae2021c03082e725760bc46c5829d264a0a6c14f84951ade344c1508019007e067404d80db170906760018cf108e635f48ad8d8482e300cc06580030c9219040ce817119fe11bc0f88dd9053e00bc2ce91551c2107c60b8846f25c61da430280331b864a7c707800319fe06740da80c7019e17540f8829526ce0ec421c832900c2000c67f80831a42036c06086df0fa21c8403e829100960aa46d843b182e2384214ac00319fe075c10ac1571bf505c60ce80330196000c32686490c8211bc0b88d051b9208541a38d65064e0a546ef829f005e16748aa8e32852b38e41aa860116f508560b88003052a34120b8c46f0c0a067401980cb0d221934324864109020d1c10a81c902e20a74992829f035e00bc1d885c70106000c67b8cef1a1a33cc67a8ceb00c20c9c24a803f031a036c4d6925f08ae26921d8c033019605c414f802f0c8211bc0ce80d3019e192432580b50b3a104c21d8261886a136a0b8c033042a0724326864109020d1c237819d018e033c0b8826108720ca41d8454b8baa48321d8c64d0c820d1c0b88691035e0ec41aa854b0baa2b444db8bd9163e4afa2a5cdd31b4a34c46b58327031a26721d8cde519b636f468d8d591b220c9c0c689a5133a02f44d6426182e2192432082610b3a0ec41aa8be30c9219042ce868f1ba635ac1938b7904a6121c2d8843516d90856326864109020d1c237819d0066032c324854b264a0a7c0178215008a171e2ce9154842b1924320859d0429152e6f1835500ea11445bd44ad87520c22237d2bb006510460ae855f0a5d0ec60e480c7019e000c3468cf9008e0ce6297807d056f14342af42618d1e122c6f083550822094e5bd8b7308ae2dba0cec083006606d406992470c3a4884302819d1c1e370c3b48e0d253e0edc0f88d5f01fe094c2ea8dd91b8a0a746d8803f00221abc3e886df0182036c5db42538c82370c069861d0ed238342c9800319fe19242d28691056e301c0b98e1713e637ec0e48153035907c60938cd4833b190401980d30c3a19242d2864d033a372471c927106720ec20cec03301a6187430286410c9216949109247010606d406586910c9a12041a3846f039212b40ce8287053a4c9414d829f035e0a84104826104a6371c6ab8d8f1c3e369c1db80ff031a00fc06d801103e2025a129c3271ac6354c6aa8d110b26036c13b825284c309842a585871b8d152e2c4826196f22ed40b989aa833b190432485a5033a09846e38dbd06aa175467144ad8c8219242d286911ba635ac71883270b162de45da932f02e64c940d789aa88df19343208481068e00cc069861d00ea11ba240c03303a60114229c1471c0d0ec61a38d65064e18045e2433983a638da130c32708a60d546ac419d84c205d61aa848082e3000c67c8355076100ce0ba803323863622019c033011a0a7c010800302ea33c407780d5001e362c6b88d811af64c9432686490c821a3c2d28d7f0b2605c41a38d51064e12b4245849d1b1105d6019808d053e0084001833919fe03bc06a817507ee47720bac033050e0ce46e2829d1b6200fc6e18061001e4b8c70780830c0a023414f82091c1a0edc0ba8d5f01fe06f400886af0fa21b7c06080db033905d6001817519fd0ce60078033011a0a7c0108019264a193432083390a9602d4077817501aa0d1c2e38e33042b1a3c2458d671c8a085425685ff24ed171e077840d00f9152e07b849b01a905d6019808d02ea0a7a19cc00f0066023414f80210c9a19040b883470672116c2a58e328b1f132c8a2454b8d1e4c9424586410c9216947228411095a152c6e644ad895a2ed22a5c5931c5112b65e2845717450ce6019808d053e0084007833901de0354256864b003201f48ad844309b511be32086490b4a37442378bb50b123932237c5170a2a39346738589178a2de42e885cb08c30d4c34d9140867302d422d804482e31904019808d053e00ac010864d0672116c0b880b488b703dc1fec49d01a9) (ReplayFast.packedGroup 6 0x1a3c05c83a90682060c580821785aa03ce0748308817302bc034800f02d6192432080f303d209a4137802f0172085c8a88231a5a2166a10bc00f015e01a40798269005647140e7816b03d2034c71b93090c3a08c205cc0af2612000c6828cf90172175468640f381e605d607780bc81e702d407b80bd86920c22057c00f011602f40e1818700560a7c00780bd23c219343208347000602bc04581c3030e005c00f802b23f603cc90f816b03d2478432486410d1e05d414d807d03f607c415f824d22b2456c21c857b091a16746f1824f042e4c346da8e391a4e49c41548ab4849b1a3c245824c857f05ac0f4868f25a2122c7198215842a0dca0f8c1f11ab90a6e0018cfc82eb0e7c0ab837300061a3c67b8d0519de33e419384570baa05d468692d10915050e0a18372852b03bc184428f8092022c3489312842f0dcc1e98457042e05d2126ce3306e60f4c22b8e4502ea17541938dbc846337842ea8e44842f0c9c6de85d51ba5050e22b8d5d03e205d205ec00f23c219343208347017a03bc348868d028612b210ac45702e907c61938dc082eb05d45c04143a55a02f2098c05f00c2355a05ec16b03d2022c0018d05017234342ea8cf9053e00ac8e28033839e342a007c00f00664c2403ac61705e1003e03a8dfb00ea08c400740af842a33fa03ac075001e193432080bd015e055c0a18341259e04c470440af801e02f4057843a817b003c058c1f1008902be007864d0c8202c403a80af0286055c1a08e09017a04c60988dfe817b003c05e80af81e602bc18440b1801e02c405c40bd801e055c102852f1c0d02c63258159029a1372057c003073e33f203ac033001e000c9848cf902ae375a007c075015e1a343488075075600cc984800f1bda36746ef838b06aa2f6471b92cd0c0238e2007c68d0d2201d41d5803300d202c4007829b01e202f41aa8217052a00cc03a868d0d220eac058800f053602f41aa8217049a02240588355042e03c498480690d221924320868f22b601f4221859b0af60a3c15f82cf015a12d429742bf8432093a147c6410d1a19fc1aa828f25d60dec2ea838b1b49093634893090d1e0b4c1aa86490c82456c2cd857b03da2f8c348868f05a637e46d292790e4907b610c824c817b03c4346869107564c2413880691baa37946c8838b03da10e41948d9119b61a440d780bd1a3507b69848dd51b220e2c6f180e3092a06fc90b8ddd00c6030436e87cf0e1207b4297429b806601d43468691075602c4984800f1bc20d5410b829b057e0c8e06380c90a710afe984868d0d220eac14d806906710a6e6f083551bea368c1c5828e842f1a3c024804724a6013495f848d136a26dc22b89b281634c240018cfb008a4b3410b40758066000c19180b119fe01d4058800319fe0ec415f40b1864600cc00180b11a0a01d415f80b100060ec468240b186460afc0199309242e02c41d8807581de4c24348868d0d1e0c2418283a900ea0a6c16a43b181de1a44346830908220ea2058c1bf261217340018d0d19f233cc24a85d506aa2fdc46180b10fa21b7c06080d701b633ac001930919f20d542ea86490d1e292c18285bd058e15f46014323a59a0afe01985d7008a03bc18480ef26121a44346868f075201d4720829b05aa0c1214dc0ef00d21924320804700fa0d2421c859b04dd094e254935a80eb01a41a48b00806700cc03a8d771b0a4b443138d8a8463000c0ab8cfe80eb01d401980af84621da43138de881370194025807c80eb01d404d91591c0601d404d9159015d07c68ac80b482eb0db4129413186aa152a057c1570169026e1d88075813600cc348864d0c821a341d58075015e37b471c8d9d071638dc0e9834708a102be03a80cb0d1a1a4401983ab0136193432080af03a60d1c098829b03e20afc1918d8f19ae364c6d28d531b1a0c9c139931d02e90c8e150864d0c820d1c1b9871d037e020c191838b01c64bd422c840908a3180497a44099ba636ec030827323bd0c8e3268641068e36fc66e8df9266e05d43008ad082eb0dcc28a851708a64bd2098c64d0c820d1c346869107561c7419181311b1e36446d28d53064e05d2098c3730a2a145c0df80830716038c97a845907a6017c06086e30f661d5c20485d50ba2172c66d8dbd064e04c45b58667267110260df8dd31bca0c9c69b432386f64c4490640af806602bc6fa428f88a22f6203ac03301361c740df808300ea37246f68d9d0716038c1478e3703e214e42488322851f37b46ce838b1c721a3434883ab1bbe0d543008bd880eb00cc03a828f015e07c42048e1d0a71114e2e885cb08c22daa204c71d081214e424e8dcc8813038c1c581bf010634ec24a853906470184046849d05360a8415f91df04e636da0f6c53b03d902be019809b064601146d18dd101ca011c346869107560e2c72680af0c0230da057c1bf0106038c030871d092a030437087c10ee61a3434883ab0716019405782951c8102be28a851719ce125403086490c82169471783b70b2610245eb8c450cce0d4c05743238d1a1a441d581af1b460e2c7268ce71a5e02f60c689bd135e02f44df428f9bea14e424e8df083e30234348868f241e0a6a03ac68d0d2200cc1d5809b051e01d410b806503e2022407280d5093a129c6f08355064507c603a8d4d0066026c346869107560a3c0d781f100ea)))) (q (q (ReplayFast.packedGroup 6 0x1ace22886b18b8e14fa1a2c51708a10cf619e86470689083e034820e8d5f036c92f46ad837248b2355c0850f8d1a6e6149122817306e405c468b83724d7a31fc0810e0115de02a824880e30174038407780ba01da039c05d00e501e602e807884bb19642bb4177810605da030c06104b90a46042829082f3020c0bc440580c61012201c0630805025e04080968803018c200440780c6101a132c06104c9097e030825e84c70184131412d80be04b2097c05f025d04ae02f812a88bb021c22e40998102026204ec08101390c7632d831c863f196c18f431b8cb60c6a231c08708c5185e3e487be82071f2408146138f921d22220c7d7088118463eb872a882b1f0420a46058f821bba301c7cf19a5104e3e784128bff1d9c3b245d78ece1d4a2e7c7670e8917363b387308b971d9c38345c78f461e822a5c7a30f2d145e3d18780895b1e8c38244918f721eb2240c7b90efd105e3f1841688df1f8c3d4446d8eb21e32234c79b0f4d11863d9878a88bf1ecc38744598fa21daa22ac7d10e25114e3ef868a88a31f7434544418faa1a2a21dc7db0d1510663ec868a882f1eec31f41038dd2040a008c6b700211056359801088271aac008441181fe017c911440b8cb64b92204c67123690f5e035915087a703c48a740ad811202b2134c06904d10ec60478468875b023c236426d80d209b2135c06904d509be034826e853f023414f4297811a0a5a1d3c08d227d0e9603584128273019c09c40ab811202aa054c089015101f6032807c8303022c0c0417f811605fa0c2c08b03090e6e035841486f701ac20b406f889e01ba1b9c00324e90d1e1e191768673012c8b3432980063432178c0031a090afe0018d02851f000c6804271800633ea126c00319f108560018cea83e3000c67841e98d921f443768118837f121426041878e86060e3dc872e82e30384356414b85ba038c1c582fc828717ec2434131837e01841938ac0816306340c7901f029e3e82057c06b083101d61d68695074901be007864d0c8201bc8f0860280df003c0378cdf001e48e41c3406f801e0e6c326864100de46ec1a181d1015e03bc03a808d053e006403e8149254e381a03ac0af001e1904326806f068607441cd8649016201d470391c3259a169408d814b0d2206bc09e92bf114a279a058c0ef001e1904326834323760e6c3488171001e0744077808901aa011c1cd86910c9a192432582c7027a01f411581ad026600c4055840b07ae0f3203ac00f0c821934037834303a246ec1cd86910c921a3c0d7807523864b342d2811b05e217546de8d911a3637740c68593101a279422d84570916274a03ac0750162033430e84548163003c1cd80b11b2217548dc92d11b3d03063ac877a8163003c05786410c9a01bc1a181d1237603bc1cd86cb010e37446f18d2f00c20b840c680db23fd02be14d806f801e0e5c55b838280671f3c37e400f806637fc00780331bf5003e00791e1006602c40e1864d0c820d04037808b030e007c0c1406f801e05ac326864123c200cc1a081e90d1a02bc34883a706e61164058808b0386061c07c921f010e1a3c09881f10e3a0854245915900de357409586f70f661b8c0608df501ba347a058c00f015e00cc14d816b0c9a19048f0834103d21a3434883a7016237ec0a1824d261209c2126c00f015e00cc14d80b102d6193432091e1068207a43468691074e0dcc22c8143051e47140e7824d06723652147c065030700ac13440b1801e0a3c032803323c21a3c0c180c700fa0afc96d80b102c50afe347848b22b612320c1c00f051e019401991e101161a4434791fb030e041c0d9816301ca01f4058c4430882121a01fc08101ba0abc01f8096806700cc0ab80b08067003c0018183006633fc0a9815d1c264c2c007816b141a365c0578de901c6383c043800319fe0a3c0dc805f261209c4034808b0d2247ec0d980e51c2201f48ad843908360ca47058e0d01820ed42738e1b0dcd00ce0c18069001e000c0198d0502a6057415f81cf1c6d0afe0018d05051e1a448fd81b301ca01f49538e36806702bc0c1930904e2003c019815302ba093415f81cf26ba368c19cc1c11bea038c1c5805f010e022c19c8185031247f219cc05f010e01a401580f904d20c8409586f70f661b8c06080e31be90afe00780af0d224c241388033051e01a404591fb0366039403e8329057e4a9c6d1432980d2124406a42bf801e47ec0c480af261209c4019824d0382017c04382bf01c60e2c8fe42bf80d2003c147869123f606cc072807d015e4a9c6fa424d810e02bc98482710d1a1a441d5800f23c2354c6ad838b057e09342498ce904a6358a15fd30900c623946b1825307a500ce8f0800319f649f46778cf303820e2c019800323c233bc02f808723f606240f2870f0f661b8c06084910a72342a0c1c00303064ab467f41838006192c0c192ab1a09060e00780af23c2193432083470d1a1a441d5818302ba19fc1a8424da3c2354c6ad81bb01c60e2c06086dd0f9e1c240f281891ad2073c8fd418386e605ac0f48459010e1c748f081310116000c67b8cfb24fa33bc679832703820e2c06086dd0dc21f3c3e087090dea02e46768107251e061205cc0fb025502be0578069001e4784045864d0c8202e40e181870056339413440b9815e4c24034800f23c21a4432686410d1a) (ReplayFast.packedGroup 6 0x1f4c3c7889902e61e1c44a4927906a33c4331852b0cae0224046808b0bde114422085c70f8a467c27989270a560a247fe8f5b031a150a5f6cf8d1f060634789483599ae0d3c5f6883519d233c62e1881a8f9b173c3e6919e99d333a46034cef8a5a149c4834ced8b722022674cce907420d7c675c5f90d3133a61af8ce58112023416982cd0bf22daa671c4ff09b53386185831c906b0d3c5f6883518893376044808b024206c266ac3610112022c66a4c458b862092434c657158221a444d8c4525f6173c22985231131301e2e185b91075300e15482a31ec527ce8bc840a906b0d3c5f68bf513e633740b985c3106927ce1508015004e300c4f98ce10492301a601c2a101860224046808b1e56300c7f482af060a3fea670c08901160aa41518f2c99bf3d2c152904a99bb170c3f94cdb85121c1266cc0cb01860c141c383aa970b02345c28cd9031a063c7c54cd9970a02240468f0f03163cf266bc0cb011e0e1c00749f3854227ca66ac201035d334e0fd8cd1824206aa65dc4570a313116044808b022e06c25f6c8cf17c62fb45fa8815185305cc4a24c07811202340458f271fd20a947f54bf586c2022404581fb035d2fb65fa8bed108e4a1c4414bf597da22ac013808b180e09a44238bf5046a220a603c2a118070054013824897db22ac432837517d92fd67f383271f5d2fc62de884697db0d7c044808d108e220c959822d04760b542fc895c97c7032c012813897b3196c4414705811a022c1ae8d730e092f162f4828906ba176c5dbc4910e9d2e16044808d01163cac7ee81911f012dee1ba889896e70b4c5b8c0c306112dae00a8027049d1e963d285da963f10ec580c6c30c51279e044808b13cb279c4f28f8f031e3d02568d1990fcd279e4f38fe0958317a44534ab5898a122a545c30d2341292e0398be50c7d29260c8818b1e6d283630b87e693e7030c18249e79f0a064479849e58316063478a49d3a6a647bc09549bf80a602b24dbc5e905121f4c94283568453089c1148654936720fc1b180aa935f14dc4d6c0c709851dc63b88462935703dc261424184ea082c120499d8cca1a7a3f0c7e10f85260e17c914c8da34be428d446d88da1b424b1c7030db202624afc1bd01fe05da4abc5c708a11cce06c80350e5e153c25f81890e65252e02181188dc310ac370493781f603fc783493580b200c217fc2ff06be17ec05082d29243072c0868138921f07341bf48f98a961fac3ca84910c021764319869c91cb03a405648c3a32e1d7a45fc2890c0242b244ec0a7036521f643e8a250b7a2d8a43ec5c30b72287a405c50f23150ea610283a88faf171c3f547a98a1e156a3d0c10702fd1e6e300869e8b9722fc3d087af0f62172c04180810f36202c3d48199022e145c46147b987c6138a3d4c79b1016149c49b47a1810e02143dc479b8f36252c3d489630d4622fc49b8083010e19fc49086410ce6132c44e85210f2a1e6424885d70fae1e8434c479b810e020c49b85230a3a1e54248878f117e21f432d879b12ae17ac3e9479b8f361f5c1f388e189b62316327857a91871e6c043808109c61f641e783e312ae243c2f88478917f1ea42848962917703ac26148ad869e1a0a1d4c55f0ab60ebc39583a88f7317744af479b8f72045c43e88ad0e7a4a143cd48ada5f622fa452c65b08751ee63dc88f8907f03ac05647df8616173c18d47b9926e13743ef89210a961e4433387eb0f3a20fc35087b91296148c29f47b98c8a1ea44b186a30d061ea44b19131069e1ee444e483f8cce19143d4896309e2252c35191310d0622741a788e106de1a823f1c5230a811f7e04180870992148449b45dd8bc617723eec36d06b51f5e04380850bc21f5a3edc5ed08311f661f384e2865b0c2c1b7832c8faf257c2eec6010bb91f56237877c8fa31e7429f47cf8ad200c23e4c65f233d1f1e2f684768f8315a42b380308f37020c042879a8f7f19848cf822f845e0e3a3ddc1ff03e603523d0c3610f421ee64708367117d1ece09084dc8f5b0be415947a98b8620fa3d3c4ff238d1e96248843a8f474a141ae47a1810602141ad88be8f3722fc43e8797861a0d723c6c087010211da3c5d319233d177e2b185de8f03005c124470b83ca1c2c04b477f80a602aa3bdc055049d1cbe07a872e8ef303640708f6687fb072407a83fc8ee7064404b429380761084201829300e51dae02380aa8ecf072c086817e8ecb17ec2464759819218723abc50d0ab11d5607b8304878f0f1c1e286548ea7109c2c580772382097a098c327026247cc03043a589360e923a5c0f706111d261ce86988e8b2f9404c473fa34e0e3239dc52308311cce23880988e6303dc260472f8a9e081a395c1d508b51c960ea91728e47041409c470b8daa1c2a390c4ab0c3d1c7625380ae8e370eec253917e8e330c341ab4717806a01c2389c18f02311c4624d917e8e1f0c6c8d8875d071909968f982648e0f031c1c14705a50a1f4a380c3bb22fd1bfe19083508dfb00bc1fa46f78c06480a37ac6cb249d1bbe0ea85308ddb0eec05746e980420922373c1710dcb00dc0f442d1893602ba166c2d10d2e0b32371c5eb088109763d2825c8dc307a403946dd807a1b7236fc0eb090a02b236ec0970db71b5c365c60502310f0622985ff071d0efe1e083bf0ca91ade03891ef08211ad619587470e79)) (q (ReplayFast.packedGroup 6 0x55469a44f58b460c9427a89509aa31f146a7d1b119c1246e19390fa89eb13d448d4d4b80d601a48474d41885e4452109c06b04263e9c032806b04263ea40338d2b0a92153c0b04d2b8836336a109c4271a5508461098211082d34ae0328e7500ce398c73685a31a5639940ad8e7309ce39c42a7891a9a57019403381d902c2140c0328d0b1ce9168e20d80d1018a019429d85a31a5613147384d2b8a760c946958d409a8f107c7754d418b46106c06880c500ca35046a2c4c51db535060aa85a300ca0344062841b098a3bea69fc5650af934f640981e311d51abe04186ae9a770b9c68e45a38b46106c06880c500d6109c217842d1a76131488a4d3b81a2031403584d9098a44322d1c4270b4534de8d8831e8b47106c06880c500d634da2cfc5a30c86167a69bc4c51f4d34d626290e31a67108486f46db83221b6a698cd311fc6063c7a14d318322062c7994d2f8cbe1a72695c4f709e224a2693c7c51a4b46c418d46db8db60262691c52324d53486339834b0ffd1c3e185870e9a3f0bec1c94d1989ce3ee2149c3b30525344e820827f20e1343613982751da5207e1d983d0864b342c686834f0a12344c034909900ce3f6c890832510623434067834d1a32207c19383852211346613c8d178e964332689c509064a20c40338d131fb23444033806b1faa01a47e1883101a203142c5827d107a19c42d084c30c9e46ba689cd0d069e01a4035832509ce424c88b850910623434067834d1a26207c193838521fd344e034806b212609e4683c74b218d20c6035806700ca3c0474384e71de50c9668680cf1a260c941a7834d070a341c44843259a1a0d3c0338d0d019e234c192834d070a22441b78fce864b234c6868d13069a20c4448887504f209d419383250e1d344e0678069069e0d34469838511220dbc8454d0d8a12342c6864d1180ce01ac06880c5098a44847ec9117084a139c4784d0d80ce01ac03490f321de439c7e6908509ce34343388673123e224412b88309a1b43cc03590e700ce3f3427386830d4a234c3a5883105f642e2685c0d1019e14da683c06700ca3a1c1938ee49a0b34148498587213934162c585892239340e068806b00d219c4680c61d0b4533fe303869c99fb0dbc8d48cfb871a33e62ff87ec913b0d8c44e4cf784f63a8267ac0c5061133ce13c8275209133c62fc858299df01ac0348ced8aca1682674c0130042093a66dc0d1018a13124edc9db09e627aa174c2e904bd336600d8023005200bc89584de99af032430f4cd385be03749274c45a36e09a21e5c3cb0ca90446088813897eb039403e4b7b80ce0194102816091f71a9c8c042d188920b4422647ab89c613441fa46398a0a46ba31ac5e311f618e431a87ab0bb123ee2f188f911f52b0634b81af035a013c05649578aca15ea49ec5f5012a120621d848108f523ee2918518868b14a41a2912487d70d8c2fd80a705a50f6e1ed83eb0061229e1b7838e9137196c4f948959d6241ec210907c900f25942d988468e0b1c14403883b8b8616bc42048078e0a20d4066883b108e210435285b10c4220bc3039169100d20ee41a85c50b66259447d851122dd1c163828835019a032c41d8671070e226c4558375112a25aa44dc0cd0b8620841ba8843112b187430090da90770ab444a85b90b86170441d8879105d225641a87ff055a211c2de85c512ba240443cc5f910d31594980484d8ce21ffa382c8250e0a170c46747ff8d4a142434142ad855a1ffc62288ce90230f9c22447ff855a1c1641a86a50e0a1ffc3404807819a032c29b90f68fff0334338852f11822324310860f21ed13ae3c184ea8e0b140441a916e855b20d438287ff0d4e0ab440385010d06218c06680cb0ce2218431083870c1e0dd486d4807906a3354065808d100e2044144838706ea4292403c835019a032c045880702e614e48044807906a2dec40382891279201e065808d070e4292156c7ff0e0a0ab44a288650bde335440a831102e6149c66d896a8fff1c1441a80cd019614c41c3837521b11ff61db92048ff3033406184c48fef009c13447058e0a2264044808b0fee334c3fc454192ae15023fbc1731136148c4268ac1019a032c0458531112a1e1c2a58d8708a11c1641a889919aa1fe40b9870510990ab641a8cf117ea0ab43fc889902e61c16046808b1ffa0a2445342ad97c620d467887fd17ea198c3fb8705055a24c42f78879011e02243ff8cef091a0fb42dc89328fff195c22984410b9e1f1497d919f022e13bc1028162855b195c044808d004e022c293817306223ff47978fb1055a114c2eb8359064e09a47f9470599e22f8c41a8bf50fee0c4432b8089002a022c2f087ff0a4e05cc22987051e5e3ec42eb82a906b23fb419392c11fe51ffe3fe8931040a1a5c3498cd88fef201c3fb8835011e023466b87ff10d2204266bc5f719d91fde403808f01121fdc66b85250ffe12341f68cec99af335c18886630cae114c22085cf0f8a102c18e8ce9233e08b408b880909de1374327857c924f12d42af48bf86ea22fa434c28908ae429a3fec0890116334c678892710d2195c403852319ae114c2e787fd10121fdc674c23d08151ff640385230cae335c22087c508a6173c3fb866325f6467c08b84ef09ee1f643fe4cd78bd22042434c53b0ff20d84434492799e2195c29589271582) (q (ReplayFast.packedGroup 6 0x38c12c4c039806337a669c08119a5352e06f81e6935f12744d7413185ce04c22a6c0890a991c4e07e87128573109c15c46358c0218d247cc5e311f11ea60fe87a8848300e41204773807a1dca290c4cb0a413516291851c8f1b17b43c646ab85c61aaa6a0c5230a850ba60e782e89a6b073c0bf4099807a02623ffc34f0ffd34ae1b791a8936703ac4d9472f83921cba05cc05f017118fe06c863e99eb1a8c8b441298106021c6c0918d1afe02146ba93091ae204a46c586490c8233d268ec185005a47ec0698d15039a003a68bc0cf00ca034429c80449a27073c0894bf5808e2fd2685c083010a1e5a67ac5930b4a172a636c087124a44a449d4c67810e02142ee49858cce1a724b6c4db0c8a19fa4a8c21904d9246e32983428ed747bc0394763876610123a4c72302d11cce151814a8e17129431046ff8bc617b42f58c8c8d9716ec36546f58b7616c42e08cca8dd7181c3008c6c8dd319d42b2859a8dcf16bc2e18a688db746242138d408da71b2c63585c314cd1b2e2e285c115311a2e2d385bb0b7231ba2aacc6b0b5e319a089c1132389153603280e522e5151e10582e700c1120e072876a882719541df839f8ada00c21cccd1304f23512174c4a30a690b2e16582e9130208ec4c242e9846a08dc4cb42cb92da25ec11e896e857f020c07f81bd24090a9e261844682e3164c17440bf873205c42138065017e019c2818d2b1d0509660c886e68427034430e41bf833e02aa08cc69d226a467a05fc17104260a9c1cc82bf0a9a0b2c28180bf01a2033c03285311df902fe20d815b0232140c05f80d1019e01940df85311cbd02fe009841b00460fd423880fb00d2019401e80bf0db63a6205fc0130836008c1fa847101a20314032805b017e131474d411982b603ec034806500b6120c040803d073e3bdc75c8e9b09260edc0dc819101b604642a386eb244a104c12c80b8873f106c1f6839e817f00f404080fb0372036c05f80988907106c06880cf00ca120c0df8d391cbd120e0328efd0a06342a165c02301a2345205fc6d70daa48dc241812d017e0fe4165454d873215342aa44838de6120c98f4555857e1d222a3c0fb0de9120e1fd812c882b064406d870a873f0344062868a87330afc69a43078726151c2e38762854f019415f82a71db50b2e01e808101f606e404c80db0dae1b4c91b84150c06096409541bf81a203140df42bf884e05c2153cd4b0836034406282a700ca084c08b81e980ce05920b8c2bf00d605c40f4841b0dfe438a15fc21300ce05c4032811702c905c60f48d1700d60e7c37483070dd207a41098d1702e201ac03282bf0836034406280130596350424184bf136615520b8c41b00d6350448d842f01a2033c062806b00d24244365817107321b2436a87332231246e2178f6e8dd3056c0f446e7855e025a372c2f907251b2e070806b00d2019c7e9909121fa09e416d8d588907106c0358d4109060ae21cfc39f19e90e860e08d3a8597350424282b8834f069c34c41e99a2e084c03586e5205e1b9c81481e912a20b2c1d041e980d6019c7da80fb00d2407401b8f4301b2246c36586d7012e0a84374901703d24c6a365c91b00d6019c7da80fb006e1b2a48dc06b019e007c0c48d1c8dcf084c03586e51a2e033c00f86e70312246c68ec17f1a61246e1098d170dca01ac3738189018a004c055842d206a121481946e780d6019c7da80fb00d21b9c80e46e59a3a355448d8d17042601ac0348067211e3f4486186e502e1246e6aa8d1d1a2e084c035806900ce438c8478fd101f633d41c4839712364aa2372c0fb0dc9355668e8213019e01ac00f8189031605fc80643a180d6019415f83a09aa7140c2af4d4b8426045c6a3c06700ca057a68ec41b01a2031468e84c49a8b09d48274d1d8426045c03380650a060582374c0130dd102660c880db0131345e032806b1a8a3bca389c03d0e25344632284dc9a0f00f436dc0db0db5336e2bd87cd8c9e13823a4c06b00ca351c77746ff8aa6336a345c503097d16ae73485931ced0e8667a83a10e9115de10580608aa3181c1b7899c8a9b140c69544f58b9e0c7a1cec661233d0e560a78558860f10bc86242e1884610a477442b9885a10bc88742139aa6109c10984f50f9a354c2a6806b0572355487142b9842613d43e68d530aa21534001841b019e01ac03480670a9e1bfc8728fd3212240dc06f81b9085a09f488784830d320ae486282db0d16347419090fd072a0e1215cc06b00420e742bb9061007201ac034909104fa031403886c70d92486c22a830704160a8415c8243216216ac17092608aef0b142bb46ff885e354a241c0d1018a120a2a8c54d00d63444873454d80d61a9c2a886ff1a2e15346834d1780d633d486146ff8d4e109437f854d19ea432237fcd1722411546213806b00d21bfc2a890930a9a352a37fd0e70a9a438a2a8cd570d461a9c035842f0aa21bfc3454d59838234726abc06b00ce3f542a68fd08aa344642a890369aab053c2af4d538f9a34d669a8d45819e034429c4d3580d6019478084231de534460a7855a8907120c2604951818a0c12178c06f05e11f3628184f48b471f3497d44f5842613d42d1841b01a203140328d4509ea055410945a389b2168a27ac41b01a2033c27a85371a2113d606880cf00ca13d429b8f008b47106c06880c500d6) (ReplayFast.packedGroup 6 0x33ce83b8ea319e640fa8b2c23508150c66590828916d10c5e18b8318a23b01a488e46df80a61b7a83bd17b22c90c6618c80309dab3b5483b82851d793b5613d827d1da928f61b783751479460605f882c8233197c08c4b8f97b60dd45c74b8d86da1a84976835a8c1f2e343078b8aa2f709fc1398eb0a2ef44ac018811f09b945be0d981b103de47128b4c653067d18261b68608a2cf07f42ac5031a1ae42dc1c59030a2cb41b46798ecaa2b70dbc1b68b7ca2ab184c3f341098212042c32a50918cbe42428a8c6710b41453e0e38382a27f443c836827d1d95362e205836d1b153e9e7d38d8ea26b095c8c8513185f633f2892c36d1339448e2928da4a23b019c06783830679443e13d82851d612c1e12b8b06a1fb140c26d50e5894e112a867c4d1218b0f7426d50c38cca32a2858cb03047a2d9a856c1fd0abd17662b185d8a14b14946d8509d8cea16727b1cf630fa542463338669175d41c667c869ea0c319c4493c6a30a1619fa368c66709961b4434e44b98d46142c49342b7896a0ada258c4b909620352820c7e51c6540d618590351b61355e32b8d56a06f13bc3d9503589de40d426e4c878a4a321a81ac1171ce940ce32784d11c550e7e2b5839ea05f18f428d50299fc21e1a3f0c65f0fc113ae27587c2a03f0f3c27150178b7a2a327fdc5f30bca2c127f6cf630e7937261b786011b913fa633384cb0da21a827f1ca730a4a2a1230bc30b0cde185a7f0c16b03593f763ff86451f1d0bd617a8cfa9fa711047dcc75d0dc93ed63008fb18cce36a27d7cd2b1f4f46946df4fa18ce60d3428486849f1f048428484dc9f1b180417c90ce9ad735ac2b185da9f1718042ed4afd8bc62bf26ddc8c3063912961f18e40879712941e58d14896f12bc25b4c8d9b7632327c2c5c314553e0e17d8ac49ab7195c6ad4f8185f20bdc5294f6f8946388a7b3c4991c453d8e3c7851a9eb714447a5c34f22dd3d0e56a85c51401281617d8a048b93014c0d8446988d217227a0c6011b1d3cde1a686849597053c3414a079e6e2b2c17d8a069e6f0be479b4f3d85ea33f279bc2f714a936a62208da89e63128c1d84f2d861639d257bc5650afd11d622b84748f17114c2e7831b0c6e1e2a571caf70bce17a45714af7990e17d457b4f2785ea0e3255ac089011e030c0668ab49dd3136c34988c49da717042e18a149d3317dc0908cda9cef07e40d980e502c139d632d91a09b3f367c2464e7381d61312738c5290d6539b622b86349ccb14241a786869b27364c8944e6380be47aa72fc6670c021a72726c45109e21ac2724c5c1189538462f18e109c8f1a942044ae98bc62ba2722c4f31b4634ba720c1210a0e138a6e8c1211ba138f632284d50cfd38e667d869e9c6f08d418d4e338c0234ba6b2c1171ac9382e2b28e0a9c5f099c715c5a10b3a38a6254917e9b0f17dc6c34e279b1e0dbc67d4e218c0219a434e4e1f843a0922692cd250fc938761f689569c0714247014e1b8a2245b270bc2351b7d36c63318db09c2711043ae83929c2317bc5824e0f87da17dc2b4857a95d317b42f78ae895fb17bc2f58afc9c1b013c0544e0b87da38262fb857a98ff14a42918c7e9c0704842714dff8a52148c63d4dfd86de4b9a6fdc23d0476281a6fccdf90a4a148c6444df9996614a46404df5824213826f8ccb90a4633126f6c23d0476283a5a8cb511966149c4f74b518a4614ac4f449959bda26542938b509bdb148c29589929bd7195c3c54de98a4625da6f3c11719c1379611a8a8e95532cfc04a8aa89bc7378c4eb852913dd378e296852b1911378628384dc9bbb44cc8d44b3d967a14a429589d09bb714b44bc4b3d990614b44f5499193222cf42968994932314a429589908fbf196c3ef4dd986de45326ebc2f52299375632d84408e1f0dbc3874dd384761c3a4fec23d047627f26e8c1fb0365373e13485a09b9b078c6c04479831e11e23e7c30b0cda105a1f8c5830afa0fc43e74dc999f6363a6e3c6750685349e693912c9b8b08142ad4dc3847a36fe185831a87970f241e544f589ea114a6dec23d063d36ee2f28dba8fbf1f7c2294c8d991a17cc2f88ae8991b2bf42fa8c8c9b7717a42f38ae49b7301440554db783c60f026c0c36f1b0136d62f385e5191d36ce07580aa9b63196c3c54d278616349a6d7c47d0932136c6d6c4d11a29369e0648d149a6f34dc8cf4da58cce49aa6d1c7d70a7d367e68a8499091d367606983849b3700b468a4d998cae19645b14d97817e23fa468c0bf11a1365632b865b10fd355e3308d569b13034c6c44d938f221f423cbc16b0f2d12de25b80d49b231a8c34c45df8bca177a6c7c66906de1a7a6c6c11702d606c26c5d1a30e312a2e32d8a8a9b130a7c0178d149b0f0f944ab4b1386de2c4a6c2c0f5098936063608ce09aff15946bd419b83c6066a67fc66519fd35f627791ac9af719c42cd4d7996460dbc5844d778e7a0c6a69bcd370f8935d667088c307251e4e18f91970f2535ce00d824e9ae31d240b34d6f8f2e468c20547e18fc2467a6b6c36d180935466a8912c9ad712443f4869e9ad30fc46b3c2470b012676303899c9acb08b418f4d6386da4aca6b0c5eb08a5357e05f88728ff702fc3fd4d5da5da1a7a6adc65f0f1535662f58ccc9aaf13cc3c54d558bd6178c5b04cdf83c6150249ec52d12791d4e13e875284b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c57284090b470f9c34989568b1b283435045478c0234bc7108bbc83eb07d41be807489ef0d240fd807489d711fc45d44e980da44fa1a2c66915a246a2192cdb5199a17c464a42658386022c07a8818813b0edc2498063010e06f42e9931f0182498c36a845d0cf205cc04e4211811a0224166881a82ef10c438d4119806e1b8205cd2090eb9008e841832721ad007e0119203003d008e011801f02ee02e427780bf023217f419240b9868a007c0bb821104ca13bc06880cf0a6e05540ad920b017e01a40338065023213a47e190231d7a02e47d144e980d6019c2c98ef320723f547d480b981be02e401b876a868b008c00f8177042213bc1ce87c3226602fc330865701a2033c29b806b00ce0c2c97381190bfa0c941a283270b263f521a2c06b00d2019c8498fc30b1a13a420b432580d601a4283882d11ee16942b282a78b7e23d2132c4ef073a1f0c89980d1019e14dc13284ef073a1f0c899806900ce4b9c08c8365067a1804451426580d213ac973421190ce007a0bbc01f064a13da00fc01f01a2033c29b806b00d2019c15386570cbe05dc3e487c322660d14973911921323f6c7bf920d05ce13a42c580fb038204ac1088264868b0a9c0bb801f01a2033c29b80bf00d601a4033911921323f6c7d681190fc2162c24b840701f607043ba917d025905de1538657042602fc00f806b00ce019427988f11232058429181d908920f8c1f3890302ee2472153c213003e019c03283251b2a365c0b081d91282148c27183e307ce24544ad81778be21d0202dc5ed0689007e06880cf0a6e008c1098325003e21d449489190a46016c4488177054d13ae8ff9084854f045c8d98d4f0fc905de48c852300b622441ba88b480b7016c0bb88b506da0d244694177a3661fac2e381210692200446981e30a85016e035806921ce421441b85a10b16247a00fc3251b2a0344067853700b6007c4a080d1019e14dc0bb84cb0426199c192811702420a9c454830b19c21cf4899878f082e1a7489485d112cd05de035806702ee3f32153c32501a2033c29b8213029e0d2469e8fb7207505de87984e721cd007e02d88310cce084c08b80cf00d601a4033801f09e6446484c8fdb09d213ac0bb818902fe405420886f9102e1f8469b82750a8d05de333821309e601a484c80671fb601ac88c84e909d6016c08b80cf003e04840bf9015037a03fc20886f3242a168c0bb405b864a084c43f84f300b604843fa405b90ee033c00f818902fe40540b9886a80470c94011805b042647e427988d300b63c048b58213004647e427984ef00ce019443a880102c2078c15381171b02247c33a88909f6f24a406880cf00d6019c29b8fb709ce40e2780c0230c8a40da358ccf9233113de2838d96876314a4220425ba1b6164c868405b89ee008e8fd80d1019e14dc32280c500d601a4033806500b6008c00f80130d62106c28391af21323f6c78091190f660ec4055817f223e3dec80a8087076e124c01a80d9037a01cc3639207244a180c201825b08211ac6109865d017e467c47987cb0a461ac2433c507017e23c227bc86723f6084c279864509de13dc47891af1206246429182a7123e19d4448830b1a22045c2f68e74a41b01a40339099064e3f6a904c74d10f51e1e0b987869de701ac0328ef30b263c0a6f0c1211bc10a9e05f88f10c8a0344062806b00ca13bc8d782a7017e23c41f385a9123921ee186835890e70c441954867a3f6084c43a84f301a2033c29b887300d201ac84980671faa1f8487383270692219a439c21310ea0344067853723f613cc034806510f6426475e84270a0e21ca43dc65d0b1621ec33a886709d613a4904520b8bfa0462904c0671fb6480e2838d5e89d71f8419384eb073947fe03383271f9947f606f81e5251601ca8fdc32523f302fc47f86450a0e0344062806b00ca46bc261844a906f01a403386510c860d0a109c213106d252618883670655084e1098948a2a31594035806922a125264a4806900d6167a4a4c5b31291165e2cb826a84b300f412c45d98bca1762732c6a51cc935a62fd8d68a3bf17dc98b454d83aa15323d4c6a30f511dce06d87728f1b14a43c6512f8bf2477a6ccc65b1b3138c6339912e823738c408d918d001d1ae602f86b887531a9c1d447d78a7e1f5c35051f78cb211028f9c525083147c607a92ca9b8b140c6e24dbb9b7646628f7c5e30bda32528f6c36d1c713bc6044808f09193bb615c8ef11dd902b607280aca3d7159c1f0857aa3d30db493550c38cbe430a8f3c361040206ca8f2c6750b41478e1d6800ea3bf15a4122857ca3bb070c8e251db81a6388c00751d9824207f4281855b0356344c26e42b185120ac2126c07d02c10856138824d042946fe18691bea3af0fb424751cb850e05ac1ad5189846a46224f9c52913e5364e2918d92a3830f8426884e0a08f1a540d94f5d86da3c9a601cc03213e3d741579046a373023c8dc4aad86de0db455651bf86da0d628ddd327035d09368e79297054a09323c0c02b0f0146e61de803086330c6455551a5805e00ac8e291f901a6468e68a800e87930f241d851a18a06138a360c6c10635430e33390c2865b19a4196519986da0e3a8c4cf271186102a778c41f1de1456e3228e2a862f19d418b8654971f456c5c7518786da2db28bdc5f5056941de51e931d1451) (ReplayFast.packedGroup 6 0x3f0406c803509260edc146828b057d0dae24987fc82df23b4058884712d60274142827d00ba030c047808900fe023401382ad119e05bc18088650512419485190a11eb2427c135842709260edc06c836b06d21614926416f81860c241b1816e855b032c1c1416f81120234169816d8bf22fc2058c8cf108e25ac04e8283050a09f40018027016209ac1348bf10dd205b4156838710ca17a4158872d232e05ba1c3c5f911f50ab647688830553102c8d8875d1b16358c1aa838c82db20540b6895482df102c441416d8a5625ac5ec85e30bfa2c7a058c815013a05b415480b102de0224046808b1fe23d440c6818f2032053c7cc40b1811e02240458f5701623fda154c08901163d547fa818d031e40740a78f9e82df0274044808b084e05bc6148f2882df0a2406c80351f86292a0b6c05d011e022403f808d011641fc7a98ff320fa419c06c803502da05bc24983b705160a34902409d85520ab404e8809100e19cc3cf89111a42033430d83870bab17dc3814387804e09ac06680c309860e1c42088e305f63b421c3c5d5070e3afa381cab507ca3bc22e8c86310ba216c73685d08bab16242c3908e870f162c77a42ad8552027406183091a42201a154c09d10123eb4374409d8e0a2dc404e426d9a622b9204ec09d01960e1a0cec089011a39540ce8e510546395a0cec2a505523a8204ec809011e022403f808d01160ab4406826d0fe222ac4b588ed17c6233c42183671d223b0c72c8ee11d9a39fc1458289051a037424983b7037a03fc04e819d240a115c381809302f109b6404880d055a1754430826d11c5218601385650ce2373a310c52b19bd1756404880d10aa2184136c0cd0c42009c13685d51f6d21860668621113e2584300836f1dcd2156066861d1afd210e046808b1d8a3b7c74945d58b161752406c80d10852146044808d1805203642a885110c20db406680cb003a030c00a807d0fee144433f86871f5a3f7c338815702a6442c4064861819a032c044808d004e1a4c34a86a305a614dc30e8d7f04da0db4438910b10c121c61b682f9217d214642a80cd0196022404688c910e21a4c34a86a305a614dc30e8f8d10a121c6061801500fa209428885b30cfe19c44604855855a22c4156888b10e2215447480cd011a187445f487191160c440618089011a17e416682d310e208b404d869510560c6c8da873d0cba19c43a3837510e6238a421c2ad108623b2156c089011a0ab42fc835f05a5210e45588cf06ce0e2400e80cb019a030c3fb884312ca0d445eb48438186007406580cd0fee18742cf4809908624cc4048bf0901b022404581ab101a23044f2889e90bf3c2c2ba8f1690130334065801d0186022400a8027011601f43fb85111eb60c2448686711272055c0a981ab049e217c5c2880d101216b43f9490d8186005403e8511011e02244938d01121a19fa49cc08f0ce202248c58687121b2434349848b1de210fc55a493390862fc4488c6730186005403e85111e6d243648889330b4e2432499c5a7128e25647368932922325344b089391cda244267bccf71d393ab61ba926a8bab033430f85d4910f0d54458836f110d1756013826d011e3adc04685d51d7e161c4b045d59d5a175475f48439fbe023c7d688431df23b042ea8f029d8302347644843908616f44ac4d01819a340274fc18d03cd22f606680cb0a6d217e044808d059a3a7c2de895910be0a2445e4e9f90860844144882497e32fc44ae4e559caa3a7c1578ec09fbf033406585389dbf0d5476f4fdb86120b327e1c45712893ede77a85891d693eb6066861c87e317dc1f84fa98a0a1ee23e6c3ed0f9a477a7d1c5e70a5a11027c8c63907c613446cf4c878242227263fcc7f190e32c26b3c5f907e6359a7c3c2d501d202aa7a1c569048a477a6fdc5f907da029c6cf8121238137961b6907123312f9629584408c7f2f9431f4aa7943a2d6411b8aa695eb37ec6f28af49e7f08ec4bf4f318c760c6a451c47f01d6228a797c20b04bf0b6c12f4f01890a1dfa779c0eb01ca112a75ec30d05120d7237ec0190df9387e2fc857c9b6b08b48ef4d9587da136a439c25710e5353e06f902a99f708643bd40ad808e02b21ded1a3077a003a65dc37506220d5a568c4cb1975283667d8a0d15a134f62fb85829a6f02348f84cfb83222b425ebd0d10b1641e2131c2e704c52e2e322916895cf2f5c1ba8b8a929319b412b894886f7126c1bd48a799f2229a572cf191f2206347c34ad19e7e062c7974a0d831e3f7a4b3ca0d12ce2a642d38a9c95672a64512823d141d2a8611a823716c528362e185b90b5e2a52500ca01161e08d45594a01847608dc55049e586ea27924cec04b1c3d259e2de85b3199525064ae8865047a220a3fbc7f701a91ce6142807883d707ac22f8738925300a41fa491f806a025a48cc0ff0259234e10e877a91770d840d748b5837247f2451c499098107c668e81f089f3139c27c487788624992435c3b70926100a433c03500e520de06380d3098120c6353850302d2156c0b084dd0692074c08847e1802e1f8240cc31106b11fd604280831e551f8601683f48f93012c12782490bf215ea3e1c6a30abd1dae45082bb04551c6e1108268894312841e180ae8de7267417d8cfa8dc31aec30f4661877a3cc22e8c5d10cbf2bac2e18a008ba33d0c50085b30b7a)) (q (ReplayFast.packedGroup 6 0x4be40a8006817b001c06780cb1a1e00e401d8f0b1e2e086413582690cea0cdc09b8820800f02f44048006817b0f0c7904007825a02dc0978225000e3c8c05e883a825f206c0b18f1f1e0a3c642738f21025a0cbc05b9309039e3c1c78a8f0f06aa2902096c0b704d2089478c80ff1e0a3c4c0ae8f1f09ce206c784820f145d03fe0e98f20816f03fc782838b016d03fe07f812f016d03fe1348019018e02dc03e881d25763c641348019018e02dc03e841b04de16140da8f23092e3c4c0ae8f1f09ce101c3ba917d025a03fc49b412f825e099c05e8f1105023c2c025824f0aca1f248e88f1c825f1edc1378f0b05023c4c0ba8f10816f393c0638283050a3c2c7898f11231e0ccc78280b722c63c22003c12f000d0f0e0e981c91e0a02dc784412f84d204d47828f2103923c2440480b6800f09ac2cb8f1904d20c842c281b51e3e108c09a8f0509ce04bc37d917d0eee1b342028763000e3c5c03b8f1d23a2393a14ec437068d083e190826904323c2c1378f13016e08940ae8f191e3e139c78e91d11e2e2bdc2ba8a7c816f02dc95d8f22816f393c06f80b71e0e03fe0e78f20816f02dc0da8e4f010603fc78c8587092e109c30a820f0506086478540ff810602dc0698e4f1a1e03fc01782191e1602bc14185990d5a46dc24a8dad1e3503fe07f80b71c9e083c24a8f1d1e361adc1e181b501a6393c8c7832113a63c5c218917e841f03fc04181b5041d02de72780b705ca0bac16f8f0f1e2a3c4411081d1039a3c14783829d0d6f3c2c01c82830d6e0c84134484783aa3c82421c8091c9d21060e88138817b03bc05e8f129077189c788483583760b743014825893e34e21ebc3c707ad20861df8934844b08647858225003201f440ec4391e39089611282211e1e08b406480ef1e220b34151881d086a15fc42f828114112076017917e9037055c789481586663c4a406c4a31b5910462088f0690130574789438b828e3c4a0f5c14b071606ec0f5409f86c6027c0d948079e4e230c71b47a189ba1ecc3d047fda222108477d47f9941a2fb23f9c7f317120dd45ea47f386de0db45bb47f195ce0dbc1b68b788ecb2ab4557837515751d7e5c3837517a51c160dc84e7025d1c0e07d86b88d7f12a405743078a560c1a30dc61b04fa09dc751461ba07e0a0c75845d583ee15622e8c1f70ab514d61b6836f16e9100e1ba87d682df100c0b78cf68a2b0dbc8c344e9942627f452b440385020a0c13b8eae86ff196c49e431d869a0cf2156c0ef051b013403e402986da453200ec01d0052301a145c61d0dd100a6014828b003a170c00a8027049220ec130882e805317e414682510a0e00a2146c01d0516170c417428b8b820072130c3e715ed06762fb819c84a30f9c4628ce280530f9c06680c3005206742618957015e11120cec3ed1de105b627f87d88237046c4858523120d046e2928529126102764538d2a803b007408d809d02da25544a28523019a032c044808b0a6a0a2c7bc90131c7e1d040ec818d19a220520b6c0cd0186130a04ec11b019a032c298816d023600744aa89450a4602740478089002a009c04587f90862129477887650baa20542f08251128236643a08f4f031a3fba0b6c01d011e0224244919507c625742dd8900803b02740668029015e0334014809d22fe391c0658409070602243498f910a0a3eb433886850d2a0274066811b0a6200740618015011a009c1a683090fee0b4c2ce8249051a1744327870304c2067208dc09d019a00a408d917f20c202ba08dc31d10ca25ac156835f0d4e02741fb80cd0c3a180408d816d0d310c7615688cf12d6335440a80cd011a022c14486010c3a30a480242ad81960e0c47682ad119d0afe2fd9148855b25ac14580cd011e022c30e860106da3864881900b055a1f94220851512890ab63cd866712590a2e2f1896a842317bc4c141ed8a5636da058c30d1b75027604e80c301620a2c10881ed061233920f6c1ed063a0a2c061830105060a1402e808f011201fc00a808d004e022c124861b209241447f5904f1e9241141358333065e124c1db842701b216147dd904b080606f417186be84230c74339869515b907b614582ad051620ac18e8673019a030c0448015011a009c412834d0d021a4c34a82bf06da0c2430e826b04220b4c6bf81ec863b13a441284e905161c143f988211056032c188836706fe1d7c11687f1063a279a3f8c82b03b21b0440e475f8516032c1bf84e9105620841b380c306120842382c31d0e0908464288210863b045c410882b003a032c06680c30fee2074185831d0e7a44cc3a38d8f232217f42c4859f10811c16410882b003a032c06680c30fee022404581ab03b220741858669147a20941c78de50ebe17f4309859f23221624420470381860c240b7461b818600540138301049205ba274cfdf0516007406580cd01861fdc13e80cb070a0234045906b2116221c7fc42bf819a032c0618089011a1a4c34a86a30a6e0c2416984e9051b030c184882b104a21c440d428b9a421c120b7c27d050a0a0c81e40b1919e02c40b78cd512aa211c4b5809d0506009c145826b0bc616f42e2895d1202361c44189170cb627ca145c09d108e09f44b5816f0516211c40386750b7a33b44ae428b80ba0334065801d0186023c044808d01161fdc5f1883520fe3d4c7f9907d20ce) (q (ReplayFast.packedGroup 6 0x1ede002818b1e8d1c0656b88a715a91b4e38085b90da51c0636586d30b7a29b22dbc5b7001d012e0258219128e01f406487b7129a1c043e4494d8096251c03e87590432012c134894d0f6d279e7b6911308e644324f2c081010e3cd24e9c0831cc50f2625183c8935b05cc7f4499f810a02040438f5e933313fc2714983a25613821d9c3b312b1258e27390c692c343fc2739108928f251c3db495980c6125c92643d580860f524aac1fd0665251e4a382190f93012c12785650f9104563278114929b0864374824e9293283c17c8a5c928f012c10c83e7049d07262af81c90aad25062948dda84db0ffc13649398c4e3b4249bc08d22e524d606380d3098924ce5508a4c926303dc262492d8d2642b2494c1cf0946366c8e2491f9ff62bfc2f48ccc923717b43e945a5878e169248cc5031b2902e60b580b8922f16f44bf49118a0e1ee2371c6590dc51cfe1b3873f129124363a6879106b218f489b490b85f6374a483c3bb09b514761b6851c9203005449440b981720e3a476c35102c523a667088e38e7a233e8998d2a9193178c73a48c582e63fb497d48c38cee0d4228ec1730a4e1472235c46b06da0dd44cf471781b21c5a08ac115073d23060f1919885cf17ac53a42e385ce0b8c83348bf845a358a420c18b2331043e087884091630dd48d448ad823a048c0184763836e1d8a412c1d5104922ae2f18f8a856317a415848a78a4a2b4239cc0e10e7120c61028830913f03dc378488b8d4e37121aac34d06a90c0607b8300842b484c10a488781c2353a433c0d910cd13ae24c84ea90e701a471241f5869207d23fac0810fe921c632086490c3221962d084a90c39218e0758f0090c317946b5478b8cb61e2a1d4c5030751185e32d86168f8f14a43e3485f868e4994245485b81ce1dfa3fec6570cb62d5a0dfc0e7037d1dde02a91aa8ec7036c74f4733837a2462382c55f0d26121a152c2a5123d070602f81c115011bee322891a8de71bcc3fe8425083a3baa379d115221a10ac77746c58a021a8c2ab46b7824a047c1cf46a5877647d22d1c5070fb1165e35b835c860f0c1c3bb44c783b2321a183c6a5060e131c2f68d551686165c59c885f0ec5165e2cb85b116c9165e3498e1c898f0c1c34987330df62d6c42d84c70b2e255c2d1853f0f3a0fb422084bd1c7d165e42d8b650c32181c67f8e4b0d89131e37d8b5b0e661c143e843078df60c1c26384bd16722d345ad8b430bda1ccc2848e3b0b2e2d52263c4c716521414379867e860f0c1c59c88610b762d82183c4a5060d218618383ed1c052146309832a860f26642638b290df62d6c0f1873314460bec1834733969a1bec5ad86a509e22ce45aa86fb16b6131c59488510fca1fac2e38d4103c626643998e408d4b1bec5ad852316a9131e3bb8b4d0d4a3d6c59c439d898e0e7242fcd550bda361c5a1485d889a1bb4225485b8df614ba428ccff25ce2d945898775869a386a399c3e70e091a9635287750fd633fc5b285090e651dd637d8b5b09e2171c29f852b1fba2662382cb611aaa47da37dc6fb16d21dd437d8b69124e1c12421c1fd10851bce339867116261bcc5b2484785f220ea421c5010f8520ee333836d261e207667c86a08e4738c409c411182221c8c26e481b87b2136a40bc5030f65205629381731ec5202608b8fe08fb715948ef47778df62da23bac6710ec7288c2d98b648de71bcc51147058e0a2ce2399c67111591c162e28a228df7170c51146f98abe47440b046f58c02181c66746f1893e131235bc0852525083e292820e86830d341a046ab86ea2b0a345c4f3073918561b692e68bb7044c0d545998372079a2cbc5231c9915561f28d3c8a3b46cc3f2874d0f2240bc1ac43c7878e45fa08cc0fd0231109e06989ac86d7021c1b544118186032c10344078bb62edc1ab4405809e36ca1f8c04f01550f0e3048b8282f305e42d385b114cd05e653485bb152903fe37a80fe8083010406d818d12c605e21c5c65b22990d5628883418ce61a1219bc52d08a50cce1b181ac850714b43ed42638c8a194c1a042258bf61302107c45711f2147205ec0690179074632291c6838745e470b41b5851232ea0bac4dd087a138209bc6930263121c24680eb015104b61b083aa81ff1a2c2aa40bd8432208205bd1b704d501c607b92ca800b00140388f1d093a3c82038c5391e41001e06f8072800b3c740038f0d018e0014727881b1e1202dc13b8f131e16057404d81471e3e10e40388f051e321dd48be80bc816f0014727881b1e1204c478f812d0df603fc78280bd1e3210e405b40bd800e3c343828847017904c60028842825b1ddc05b8071800a393c0038f0d0836110c21c843f1e3e3c6478b858b0ec6139c0388f20816f001472780c700fa006c00b809b23a2217c78b80d3019e032c262883707e2299c21486cb0a1e3c7a038c1d31e0900160038f0d04fa04b406f8f09038a070c0e38f051e0e3c54193807102621be48be8005102e1b3405b858504c504b60038f0d04fa04b2097c229053d04b679080071e1a06d40e981d51e0a34ec78a40bd864e3c5205bc077085a109c78e8f170a663c62038c1c5038610447824007800e01c47278815025901c605e8007038a3c2406f81cb1e0e074478a80b7018e01c436386cf0e3e1af409782690e36082410c8f0f1e161ccc35586f11e21) (ReplayFast.packedGroup 6 0x16e4102451d820e061215bc4cb0a4e2312102c5c314fa14742e188cb10fe19dc32b86d310261a9c10282b714ea17b454384cb102a291a477c5271359147646585c314ae204c543851d148d232e33b88cb12cd23ae2f691f291bf0edc4ac48cb8cee1b4c2e1887f0cae007440b84a51c82193c26984d1150e29d41f480310bda149400f84410bfa1f94697487f919621fa468c26723c9232e46485c30cee1b4c44888cb0fa229f2465c529094a29d23e8c6570fa122462798a7c8fa31f444488440919321fc409852b0b862234461cd5714f922b633a859d23ca22a6206861c9123188c722437d86fa0352446c5c30bc62a5a43fc5c3151d204e2e1897a9023204c40889c490eb18045cd484586ea46a40b9890d0fc920f61b18839814e06ba416c1730a4e20b2032c065014e1722096c6a7040204b2416c7d3250a4b6228ac51516fe14541ba8bca904f149462648218ac21372409c5270a5a312a408c5251385177e14485de90032004296852b189920064e3852913851fee2f18c688b931374269916e87eb1fec50a406589ba138c26984d107ea172402980648ff708f44ff45c98b920fd2062c3630189085e10b82ce8b4b193c32985a48fef0ccc36f47e3a3b2205c090850303fa138c2af855b00a6121468980be8f9f0c2c4644013802625323e5c01313051f160098936822b004c08a477780261dda3e0c01311591ade00986b6873f004c1cf47bf80262082038c01300e10c5e00983168f77004c3e04747802634da397c0130fed099600982648e57004c8dc4725802645da258c013096112de00984b68827004c20943db80260f6a345c0131c490ea600983a88c9b004c3dd43fd80260ff22dac0130e4916a6009872a88b7004c22d40d580260352018c01300611586009912a89b3078c68f4367871a0a1c17683ea869f08ec2b0830b0f9e35da0fac0c7060a07d2164c367229907a61b381ec818b17ec05382d48163080445d406b81d61302034c4ab0a6d019e17c89fe80cb47740d9402180260224018912b2189007e133909c8027004c058834f0026019c00f4013802621148c0806b0b7220e2009c0130b86365a009c01f016207a41a480b10d4e345c034806500260084062835f0d3217e41648826818b0314034806500260084182824919e50b2603480650592186a0f4c1e909b109d67cd8e6b04ea3e5a26cc5c3115107a628680b10d4e08145bd82b7022e04842e1887f122a204c18585ed03d1019e28780b100ce01941028166854f09d47df422f8f3e140468840d18bf24522067d08d0b16440205fc1ad136606aa058c0b1019e0d3406880bf045e211441c85a9107908be0108013017e093c062806900ca136205fc06b017d0346067867519de02c4067834d01a2256c2e1883881a316f405880cf069a16e442240bf8162033c1a68d97017e20b406885b511ed034605f867519de0a9a067c22f017e033c47f882d018a01a403280d109b30c240b740d1817e22346af830b105a03440098021045a093c6df91510e7a23dc3a39134845f01ac674822e873b25847e7422f845e01ae03580650a0e2042117c0b1018a01a4032830902de20e42d383511a0620f20f4c52d1ce905461b180a70bf60b5a067c8c3016302c40a880cf018a019c032850703d2059c090820681630344058865702a201a403380650a1a059c0ec81fd045e0e7419e86fb06ca136c8d78801071e0f9c48185ff123a14b42f88452873b08bc43a806500ce0544286816703d2076408b80d11b022242117c06500ce0544286816703fa0e7426c822f21e513660338fcc873b01ac032872f089508be03584e721ce1cbc871421387ce259a058c15100ce019428381e902ce045c0ec864d10fe034405888ca8047008c7e5415181a205443268d97045e084c6a380bf00ce01940b3812109de1fec478852b03c60e72117c06700ca140c0b3415183b219346cb80bf02a2223447581e909de140c89682130f96171c3f1415182a20f3c03480670df643f406780c511a10546068864d1b2e02fc03480670f8a0cf437d836509b207640a888f511e21efc109822f0d151efe0ec92d5022e357c1c7875d2362237c18f415181a219343e284d903b2019c034833d06ca1bec6cb8657017e23c40a881e909de1efa0a8c1d9017e03440a881211b2a1fec477838f0eba3e8c47e44d980ce01946a381670a0613640908213205a078c3fd47c580ce01943e28167017e22340ec806700ca0594475c11701a201a40328d5f1aea443c8c047c5817e19346cb888d0cc613bc8cf87cb0b8e1f140ec850304261f8e3f188f28f8b19346cb80bf111a198c277919f0f8a46c46a3811719c2357a46fc23b230123466fa82068c9b447432680cf070a034405f88d100d601a444688f506de45445eb88f691a3340c05f85a711ed209e1278cf28c9b33d400f40d1803e2344286864d01a2209c47548dd84fe3aea068c8d101a201ac03490610a16237c30f86072236162c84d464d91ba193447548dd89de209e468806b00ca16e422483e711b91936468906111be16cc41345c980ae1722323c6510c8e19343298c450b4107a603281e8948317dc1f68cda947b0f9c2828ee90cfd288e3398adc941b03b40ac828d09c527ce3228505238d253608484d70eed251e2b482190af91f2657a8aa68f6f1edc0c7818d1f25)))) (q (q (ReplayFast.packedGroup 6 0x132453a878f0a2e266454383cf08ae11e489c426b89fe09440b683e70d2611340a6855e84731a9c11c404b80960c1c2f188c9122a26442e18a1d1aae2862025c5c30b5e0a2c00f826b0c462454197804b0aa909ae311828b07ce15942bf822d1b0e21e457485c311e60a2c1f385c3003e1ddc1358a328eef0a2c2e185a3022e195c3c5831f09e6465c53788eb14f5188e00f828b0b721ddc2e188c30c4624f451a46238b72178c31148c3803e0a2c2dc87770b861bfc4618a8e922b17dc49b48f39b0e25023bbc8f3167915561f3826b146d11de23b828b122a0f9470485690aaa17dc4b08776922b24542e18941928225344ba495b8a46273a4a6c52512ed2506296852714e124564b08ae908ee0a2c1f386570fa644cc3c7891504d638cc18349158b86007c5178a31145a229c51c426b8cae114c6d8830b0b9e13bc135831a88ef2584145801f15fa16e423b84b5122a23ce47989970a562d62479c9410a0e1ee408b8d5111e6276a4a0cbbb0a5626a248ac915128224f66d884ef129a3cb248acbbb178224f45d544778b72170c23b88a992f614b453a447792c216e457e865708a2145c4548307167e245423b845716a522a64ad828b0cae25842dc8afd0fa644cc2e1801f12fa3cb408b88a9133125f67198bc092b725842dc8afd003e256a454c3cf1151256e32b87d3226625f46d8895b1c42330a4becbbb17422f047368bb292c30a2c4be892d12c125f64b0828b096a195c2e185b9152e25ec53a8fa32081258614588c90bf226b2464c5b91191256e2798ca318e639b464b46238c46330c7228ca2929b045c3dc4941860e2d645a4893d8c023912496c5f904a123ce2958527195922462b0881b8a0e1374283881b0f81209e2058dbf16ed1dde3bb824890232504539852b12e920064488a8e865f25f42968a7685170a2c19747d187da3a623acc5250a5232ba380c95b059d0a2e00e85c105161b9c2fc912f0aca387c8f58d670ac225341168ed30e021f42073c0e705a51c0669385c312c10a2e33b86d30e02170433b86d31c160a2c3ac470190021c02145c28b104e31723acc8f30cc617043ac85c312c237aa380c5c10cee1b4c70588110cae17043ac87d30f1e23cc33186770da6382c6f584ef127a24b43808ad8927b159457b84e309b64c0c8e9915a925b195c2e086770da6382c1e7898f0b82195c3ac84530b9e1f4c8998e171c6629aa479c5c10fa1238656a852515b1233e596852516611c063808ade918b233c3e948018aca00742818801102e47ac69f87770c8a1c9410c8e2a9003140c090880109c522b60b98ebc915328244bd893d14e9200634b81fd125a1b7c0d947d982d6024445d47d1803e3e123acc5e30bde2b7a37dc21507791b9e33b86d28a7b14f404e44a98aca00748f587590af50f7e1ef8e0880ab014402a81b28687159467683bb1c550a2e29485231c9109ae11686e6840b14ac3e841d18a523ec202cc6a7228d012e2f185ed1921007e1028059003e0cbc0b683e709fe338c37381d10ca61344168804b027a054c1a1401f840a01642818565003a007c14585a307ce338c091826b0ac10a2e2fc85650f0223142bc930309c5007e00e886923d61ddc145801f086f15844a6426b84ce22b202cc4a900b20cbc102826b02a6168a135c4a9086e0164197820500960f9c283826b03a247244ce85a3027a1bea1edc02f07b51b9e2bf864f09b512a602c832f040a10dc25483e70a0e23842fc85a323a6260a254c437040a016419783e70a0e09ac8e982d0886f081402c832f07ce15fc327850709b509ae2fc824704d615ea1edc02d0036474c2fc83da865f17043734059840a10dc02c83e7065e141c226432f8aca15fc33a804b19da22a42ce4059840a159433a801d00b217e48978e1f0af647ac1f68e2b0952012c1d6832e8f03159433a801d0afa2bdc34783f307c238bc47940598fb2081402c85790bee1a5c2f085650cea1e048e98e2b04ce4c0c124805109c613bc8b78d5b0b8220023ecc20515ee0f84102805915ee1a3c2b28675003a1d667158267095315941f988f2851745fc145401f8aca19d44a3801f095233b202cc2051a7e15942bd80590cea09248e989c4886f081421b85f910d215942fc857b0dd30fb425e4437840a291c2b289c71b0e130c3ac88ad0dd210dc218857f26061f62523c49b093e1ba24e3c4bd0bee34fc2b28e0900b2092400f86f18eb21bc24a6c7c125a91dde00b83f30eee25324e2c9471c55263e5528b2d127a263a3bbd1eb003a15ec32786490c861dda4e1cf7b202a063481d43db803a0f6c3dd857a93670f9c72049ad87ce141c470498382aa054c168426b803a09ac09987ba92c329842798a6492b736e4169426b8ca209aa4a6c01d0b0615f41f987ba84d7190c1358342926f00748f583ed148215ec2b487c084d7251c135491d8192034c10349159552265a483c36d1b4917c62f885e519210ec62f883b092070d846e8426384c602da47fc52914ed23f609d833c89c3140c11c415f82be058c2708507051923de0c7901491eb0bc410a48f38ac20c5a024c3e9089a0124271432f801e0cbc14d43dd91e2137426d83dd0f8123c626885610f820fbc27148cb8ada232a35bc64f0d6e1372465c64f0ad61f0426e48c58cea38ac8f2887f89a2241a3bbc77709c1204e0ea80d4840b) (ReplayFast.packedGroup 6 0xfd20bec3cb02f90ae617083a5057102c604880b0954f0bec1544aa3846e28ea540c22d113513d632d84f4940704843bb81fd0365275e09091a08f7313fc3dc49638a123e3c3228684873343344b18fc6854f0a9c1cc8a0304e6275c2738e7a94073a942738e7887330e6413f82791a310a9e54084e71f760a9c73e46578cae280c17c8a508caf0bec32b4a8193ae413a504c49f0c3d26a627f89a888cb18642978464881f0bec17c8a0882bf15a43118ce282670cc416b409fa25e103c2fc91eb0c4600c408e813303f6027c0af4a498a0a46b23dbc7b71fca1edc5248f888b07136c1f087c0881f44bc1af85f9048e160c0298124859b103c16645698bf215a412285808c47193c6b3856081cf039c380421d843a188a53bc503086e15841f084da94df04841f691a094971ed437a86289483149c65c4a3d8bde2aaa1efce0f07be1f045204a398cb6287a4cec4a50eee26721d8c65907611d7e961875e945b44ec0894a0d894a37e219ec23b046e2a92131c67304c60cf23ecc7430e7a060c94282b50fb221ea4fec17316ad253686186a091fb331c2948c9291d719642f5885f8cd6181c6d4448d868e217c2464623845225322eac8eb0baa239447e456f8ade188a222c601060d026e5fa809b01e2123a0a1c445028512261e98488813f048404f499d89fe390409083e9133926968d8874d101126660178d7290134bec404887a91e336fc183480d8a0e23c440d417b896a0f8c0bd84ff19c626642af880d034a1222454c8a90a562692461c8c30a5637a24d2c523134927ee7f4818b013927ce1f484e28bab23ac2ea48e58a4623924e9c9f314791436283850c895321a425447818bda39c2032c6671d59013e1b180648043013c010426184c21e021a7c65b069d06f60de89d2829b053450647d78cce1f5a020c1b7008127b617b82b493d747444f2c15309c5271e2b28e1e933b07f447681b292830bec4ce47179282157a38ac36106921c521cbc00f072e0a6a37cc57d0c921a6231fc5e30bda27520e2c63f0e2d05960b48165038a04e209ac2671b8e2e2c09a83828ba3277c5f98845175d07de0fb85d103a61be24a4c9c71291278e6528cb9199a229c64747058bc61c12046c08d0112030c7ed49db8f722ad42b049d787323ad41398ece938f0bec4e343b9877225624e7c5bd14f10cbe2de8a9e80a3014419749a7934e3f8a4e3c2f715a527162f685eb183d0b9e2f682e6937f29342de8c048ca319444f4852513ad19462968527190104563288114936717bc2f58a08935b045c3e549a98f4205ea222c4a10889269e291852914e1267617c89fa902b17bc2f68aea8aab155440a499793ee14ac664498f8bc635623d0d0e510b9097632c825c8ebf1e8424345358a6a1d7a4c1c5f31a4525f626e8645206525e64bc837506de2f324bccb6f06da2e02428c91d1b0909b62358515078609b43f845878b12161c84446098cd21a7c42887e687870f0c1ba8609179d25367c382ce91fb14ac63c44658dea43da1e6caef15f22ae433787d680eb23f403a42cd88ca0f32097c12f05990ef6347800f077a2532498c20d126120b64168bc8885b02548bd42e1885a10bc2148eea85733bb415c82e092eb399c1398e68885b44442168efa926f24dc876482d999a27dc6058cbf0cb220b24b0c9610b12162c8744961a0fa161c843495b80360e6a46ec8dd1a1a3aa413c905491bb41d446e9042929b123c7114005806e00d40024941893a156a49ed0e31a663b6a49bcedb084a438a034d2bb00d1023e047848891e703d426147cb8f961f32476c9bf107e0c8e19185588eb31d6463e8523190923ae29485250a5a27823e5c19d07da17dc8e08d9f00a21f2c7a180a9019203ac68a91948b4704842d148e58a4e14944e748c993da149c65748c392f2149c5424841a37e210497d48a9934e149c5d847bb833a1f348ef811d02461eea446c3cf090121e6046808916e520d63e683ed1e86091c3e541f9811a022416a409f83f2027a40accad0a4e27aa400c19d1e8623c46ca47ab899630423d0c4a1088d1e2e2f18440849b09343bbc6950fc5168e0fe83630366028c44e88170a061eaa126c1fd0242140c2d181ad09c624841f98e7704991c162f58a968d6f08ec6df4677845a1f6a331c22d022e1f3232bc2f7158d049614f82d4823f1f348ef8125023e06743dd462393fa13a411b8aa28bab256c4e643c5878a136a23bc50308ed0a9606c82a489c31a9c27043df8ace0f7a19ac08313c9043e19a810e86d7018c1b545b981c620d20f5c0e303d516be08987a08b4b17ac2f18bc08aff19142d240a58036029402b8d9e8aab148c29589e28a1b1ecc72086b70c8a10d42d0447982420cca145d1550f35012e286804b0b8616e400f8a348097143433185b9051611e402584a50dfe15542bf8dff1bd515fe5ac8c83214a32b22aac50d08f2170c2dc880088f30a2c00f867709fe012c25281211c8207f423c450d809626cc145447987d211dc4768921022202fc0e985d488ef0484353919b23a220c2197c2c711c909ae265881480970cbc0258477051619dc135887c8473143411c432f865e012c145847708f2170c2dc826b115111e627f83e30f721134222918d029a1c12197c04b0b860a2c2dc8477003e195c1358a35111a2a5c4bd8f2d206a24f43e98451022e)) (q (ReplayFast.packedGroup 6 0x41fc23384b1230900fe36486d520da40fc12c803f1f3a06240c68ff3020e34d4842410d81ee41b416f80f11d6201740758f53006a020407a901b01ae370443b907d092e0d648418425000e1b1c36486cf0b72180c36a86bd20f206dc0dc8ff31f82043481f803f055e076c67982fc821b03c407a8169021a03c407a80c701861d24087833b0f7e0efc10f801286b342142a4918486af251c13443118cda0dbc3038e38860b18043448357080e175c31987ed0f3506c60d882870f2d0ab6432859c85530be4387429b8ce219fa007c6490bf2387c2bd83e5001e12145fa80b4801f1a4400782ad2421003e154800f11ea48a414d42a988fa02d202cc05918110a8e7a186231231054644e8d6502a102e605c811725f61cf48d892850eba0d9c38c40b9814e0d8c44e81b103b202e207fd2fb0cc6102a02cc05916cd027e0b9890c80b3016462382a905da027c2058d8b232e0a1c1828c9301fe0fac151409f8552016462380ff013e0a8e17c8b02813f0164623836d013e1c641549285045a0bb432d815119260d6448d409f845a0aa414382a3160603fc062809e85530164623836d071a17fc154409f80b2311c1b680ff06c60c4404f85ff0bae4664155c1d91011027e02c8c4706da1fb437a809e8553196c02c8c4706da0e34154875d045a46c43a692fb0e32045c143837308a60aac581840f1926179c667440f818a03fa1b9c287045a03fc1b980c521621f34665437399260d662928cbc8623324c8cb830596ce196c2f691f3197903fe02c8c4706da2d9c4fa88410fda2532074c36d014e03a43ae91b10e9a4bec6c6887a81d3466498781d905da20e40a8816b117d027e861869e80b33024182805913ea0dcc04f8bc701fe178c667405996ce333c04f8bc706ea196c07483110bf21bd430c85e30ed203fc02c8cc70a4632f2188cccb199e17942b18659013e2f1c18886f50cd20dd434f87e50e6a1ef42ec8cbd0a2611021a5c66906ea348a0b2c5ef02c90c1632d8b6682cb385c11a8743030627b207fc66906ea1bd48e640e99606027c5e38ccf18121bd43348164813f103c3538c0906962d9c186865b03f62a7404f84f706ca03a4581847902d64acc1ac822d0bae054464988fd0bda114a074c30d046a38dc17b85ef0fb1027e1a581fb06920d844b28121120606b40748a2d060a378404f80fe881f0d2c1a481fb06c20ebc5b3840f05da10442528c9311fa17b46ea8a4a88232a742e28c6e881f1f8c1a543bd8a4611442a0854b03b240a21b9c52719790d2e5b38ccf0bc630244fa865b195209ac65e433d94fa0cf4547834b12f614ac3f287051baa287a1a5c57f151e29f42528a6709e20cf43f585c7098e151219ece5f152d0cae0258b8e86530dbc51542f1854e2372147cda3130909c624e88128493169c587406f80de2aca02ac055049100b66f6802c80df00b45508ded155500b654c8aa115fd006e1a5887106960ca400d832b005a00bc13882f100de1cac1b9841f051d09c600d832b067a09c21a5c02f04d10ca600d832b005e1924320826910e20ca42ce86ea867b189c194432b97ea01f406480f1237a0ef217ac6710d010ac6334832b22aa46a2145c5650ce2463c7154255829a08de3588614829b053462b85b314c105360a68c550b7a29820c3c23b154d04d617b8134829b2cbc2b2818715ae387c530822d029a08dc62d8d21181e2a9c5ee4237803e05320c3ca61029a2cbc17b82350b86316c6908c0f05522f720a6c14d0bfa2e4c0c38ad70bde298417b8b2f1c2e2c043a1418794c217e42b2857b225e170c62d867104d20d0a0b2c1b506ea35720a6ca61029a303c62c8b2f009616f462d8c55109a0d2c338856517261674185825502ca0dd45ee41658cd20a2c195414d98b22cbc17d85bd18aa15945ee8aa7026a08b470f8ad6826b08d4158818722c9039e1b782f51e8100562848855082200540ec813508123ea470d86930d2a138c1aa81570b920fa419888910baa0534099821b01cd05362978c8d081e19641258381029a1d9483b82371d560a1482b414d8496417c1e083ca826b215426991dd0a121044329864b0c8a04d4027891d078e3e840b28145123a3614297914f220e14542358535078613c47bf88f71eed04d642a852f0822092c09a8381081e053419e851520bd053642a84d10c9e19140a687111b0a127c2cd440f87020c0c29787f3081e42fa0a6c13502ca142442a8645029a1a5433f414d82ae1424329864b0c8a172448e83c70db504d620888550a120054329864b0c8a0d34511813513b61a541ee814d0b9212f448e83c7126d276e12583030a5e42e482d833d081d15fe53a8a97151e39b4543440f881e15fa480c6590cb62cd20b2c50909a605340b248558c8a1e7a397c5eb0fe515fe52b82f71599104600a850901971344322864f13a638ac26986530c9619fc2718693017a34fa00ac6530c961914066801513a60f1c42a4015819a032c061864b0c8a005483086a30a021a0c30e857f069a1cba00ac015004e104466e8e030a121a5c34a840913b62402554ce511cae09cc72948418bfe173c2eb88408d57091c12280308aef1aac55c456f8ade0a1413e906e8adf3b3413d8eb289d30dd43eb448f85b609cc2bb43f58d26123a1e5c56f09d22c9411a8acc874b1a543498303156e1a2c16a433d867a) (q (ReplayFast.packedGroup 6 0x4f409d8bfa827b05a40b389d3180104ee0b181690b7e300409e8e470275058e00f8c0102d2058c4e98bfa82d329142e28bde82cf170c52241638b7a29120accbfb02772dd45e9853512162c6a073cb7517a615945ff8f4101ce1f9455f91b10276387a09ec5a717f904ee1168dbf1635049e300828e81af035c55c402985f600a208cc2c5001e33aa086c5670b01042e561836d15a504165008a1113f208f451a40db8f92078c1e540d795462f0a06ac289060a26da062c7cb07da17dc2818123219e2004054cd9f0152369c098409986c6029c0d880c48113196c0e1407786da18043338e3880e30be417b8a1280a3012c03786d3123e01dc038805080ef21f444d89be80e301c42de8077133a25fa03bc527151901c6520899d13e101465068b50808329742de8c42807f3a2c7f382791fd500ee18b8c44806f181c9504033a10a42040199159203500d601b8007800e4a2c6a54033808241fc8428033092641f4840809902ee41ea019d0810066420c01a842f1d6200ec8e8907a807700cc8418429006b035c843807720f206ec0199083210a010483f808700763e7401a803f1d6200dc06f8007020e1b2436682dd05c61b5422f906d0f8a04140e78f531fe60aec840818b02321b7c83d403f81ae421c03b9079006642140ec803b006a01c4044803f05c601443e2408980664214840806320fa00ec0bb843919b21c42038d0850066076401d80db01c642047a9906d011201c4028c1d302c500fe84280d7210e12ac03b90790376010483f808700763e7401a931f0c061b5438481051ea6022401f818b1fe6073c06a403f8376010483f8087263e1b543018709020a3d4c927876d0dee00fc29d906d2102227c21f805120f504160dd803b1f3a06448408773007e0794150906d07120c0206bc07720f206ec020907f010e00ec7ce82eb013241ec06b8f53007a036c840810503b6041e02e8106820b420404c907b0066420c8428177084641f206bc09920f6421401a8dc1020a106c840849d0dbe218c24280d6820b01dc83c82eb0376010483f808700763e740828eb100ba00dc06f8107a456001a082c09920f6421401a8dc12102127436f8863090a10fc06bc363044a458425f4099806600ec80f4051808241fc1da803b1f3a010c1ea83d10aea11c4028903e8117017421580df2456042a03bc03303b200ec0b4803b1f3a01dc83d9085008241fc01a8099210e15342da8f53011611cc68380fd1fe5026601d8f9d00ee41ec021908503aa00d4840849d0d16419c0ec804120fe0b9404c85a9011602247f981ab0ff23d4c3f784730d5d0266313906c80ef42040ed90810066420c03b8425020d01de06f803b1f3a00dc84281d5006a420424e868b20ce001c36486d500ee3d4c0c88097054a0a843aa906c80ef00d404482708067421401a9081093a00cc04c84c4806701dc01940998a92420203bc43d210100ce20d804120fe01dc83e8493010e00ec7ce803520f6420424e84431d62007406a81cf03a63fcc7e0818b006501de01a9081094e152439b4041821a420414e80d71ea601dc80d803b1f3a0644840810520f6010c086809908e2010475888950371035e09390810132043203bc10d006a035c7a99081093211fc03b40d7820a04340ac80d708360d1c44a40d7807604340828f9d02763fcc0c781591d6241ec02181b908e2035a09dc2652101041684081050219049e23f9080821b00ec840915309c5041623e809881af00ec7ce8ff3031e3ac406c803520f604648409083093201de2a984c2808311c4227847d08fe01dc83d8f530dae1b6491b845f008204147f9404180763e7427780fd0ec601046c9873301ad041684281cf1a85026624c803504b2130a03bc03b1f3a11c423f80991ea500fe07188b680770434149803f20fa049c7e0803b027615640e991c2807700fc83e829920f60a4c0908dc10936041426d86450ca60f5c1e38eb1083600ec03b4105807e41f424d810522fe00fc83e829905260f12082c0350242043425a83f11ea61b3422f81271f8214ec0824127824e00fc83e82990526370409e81671d62136c322865307ae42020b3c29300da059a09ec10d210a153c840410b8076001a01fc29920f60a4c8418121021a14ec20e84db021604f47e084e709f21e249128733007e421209ec10d05320a4c83d9083083a048429d803502761d9c80d8ff3027a3ac401d80df00e61b24366845908be207c3b18471036d0a66840829920fa0a4c84191d11d62109484091d11d6204844318f53053241f443386cd08be118414990830242043429d84f91f820416082813b210a34d47f9876320350a6643b90808527420408682598a9242120edd1d11d6106e643380d90e8900ce24e803b20fa007402f803501be06e445a935305261b1c4b080330c06209483c80d506d2073c4af8ff280ef3ac403b8867227e186c4508f52836f0fc47a94149809613f2087c04b09f504362979084820f21dc83e4035806a420206bc1491f8100d601a9087259a421201fcd351fe500d601a8359210500d684280d701ee03c40758f5301ea406c086907b1d6200d42158007007e1b2436a906d020e3fcc0c682a5012e419c1508298820f1b1c07b906d05be03c4758805d01d63d4c04080f52036035c0838603037247847e04107818e030c24b849520fa) (ReplayFast.packedGroup 6 0x1e04278860d0c0e199c31e831309da0ecc1b5805a8203133c18a8102811706240458095031a404c3b38fd90017070435c872700160404148835c811711c423d8f790116120c77e40f988e206244d79185031614dc25184a701f2063423d83cf01160ecc4f384831ddd03e607c817f0ece404446f900c82ff3f5c46f8fd081f3139c35c900d01f205fa0c5c471039e074c0c58fb300be1c0c35c81990016040404a8596831706240c5818d037a3df41f88f24837314ec297809f08e217b40cb860d0c16181c29d86670a5601a471f84bd083606e46d0854311e61e7424d84990f2238b471a8787076e1dc443541b98a7612f420d81e103ba06e424d84991c5a38d41db808712b106e625e841b098626ac07880eb1be63424696805d10ce4a0c669419783da14ac333853b130a36a414787e90fd6196427886c30b8e18a42a181971c9638fc24f861f098616140788d090e720a1423486ce832f06244d791851c8612ac29b81cf1b06062c0c68d4907e234a2034c6011b52065c4d780691c85065e72592d11c7d027e0cb809f03da263c14987e51cbe333414c8cbe832f027c2958667032e178c3008e5f1b521f9432c865b0f221e1c5a941978372027c29581970bd632dc0b98787108a3fa43c885a506da1e746208d7d0a7d065e33887ff032e310461b82998cb209aa0dcc1b90c2a0a643f241b9837207b402c809f05321f94458829c854b16f4027429d853a19642f5826b186a34845da429d987e34845df42998372027c29587910dc61e1c65a429383da14ac3c886e30f0e32e20dcccff0fca14ac47586070f221e1c04f85850a76186465b85e310be14bc725409f813e274c0dc809f1b0e18646c381ed00b233fc3f287910f0e181c29586670a760a4c5dc83750a5e32fc72585e324d50a4e6c381ed00b233fc3f287910f0e1fb42ff86070a7623042978c39069243da04fc1b90a56027c27881270a7e1e748d88189060e26b497d40ff822e046204fc1b9013e0db41ba81ed01fe1f9472f8c191736348463840ff837246c407f87910f0e2cc204fc52b013e1f5a145c87b03164bea04fd2e70fca027c8d884f10f7608b42058b30837306e40cb829283730a2c29581b905320a7415288b10fca1b8c7238c8a854b391c5248ba2853b06e414c828b0cce0a74350861512f21dd4610429d8a561f943f686e30bfe230460f41b98a5606e40cb829c83730a940dc85bd03210a9629584f10a7e1e743c886e30f0e31ea14ecc1f181a271432c8e4c85270a2c2958189053a0a4c60684f1024e308a149cd2105250a764e9828b8a56062414581730da218040f68c9485170a2c00f8c80853333fc3f287910f0e07b4640852b11d633fc3f287910f0e274c63d42938a7614bc2ea829313460dd445887e50c7e275422086011c964b1c70a4293851614ec2ea8173108a1b443008ba4851714ec2ea8b9f17d2273445887e50fd61b8c2e3828b052607b44e98c808527312c278853e8517274463d8ba1108a2faa06ec77901ba3972012c02b004a0f72144c30b0d6a33820d2c1a51a7d09961ff911484b328a40f1897082671a4c099904684ab15ac166415f87ce057a0edc52503b508961ed8998839b15b44684119833a20d202acd1d0d221a348d28055058e46ec0e69321049e04648ed4205931e20b2029c05311d907b6279820483cb19d4254415d82ba27aa0edc5e708e906c62f787ac80cf11dc4eb404f829a06c40db85090f660484417804f019629a43358e0307da297c50a806714ca298c2918fdd149e28fc32d836d1a4609547f485f503b205ac19989fe809f06dc28481b10242298c7ee8a4f00ce299450a8a3f029a196c0c8804f13fe199c1b6898280cf28fc0a681b10cce019c0ec8201149e0db440e9198838744cc3504067836206dc0e186a300ce28540a68667147e29ac300869d0fca19fc4d2867306ea28aa0e1c501036d019e51f81b106c2293c1b1814d00ce20ea0ddc65b1189006e00d91e2836306c432d8a14836306ec53281b9149e25cc0f1852b03621d020ddca150372293c0db8e31065228ac0dd8ce11bba1cf20ddc1b71c6228ac0dc8a4f065225cc531814d0a4e27ea0dcc1b91e9606da0dcc509036f012c53641b18bc629aa0d2c28b23a617e48f5419783c608da0cac191111e0f7c5c88a2b032a26840cb85ed0cb611043da85c3173a16cc5cc8671034a1ffc5bf41a5972217b417d88750c51065e294824d172906565c885ed0cb614b4220875d032a045c0cb85c31739065e732822f16fe13645ca4195972217b432d852d0832465c97d8b6c8323065c5cb8195032e2e5c0c88d211829065e5f0819713920dd445887e50e9a20640b98c5e832f064460a86e71fba31aa0c8c191172e299c17d8dc918d106460ca8e310321065600f8c6a80ef0bec03b41918ff6318c59a890117c20db40f689c9032214a462780b915b60be441d814c832324040148a6682ef23e445341699b920c1a0b3ca1d0b7a2d640b48b5d0b8a059a0b4c5c31439059e4e98b3282c7058c2f9823d05f20ad432d8167063e06440cb8fd282cf173c8d884530eba06543724163847a17cc32d872d0b9a060c8cb8761063e1b940c9845282b30f8c25a84ff02f60fd470681a50645019e0338a4e827b1aec39840e7948a058c0ac8a4517a60bec0b18b7501ce0c445fe413b948a))))) (q (q (q (ReplayFast.packedGroup 6 0x17b4294807e8167188c2c184dc815b367437740998c861a12043c235032d02167c08a051591005e2f781e3002d020e6608a8f04ae2eea040c58b21cd01fe44d8dd50f6a0a04314406b814e479a01ac1170131005e5f28fb88003012c00b87b10bae0abc0418085000223643ee88b88003000400b87af0a9600d42378083010e149c28f862f0bc61f4a00bc087010a005c2ee80358106021c49d85211249005e3cc85d7055e020c0428c6711ce1f7446340018002021c04280170f2a12442ee880e802f00044028083010e148440140098cb23582003c52d1235000600089430576000404180870a4224aa000c2af0002005c3398009000e021c042803506ca0d3485383a7067e089c14b40358106021c01a834d200d00d63ad8087069a434a00bc009000e021c0408381002e00d4427888506de3da417c9305217500d60038017010602143ee85d70fda00d430a8892806b020c04287dd0bae1fb43a7818305d637f442b4017810600d2004c0830012005c01ac8af11124b6497688b0802f001c0048035002e0b7a01ac083010a0b844274009800e01ac004803480d7001c42988af0106021403f4009800e01ac1d38009094602cc3ae87e5015a3d7430a8832815b208c0568f26816702040428611036102b61b29183063901ae0038083010a01ac429807f115d01ae00482e90106021403580ad070222141b78ffe815b020c042834d1ff901ae041808506da3ffc0ea838280130214004806b115e02b41c0888506de42aa056c34d215101ae0038085006a020c0358667171a01fe4378d6f046a20a2035c8d5000e00d400bc36d002d00d6041808510a6213c5c6866710ad005e041808506b61d3c0c18081036100260358007239e020c04287f509d6400a003c007001214bc04080871ee500262978007001202140408f60801301ac29780070106020479c4007814e001c0418909129e083c4974007800e021c04087c7053a1df43c78c6c800f021c4898635120900060c482af0166002405d8083010e021429d86a300020d8c00b82bf1b2201fc16180ad2002068c0cf8fa5204a1404003855f083600d40f38ec70e1a10fc302894b215d02b63518017057e1ea41e4866119c6228c421407f8d46005c15f80ad00fe267a056c501015a021c0408363002e364415e8f650d4604a42ad855703e61d1c3138f748253020404380ad066a0d8c00b8d9105823d3415e8f6505421a8c0978f69066a073c04080870a7606240948f5703fa3d1438b855f03d621cc13f80f11cb504a629d8189010e0204139812903d63d12097cd13121e19cc0974129810e02042a78f70815b005c35182bf00ff3dbc7b386c480d736240a040178252469414f876e80031a8c0438081010a000409492e11a36377c96e8afb12521572000c2af0001001e351819f0f861c5c0354001908601fc0bd82c503fa12ec28586a30a7606242ad8ac1002e068c000843f12d9000620d8f6f000202ec04380811e8a001c72d40178a1612ec5608697036602b441f80170d46156c0e7872302c101fe0bd82c520c2142c3518d91034212cc03f855b034e073c29c41a78d46142c2ad9061034e06a4056883f002e05840e98722834f172c0418081010a3cac19a83a70e163ca42c48f3a80ff12cc03f864c834336442e586a30106020404287c30aae07240ff81a703423cac19a87c5074e3cec794859309423cca0bdc2c50d4605ea162c08301020214162886f109221b40d88729250a1f72162c50105ba0b1445986a30b620b8a175c081010a06c2172c6a30fc50b8e14d85ca85c3212c3348b8c85bf22bc4428f3d10450b76041808710ae213c68587510a96148442c42c5810602040428d0b1ade1d3c11a8183036220a2157c2af058a0b362808f4a858b22044668d0b0e9e124404280870bba25a2157c2af1cca250c04180871a8a0aee4b4808711f10abe7328952853b021c04080850f8e1f542ee4107820e059a149cbe718a631844e58c7102e6083a13ac9fd1641097699582d684b32f0c6628cb9069630120f6c4531cea173c186831f149a08d456141e1931e47bc6fd8e10809b138c026882083bb19ac3378a3683832c1c58e41bd8736475466c41b98db647541704025804a1f820ccc5eb1e59065e17b842c831b196451c418b900229bc054d0cf0f960fb42fb8123015105fe4eb81fd14061ddc40b8121090a06b46899166820f4bec09d41038e821acc0ec84ef0366138c048888c820309d44ba827f04f23e5207cc03f1d1e09cc746409384b228ca045c04f05ee3e0a034c30b1f5e0dbc67e82730561016e229825d0b9e3cc2005c52b0cce14ec0f6809f08e217b403481970c0e182c30681b90f0209ac93584410fa61144032874109e20de41b68785250a12b428b81e10f1a03e404584bd00160d4c0c681bd02061f1c26684630182174c46b893f1492225a005c52b013e17b43338471032e182c30681b90f0249ac032874106f2114428b81e10f1a181c27884ad08821e14277800b08f606641e783b3022e1c0c27684c909bd002e295809f0bda14ec333847100d2065c305860d03721e0493580650e820de43e9928508a2145c0f0878d0c0e13c425680f9011611043c2836d083206240498095082a041c005810100b6040c272817f0ece3a541e9900e82ff3f541e98e86820713b41dc841680b7) (ReplayFast.packedGroup 6 0x2540dd82110bc206dc2f6822d1a7e02146fd8c7d035229c2042c38915e202141884193810a33f2034c069150d06462d88008830f2ecc0b2c059012a0d344b1415993a601660258165151a05642fc85b30b8a0164434800882d31714004415995e62fe465f819116ad05362dd8008812b0534025809513d205a40ac865b030e1944229884117f1061e025814d151a2fe4025814d13d205a404a81b1030e2a9c02c8677197105360a68e310326143c351819705362ed20cbc14d1c62064c2d98a30832702541b78169029a064c1c6875d2362338408b822e832705a40ac809503760bec695809506de05a43f287ed236217fc670838f032625da0b4c09514360bec0a6804b16ae38c40b48b0c812b02545298095029a012c61c850f0d460a6c0cb4159829a05640d2850f1c621a8c04a829b010a17bc5588ac906222bc20d2c04b0bde2bca0acc04b029a056435185e3197d0566025814d012a056461c850f0536065c5294159809605645fc804b034a01645ab81b113d106960258945029a17ac65c85650bda32046b48f4314ed05660ac85eb0bc632da0acc14d0a1e0a6c2f6815914362a2452181b112ed05660a6850f053638c417d81a502b22e7a0d2c14d0a1e20020a6c1a5029a02545e889bd0016309a0a6c1a5029a264c58c800b168d05360d281c3136a27640a6883a8387070c0f181cf0bc2178c2f68bf7046e0c341b681b10d8208b464b8d3f0f7631f20e7c65b03c614ac0148be50eba136452141c383c614ac32d85eb005216f452141a582ce02540738c3113c206945d8801f1f4232ca0d2c8410fda3d0465841978b6630d20a6c2fb12ed025604a8e65003e065c0a6835f128a02541a483a8832f32cc5fc89e90016326a0c8c135151905360cb81910ca2053400485c5151906465468af30bde1ff420c919703222d5a0cbcaf30bde2d5c3fe8b510832465c5468191a2ca2fe204ace65009602540b2d017197103fe5a88da8812b39940258b57177227a407f8af3151a05940488095190217dc1f687bb23a6367a07fce65009603fc64085ed0ca217e45ab8bb906161ff420c9197151a0c6c11685b31a7e016207fc0ff1cca012c0a08b5117722d5c3e78cbe82b32fa439f8c7c829b05643dc41298b62170402c40b983be04a2045c89b0275013e3008c0a80530db41e04009801200a4166804f0052065c004404f8172305c0458009005202e4280804f0c8a197433984dd1732045c059c36f19c2070c39e404f809e0022045c00901722cdc338804f8f3e00a60148fa1001100a60048e65009e304c0598029032226ec295865916fe19a42f58da90c023062014c0290012069404540b3809e304c0458029164605340c88d3f01661f441168c0d0a52226c5e5414d809e2dfc591830b0cb619a460c8563029a397c3f287ab0f7902ce2f785ed158a37ec606404f8166022c027836f00520bec52d8dc90eba46c42de81911a7e08b447840b3809e16f405941b79f4e1894387408b8012399405c8b3701722e6460b8069009d0226186858c80ff0be48f6402980fe00a43498009009e16cc0ea8b3680ff00a41838029161201fc59186970d261a3c044819119d62a9417c8dc8811300a4584807f1af201fc0148b230c0219a432c85e11b92473417c8aa50bf6233a014c2a500fe00a43498009011202cc02785b303aa305a044c6970d1e0a940c8807f00521a4c6758ac50bc2022415281910bee01fc0148c0d0a4a3042014c6970d1e0a940c885f70d2633ac01488e1009e00241528693046a0aa451180b280531a5c004868f054a064403f869319d617dc32d85e108a606ec2ff80b3009e022c0148d1f03b2073c2d981b718a207561a682f4839f1a5c349868f19d62af20dbc65b0bc21a5c21d8183046a021c15a84f50122045c0d989b08113022402741b1a24a21043f640b98b66013a03fce650013012c59d865b0012314c6388c610b1e0532004cbe70012272c03f8c1b06da02e40d88ae0801301fc60d865b17ce21040db800918a506de2f683368013073c5f3807f183621043f6912500b200240c88565009e36d4553407f97ce01fc5708b3b036e31c20e7c52718c101fe36981cf18ca01fc0a08292839f31c403f89cb0a562cec32d878b0fca397c0a641c98cb6370c8cb873a80ff2f9c0338c651676013c0e48c710da637ec629860100fd0726570813518e106de09a81b6836346240db41a98cda296c8d3919c834f078c4b741a38bda1d020cac99b151626e2086c39d0132033e2c380ce8167065458440998342329c0d38ca1035217e48f58099048a091c49180b3086e3272059c1b118ea179c04c822d1696196c2948419232e14246df8341175902660d481a71942248c0e483f3013202cc4ee83630bf2043489786f90cfa1c92059c1a71942068c6168b4b0cb606c463a81a9124644bc70f9193194e32742f3862109de02ca0e4c1a7194233c40d44099834e32840d485090132387a0d8c1a7122a32820d4c1a3185a2bb40d481a11c622eb453f8b4b046a0aa20d4c1a1193a2bb40d48bad14fe17bc5a5865b1c2e465c39d8c98835329fc1aa85c50299069e2de8a7e8347399402c85c314fd06860258058832f19c43cf417b8bde08d444d410d87c204320a0c00f070d00462fb91d680030004008412f8002174a094c0010c0502ee00086ac80ff)) (q (ReplayFast.packedGroup 6 0x12c60541a980962fba0d2c04b1585066e0258b7c832f012c4e04195809626e20c9c04b1499061e0258a788307012c577417f80962a0a0bec04b155505ee0258a0e82e7012c4cd4165809628920acc04b14b904b60258a3a813f012c4ef40878096021c04f8cc9028205644fb812d181601644b5815f19560a64035409f8096027c0acc3070096016404380671992148c0f08c0b06be196c20c8453232e175c97d8035022e040c64a412d8096302c183865b00b2021c09689f702b233240a0826b1955050602581370282263a0acc04b025a027e4fb809f181504b602583070cb6002402c806703c23324291812c826f012c8f7412d9c9a32aa04fc00b1955021e02581370096027c70880870402302c183830d160a04b41b28a9f046a0bdc3ec8e36825b012c04f8e11010e08046058307061a2c1409682ed26962a7c11a8e370e86060c15a80911176171400481130f4d027e04f804b199204962918058813f012c1838b05024a302a043c04b02b227dc1838c0b160a38444528183013e32540438a9e813f012c4fb8471014a140c04f4159809627dc2968997018a32520a8c52500b1050e0258137865e01aa098c04b153d005e183865b002d04960bd8a9e813f012c664809f1955043617b82fb159d03fe15c8008811b2dac046405383fa140c4eb8a0302fe014a054cf3f1335015603383610d1a01540fd80fe80ab0d8402a81fb021a029c32580a91bc22fd2054c0a9008904363478125234a06ba02ac36103f6015434681fb00ce0d8407fc71507564a04377804503f60d8434683ab0e2a0ebc0a992df035901561638055035d02a67b7839680d702a408680ff00d5043608689f1180a2d8c32d805904d63292086c9f101fe310c0548c0512ba178448f810d09c20d7c47d83a902ba07c2054cb630cb602a2091d1430b2236a2054c98f015103fe5b1812313e203fc02c412380a235b465286670d421f943f691b10f2217fc1c7838d03b20bb40a889e2821b05cc02c406b988601ac57f8b63199a301409a8a9880d733346cc806b191e01642c78ca4820f196c3e940ff8a4e196c666878b0fca397c65240d789e2148c09340a18b5639ba047c6f3088e0022010c021011e30aa010ca510042274c0b4408f8b7a294201ac40b25f608b401a4021809630ba00fc01f0042141431c86451f521a8c56584b8803f00841f18e03003d01d61c0810d1a0a1fc200fc0210a0a3d2c31c84c91f52274c00f80751c36045c28e80d70a5e016405080ff04de023a07fc3810a5e03fc83b90d881ff0e0486c905b04761fca06bc0591152148c4ca855511860d3c46440a1845a0e0405090d90e5e13d2050c951011f0e0486c9009006611ac83b8173038101d60108fa90a0a3d2c29786390c8a007c1f1814f027e054c33f844d0d263bc41c0851d03ae12da016c4f51e5a0412010c075094a016400f83e30a0e244426d8117099200842f085f70bf6012c5a88d9908a21f4c22984190a964a142e7802d011e0c7c06b823d0ae2185c577408f82ce266c5908787169d00b66668b6313e230144568afe8043012c252807500b2007c010816713362c844228b1480430084252807516a20f8c4888123011e04c4227850709b6132408b8059005a1e4c28c4021894a0082047c3e31de220342b4850709b6132403a84a5003e012c6cc805921222d44102898f04b211442b1854b2282146c07f926b06a6013a03ac4b5003e08e41c0835106564352020c5471991008628380a4803f0f8c283891102463904052801f004236bc09b8a2300a1008628383e31c82029400f84db0ca6193c32586451222048c020802104ce05f409b840900a10086867811d0f8200840474041803e141c1f18e41014a01043498a2312cd010628390cf07c639043af8d9e803f01d400f83e30a0e050a00fc075003e0f8c28390cf0bf6367c0488e411222029408b84b51f4201041a4846480eb007c1f18507219e17ec6cf80a101223bc41ee891109b6194c72080a50c9e192c322811704ce05f43b58487095e12d403a8775008336644c78b51032a10642288041232e12b40cd810680eb0d241be8074815333346528df11f69029640080a8812b123424d8e72810b140c35381f7234101ae10086a706be17ec03582bf014e20f405291a5049e0492034c129001101660ac806900b2061c46d8165010a002404a85091f1e380c1268121184e0fb461880cb037a13c425e82651869061e0ac8069186602140a641599cca016208dc93d0011021602c89d300b23d6c04280690b7a294a042c06900b23d6c619406980d2021400485c514350216034808502b22d4a04ec1af23960b4a042c0690b7a286a034c069010a0e240c9406980b201a4042836f0cd20c2c32d80950236065c0c386a31f1e0484264809d0b1a07642b1889d18fd061e1b781a51216061a0d2c36f0616062429d88e31b7e1adc04e8cfd068a0ac4071859924023cba0cbc5a700d1061e7c7914b134d046e04280690bd606ea042c08500d216f402c834d1c6201642978509150a29ec2d390f3151213c470d8008810b01a42de8a3080d3025409080591c063e3c284816500d22ea40c3889913a60fb412680cb001212f45d88bb523aa13c41324069812a01641728069012a048402c8e031f1e14244e983ed0012021408d80cb0b621d62042c36f0cb6) (q (ReplayFast.packedGroup 6 0x8342db803a814f135c26a80ca808b19c467685650c8e0d5c34786931c7a195200dc05d003619c43cf80b3003600947c7805d003619c432788770461009600d805d0ce2009421880450c9e08c2022c02500ba006c053843d08620f640ba829b0d1a19c400e83411122232c32388d3007608a41154025804a127400d805d0ce21e7c8ae402590ee006c02e867123a21e7c02280251cca2142012c0a70036017433891d10f3e00742848341004a191c49a81390826135c0b040a780360174338879f07d20fbc25e401b80360fa41f986d28037029c1f683e7106e033c00e91d101be03dc445849d098202ec22d80eb042a006a05dc0a707da0f9c06780df070e1b7c1e7890302d202ea07bc3ed07ce017452384c101ee03ac37d81e50af2098206fc05d014e15941f083e7019e007406f8351023210da06fc0a707ce0fb409e91d107c2033c00e8503086e44bc14990b703363b2a053c05100d60534218805d019e0f6421e8257003a037c3928067039a02c40a6801f0b7a0aec0a880a681bf0174067806b029a10c4058843f04ae007444881cd018a053400f85bd0cb20aec152812d014e0a0c41891971bcd033e059806b079e1b4c00b801f00b20aec0ed84570efa1e3c2de81bd225205fa02dc65900b501be035823b016201ba05dc18702f605941bf81f681730374147405d80ba06840c8805d042502ce1f386e880bb017405985bd0b4e3e8451b40b380ba02cc05c83e7017616cc00f8a8f05ce29d40c6860703a229f205dcfa1177d02e605980b880bb02cc02e80b982d212f41f6817880bb02cc299843f087a0f9c06785a70b7a3d2c190801f084e0e1400e82330c16189c3068a5906de34ac3f387ed0c2617fc11f839100ba1c3c05d832c80bb017406f80790d8e02e40b3423f9dca116c76642338b4e16f47a58321084e0e14504823314b2363c3f2816707622d02119c5eb0b4e1964185825906de3e9c713860922023b9c119823f05e61d4a12ccf4b184230ec0e88020819f3d2c190801f084e0e141578a0906421d2c13780cf152a0dbc2b740cf86de033a059c25907ce0a7405982a305510abe61f85b314ad0aa65af85b3143d0a8e2de85a7144102ce4b389270cba02cc1178117059a0a8c154873d19c10aa62d982cd2266154452b42a391d230fa059c22f022e0b342de85a701650a7612c83e712ce249c339827584ea28dc2de8bbe84eb16cc2d38a3484b301a4166879f045e1974339811704b206440b48a3684b306440b480b3944202cc52c424f8a4614940fd4201816207ae0be807f888a01fa039c41b00e501e620d8078821f106c0874149883605220eac41b080100261fc8008839f0fec00441c3884200220e0c425001106e621580088363108c00441ad883a00220cec4290011066e217800881bb13c400440b785da037201dc03b016d05de291874082e714f446240b190fa02c400b820f0472035e02c80d588ae05da058c0b1049e0a8a058c16701ae0162054cdfb00d501fe03f819b034101fe00b81e100fe079c06a801703c2059417b82af0552016405880a90c76019c06281730fa609d43d140a98f4a031429280a881630784316863111562f143d8816b04ea17340b980b10565035600b81650b7a01ac17b82af0552059c02c85230c6a39b4227820f003e1f6c8ca822d12621bc46fb913c80ff01fc1b6862b0c6e03520cdc5b302c902a6054820e831714a40de40d7802e39b4107801f0012035c11c40c5818a0a720b1c5bd00d504a60b1806a823319d471740c5803e002406286ca801f1f6c2b2819d001e1aac0848118818b031412c801f0012062c7058128831701ac12c8163803e05320afcd05013100068be800082b306e400441439dee124c7774131861a0c2c0cd40e985a203fa073c20f047a197a053c12d0376056204ec01f00120d8c00b85e5013a039c12384f100b204841de409d814e0d8c074823906da20ec11b861505da07643f2874d013903a61b180e8806b46c43a680348207059c0f0820f0cce14a48f440d18bca07fc0f38227046a14a45458087822e040a00bc143002e070c043815f0261021e04381d5039e03440f581e3038208dc0d640d180b2073c29180170286021c1b18dfb040214bc09b86a901a2339c703804502a6040a098c0090b8a04c200bc163002e080413283070382196c891805882c7021c0ea836d0359005e00b81eb0153007c00485bb0fa201aa00bc017039e140c00b81cf0362021c0ea830702c6062c03540178362021c00b81d48097012c05442bb8096273a035c04b00d501060258040809f012c02742b98096174215ac04b126507b602581ec84eb012c13a410b8096042a158c04b0aed01be025806e855f012c18c42a9809628f2152c04b122d0a7602586508533012c40a429780960f32149c04b129109ce02586f484cf012c19242658096384212cc04b1bc5095e025898e849f012c441424d80962eba123c04b17e509160258c9e8473012c5a7423580962f6a113c04b187908460258ba6841f012c5a24205809631da100c04b192907fe0258c2483f7012c64441f7809625fa0f9c04b13dd07c6025898683d7012c4fb41e780962caa0f0c04b1641075e0258b1483ab012c62441cf809633220e1c04b12d507060258caa837b012c54941b780962be20d8c04b160906be0258bbc835b) (ReplayFast.packedGroup 6 0x483082491621001e00089d3003e001a031c05f0002053c40540079a5644cc8988a17031a001a02fc22f00010156137803280a71994333809880a306440b48a20809f3994000403b800200ec4ab404d89ce0262025c303073a195c85f4045923a45c2021c97b14ae2a3c51a8dcd143d00d65108a3714b22a542f881ba805300044e984bc802f054c0ac400fa22e44840e08efc8013000433f867102b10006014800f00960004004801702a2081200bc01700ee016406a81868013005c12380d70351000609b80090162196c22087e500a6002409b80b10cb611043f280010bf20db45408d3f129900260078009006a00a40ff4035802e002400780d70041002602c8265001100a600f80010322382c0d04009805200d4004824703c2199c32d804f1b510026007836d01ee241c32d8008806b00a40c181a502fa196c4834029801e000406285250052060c32f81a5021605f4333811f0d420c341168d24805303142918525000200a40d48a6f027500a629280c500020024022822d023e211c1024009908e08e2000c06b0252014402c802900021494073865f03520114107400180b200d42658667001e00a412b8051001201ac32c84530fa6369448391431ec6173c3c1836f06e2042c0f082b5063e13b407e8000806b00a412b805900a204a40358205009a060c12382390a4a033c44d400180be196422985cf047a36f402d831b00860ed41878001025500a6058802904ae016401a806b0cb200a412b8051018a1f4c3c78059009a0154453801680530d8c0588059025201ac32c80170ac600a4292820500aa06a433384cb011100a612b805100d6196408380292266014e029824680ab0144094836d035101460078129009707fc0258020809b0db41234035818a01ac32c8441006a1f9402a80651b4a091a01ac06b0cb2003c010819704d608d2004c00f009a0024028806300ce01bc00f80350f3a01fc04282270d3614fa042c04d00a2019c03785fb001e01ac32c809c80ff0134028806700de17ec007806b0cb202740078125044d01be03585bd00ce01ac004804d0cb2003c0288363002e0344133806300de00a2033c04d00a204844eb81fd102e140c4aa85a30b5e072c689816123a21d5a031c04d001e08d4028806b0cb2018c0d4801f0bf6168c04e4063848e01ac32c8059099602ca029c04f13090116205873d22660c341b6880725ce05fa004c009016205f2004c04d0542014c0f0800f03ce0db411c806b0be6018c32c804502ce040c2948523046e20ec973801f01c6077c17787e5039e00240978735018211740bd404d80a204a4062806b0cb2099c3e99133009a02c402a817900d61964420845280cb114c2eb8419232e0a2c1e04055813e0654333836d03350136007826700d619640108197046a09ac02c40458cb23692020c25d0099003e02c800f0082011405880670282196c00b80c51f69011602a800f018a0114100865b03da0214007405580ce003a020c0410306091c03f817e808308e4007804500ce05040628a8b048d003e00780590082019402a8239048a093415c865b0a460d2c04385ef0bd602a40c1405580ca010402c800f2122029c32d809b017206bc1ba88b111de1f940f9874d00aa04e496c8cbb088205ac143824f107a0fac1d182be817303742918127002d029e0b381d701ba148c201409b801e01940208059013606bc0db88b10fca46c470b81bc813704c432d84cb21220374291809b0246005a04dc2b1052d019602080590276091c291804f0171010600f8059001e04dc04d80b10cb6005c127844100ca1f9422b86350081026e00b824f03d6196c22987d300ca175c3c78457224e029a043c175023217b4102821101ba13a2025c0d7002d003e00785e1009617dc2fc8017013607ac32d84410fca021c72f817e810f003c02585f90bee005c06f80871cda016204dc0df00de14a4043c167027604d40db404b825201ac007804b0b7a01ba025cd990d2e1784075816302ca06f40c981b51516021c025406f8316061a034c50709a215843e089f2809701ac037804a801f01641a4800f00d2099c297824f013603ac00b84571ece43aa059d145002d01a6007806910d212f41a4809b8a5e43ba007c0690cea007c09487db07da04f404d8349023602cc0078f4309a2095414f82ff098902ce1a483ed003e046c0fa915721ce43840e18edc8097012c0bf81bd0016064a032c205042201940d440698c3205b40598069003e068413980590cca04dc0e6416d92ce01a41f3801d03a213fc0b687a704a2134434b80e902a60ea20e8c2730c3207420edc4d109b507460d08069003e0a643328059039b14bc1278e4b1b5106d60b2889b0325066e3cd801680530db422980290b9e175c155407f802e04d403f417b8bbe005a0bcc5bd032505d62f681fa817b21e405e8221042d04f61a38487012b025425e41398bc6005a091c5e9024504b60fc821d006104662f681a881ef08e4010818305f20e2a075c187041e06a4037889a81bf197c0c3820f026a06a205dc0bb0ab5033e2f98659047a039c891823881771c5c29c40b392ce24b403440a7849a060c0da8246810b01142f781f1034a0adc0c140459116045c27080851a9900ee7d0801d014e0f841f983e7008a19c41a1803b231e271a01dc565003a45fc1a38e290686)))) (q (q (ReplayFast.packedGroup 6 0x4c4137802301f9010e0218ed903724372021c1ad03823b5a017cee321f607048824027a20a43ec0d690f8802301640088117009e03c40014011809e03c402a804f00ae010c07880e5005e03248bf84dd018e176c0c087b70022041c4728027019601e402980650cb618fc0a0926a80af032402780f10086041c063802f22fe039404e86fd016a1a4c34b85fb017613740d986450302015c09181470192031c29881030126012a05dc0b50d26013c0a980ce816b0324017804f01e2027437e80e51a2a122a04ec04f01e203cc271404f809e00bc07f801b02b1024e094811f017614e44e180dd025501fe003809c809f02cc013802b00320e7c064802f22fe18742cd4043805e03248bf80f501da032430e802b004e00640ac839f01cd00ee0608d5280131f240a8804880070154001807f02a605540a78107001200ec00181688077000c02a80390d2601fc03c8121002e053401d8042802703dc06887a10729000e03f805502a6000c03f8013016a3a0a009c003002601fc027809302c6094c77f8efd230a021c49c41638162112a049c04f00aa3ae40b28e9b00f2048404983271dc601dc77e404f818203dc4d44013800601fc0278163002504fe253816c816b04fc02a40138162112c009816d094e3bf2009ceb9016a01f402a80df04ee1a4c34a80131d4d05b605786ed03b505960a7805482c701fc079c15300a9013e02a807f02a601fc001807d19f63a9c02782811da1013e03e805519f601e4137871b01be1a4c34a808301e60b52025c04f00950116027804482a3013c5034043809e010a01ac04f0069052e02782168283013c136408d809e0232086c04f02190006172800080eb013c03a4093809e024a099c04f026501c6027807081b7013c06d40cb8196000209ec04f07490056000804f002903ce02780f28277013c35d4139809e41da09bc04f156d04d64b180008263098c000412f809e21e2096c04f0e9504ae02785348253013c1e14127809e25e2092c04f1239048e5118000823f013c235411d809e1fca08dc04f0fe104660278764821f013c14a410b809e0f2a084c79f0001041e3e180008207013c38340fd809e183a07bd061000103ae71e800081cf35ec00040e39b220002070c04f0661037e204800081af462c00040d5a2da0002068c50b0001033e3438000818b19fc00040c18d46000205ec67b000102e63398000816719c400040b18a0a0002056c04f145102a60278a56814f013c415409f809e307204ec04f1319026e02783808113013c1034087809e0c22042c04f0709020e027830280df013c52a406d809e2962030c6850001015e3418000807319f4000401380021dec4cc8b6b043e055422686990cf6004a001c04f000200e4001806d00fe0154288844d0896015c1dd80610d261a5433d8303003e274c090811d09ae234c09640618002013c35d91748073013c030803900fe0154839827d010a04fc0a78fc5110e0e841c090bc80c301fc01c8061010a01ba03cc34d000101be000804f000601b413782690ce200ac11191b50a221a4c34a8303017a1132030c00300da02141378001009e4184338801d1bde01548da86930d2a19f4226844b2192015c1dd8595021200c410c8223017a251c82983cb15fa1f24082853d1bb1012602783030496414a01cc04f0002012413c80e100fe01542828061069a04fc0a787c300723ef41d09063015a417201cc001009209e402a89d300fe0d340908505029e1f0c00f881101c201e4363921b0d9211540278279008601bc11e803880c300044e9805500fe092c150877b043608241168505003e012413c82db01c201e41a6814f02421b1c36787c310221c7c90d86bd00c2097c17e858505ce021c2d38082810f063404390270fbe069a043c67903d2169c4bd40498002013c070807f00aa14144e980490ef633ec12582090436372c84a82a120d20b641428079069a053c09086c70d9a1b3c3e190210e3e118435e814b01260a4433c8149021e0bf433785e303d20a244b74049850a0122042c001069a0152024c0010a0a000c0368055089a112c1a6807f09ae0f64024826f0e3a425a024c0010a0a01244e9801f0ce2418420486930d2a0b9c08e8121025a01bc408802c807300e4105848f04820664121407f800208bc2978faa80fb274c0004077809e02b2010c04f004101be003896e80d701cc236810e80ab0004027806b0a22386c1a08055045a08944a8803300de42d413d862721e21afc871858b144229647d38a3680df0004027806b1c3614441a0805512a200cc3708ab721e20e0c2c487f121a90156000806b0a221a1c34986850c860d0440590ed1c36380482c857d04ea01bc13b805480df013c037833d0ae6169c52c8173152101be02783cb0f9226cc0b9406b80021424000916d21da01bc03b806b1db501de03b80ef19ae42d431390f080ef01bc4ad807c80df438c0d890ec80d706e48ea90de80d3142400040678a020002028ce030001002e034881a800f002c00380010a021a8c14d80508017001c005800702ce0374295806680cb059c4c8806501ba019e222828e80cb064404c400b82d22862003c00106aa0004027800700420194593906102ce002c58b40658002013c4e985a71649001e003800113a6007c5878b0b0cb214b4032816703c6068a032c00113a6) (ReplayFast.packedGroup 6 0x11e4297844b1242143430c8009003a004c1cc815e80130cf42d38008802709ec84b4011801a1a4c34a812f0016006400f801d0192034c09d825d0b5e11e4055400f801a007c34a8693003a004c0b680cd0192034c09d800100160044015825d001e1dfc8e2800508f1004e34a8693002604bc000401380020034206800300420074465802f0c3a1672007c00d003e1a54349801d00a2138c226812d080a0972006c0030d2a0084349801d000204bc00688cb001e00bc43f8e2a801b00343498695000204bc00e8159002e013c5fa8040801f1a4c34a8003000204bc010801d119600bc2d0400d8d261a540018001025e030400e802d025a12f404a800d219e00cc017825d098a121424f859f01d1003603483dc80132a4447f8034800b001c1f383d907d2005426e84d300060094000808d0062008c004828704360884070800f001a00140b78139006e4302006c099023615bc01b8a951536077443040058072005426e800107d2134c1ec83e7011a00c400482210436007c00280e1004a06fc42d895502de169c19e4005802a137400083e909a60f641f3808d006200240018023001e0384110821b003e01641d686ff04120a840148025000e001405780eb00be1a540998124800b02dc006800500e61b2436a843300263ddc03582f1027200fa009c0b7012e06240c28013027200fc021401382021c4c009400d816e050c0508045001a06240c781851d2e004c01b400d807a025c36e86d7001a03ec925929b1d0a39ec7448e8103aa0a9c0b840459cc22aa401b4009802a1374322803900121a4c06240438b4e29f201fc18d006e3b8c7b59123038900e6011801509ba00040148003000e10c48ac80eb005e01d2004c01f002a016426e864500020f9c01280030c960f3c003803f00721bfc00381d901c609bc16782d3013614bc1168091001100fe09d885c80731a540624023800e186200bc017004500b60ae802280530514011402582ae008a010c0bd0045007601c8022802b053c0114013807e09fc07c40078046056c003400f838e0212003c00301660314000802f0046001c0a784e309ba25f400a801f10b5001e07080b3018a0004001802f0046053c00080b3018a1a54349812f028a001c0cf80a3022a0ab2004c0090a46003c0098ed50271004e2b7818d0901003e093856f031a05da004c12b001242fc29280428013022c0b340078166031434a80010d2604bc00182d30e36232c156400380f2008a000c02300d2001c03e80030002017c08481530026191401284da8007001c03e824b003e000c034808302a21f2482a8149003a118400586cd0032003c0088ea1001220fc3528f49209a03649a94009800e01f400180088023008c034843513c9003e003800302a201f43e48049004601a40ae801b0891001e02c802300d2001c02f8109029e1914059810700ba136a003c02300f2000c0b38007122a2b8c32d8169146601bc53985251189001e29781510106092c3e490568007008c03c80210006007c00380590a4605a40a689b3031a02a44628a34800f01a405240038a7601a4003807d0052003c00180c30022045c41083f309c5001e0108083191a008c29d806900f2001c32d802d022e016427185230e760f3c22091970eba011408282cb01b6042c0f489410725011602d8826800f008c125807900fe001c4c4898100e226444c582cb1b560b22016c0230a7601e40168b3d0b7a2042007c02300d214ec25e8003022e138c0108079051a003c088808902c1003e010853b097a000c08b806909ba1344069917f008e0584022800e808f12f4001811709ba1344069917f03a6003a019c01f00d2015a010c023006614ec01080690a5e048402880790232026c0238145220e21dc0254047a20e1fdc0d54033804614ec01080690f6614bc090805100f2248408c809b022607bc0b091d1220d008601185ef00d21ecc02c852309920484028853b00f2020c297802105f200cc0238df30252375a023c523219a37cc7b180dd1c2605ac00f83e903b202fc865403385f214ec29785ef0a4633f46f98a2f120e289a010c0230a7601a43d980590a5e17bc291812100f2020c010803305ee01c405380ad0cb6072442f80a9019601b2019c021219a037403e824b0216415a011c069004500be34a86930e36463c0a5402381ae035402a80610172014c1fb80870066008c03b91570e42074c0234023809a03540118081005e42e2029c04d00a6035402a849b02d901360118082805f043450582f900d9008e0498022804f00bc14680268047013409b802301c235c2026c09b0046021c06a913f0c320192023c033008e258408d40479f92096c868804d21ad008e087807b0046033c349869505ae0394023801f026a02aa03dc023003e033c34a8ce5004601ec04e821b0015027606786950d2604d4380402381ae008a032c03700c9021e043809381720182043c0d504dd019609c90da809f04ec0274053a166015406a8a090c4e43a2011c02300a5010e53982fb013d008e0218bf50046019404e80870126457c02a409d868e1222049c1ad21c1021e02180650046067486e4065851a015e061801107b9010e06a805500460dec02e804280a712f402a402381aa008a027c0ef06722fd409e40239c0a43cc39090f521da461404388bd22ae09c41fe81d32062)) (q (ReplayFast.packedGroup 2 0x1e00080c50c8a006c26d40058136000400580070012019c2ab813f040600940138005011d002e01d8009813614bc88340018002003400e8009000a00542714009801a003c00f80c1003a004400489ab021e112a004c011001a1a4c34a812f0016006403e8003005e003c00f80c1003a097477980ab0986) (q (ReplayFast.packedGroup 1 0x1c08e811b0b5a04e2003c0b1000e441a004c0690002031432280b309ba001c00b4005800a04ac004803b00ce001a004c00500c604aa002c00500d2) (ReplayFast.packedGroup 0 0xc00283770012000406f807d0136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34331 : (runProg 6 (evenMask 217) (s34331,get4 s34331 0) p34331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h47 h52 h56 h63 h64 h76 h84 h87 h90 h93 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34331 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4086 u107 107),Z7337,(R u1 Z4 1)⟩,⟨Z800,(R Z5062 u84 84),Z800,Z800⟩,⟨Z1787,(R Z5570 u93 93),Z1787,Z1787⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z6549 u28 28) u40 40),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4307 u90 90),(R (R Z7592 u28 28) u40 40),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 Z983 52),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1957,(R Z5730 u109 109),Z1957,Z1957⟩,⟨(R (R Z3119 u116 116) u122 122),Z6757,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z401 1),Z4508,Z7781,(R u1 Z401 1)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5303 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u106 Z2280 106),Z6000,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3445,(R Z6878 u47 47),Z3445,Z3445⟩⟩,⟨⟨(R Z647 u109 109),(R Z4921 u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5432,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2611 u122 122),Z6272,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3677,Z7056,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4132 u84 84),(R Z7418 u40 40),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z5083 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z5603,Z1822,Z1822⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6616,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z289,(R Z4353 u117 117),Z7636,Z289⟩,⟨Z1076,(R Z5193 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z5802 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6795,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4603 u107 107),(R (R Z7843 u40 40) u47 47),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1341,(R (R Z5338 u90 90) u93 93),Z1341,Z1341⟩,⟨(R (R Z2321 u47 47) u61 61),Z6068,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3519,(R Z6898 u47 47),Z3519,Z3519⟩⟩,⟨⟨Z681,Z4954,Z681,Z681⟩,⟨Z1650,Z5458,Z1650,Z1650⟩,⟨(R Z2663 u116 116),(R Z6337 u47 47),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3762,Z7101,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4172 u84 84),Z7494,(R u1 Z42 1)⟩,⟨Z885,(R (R (R Z5106 u84 84) u93 93) u107 107),Z885,Z885⟩,⟨Z1859,(R Z5639 u117 117),Z1859,Z1859⟩,⟨(R u121 Z2954 121),(R (R Z6680 u40 40) u47 47),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4404 u93 93),Z7704,(R u7 Z317 7)⟩,⟨Z1109,(R (R Z5231 u93 93) u117 117),Z1109,Z1109⟩,⟨(R Z2079 u120 120),Z5838,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3333,Z6818,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z576 76),(R Z4642 u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1390,(R Z5368 u90 90),Z1390,Z1390⟩,⟨(R (R Z2477 u47 47) u64 64),Z6136,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3566,Z6937,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),Z4989,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z5495 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z6412 u28 28),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,⟨Z3854,(R Z7217 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4236,Z7548,(R u7 (R u1 Z100 1) 7)⟩,⟨Z941,(R (R Z5129 u84 84) u107 107),Z941,Z941⟩,⟨Z1895,(R Z5685 u109 109),Z1895,Z1895⟩,⟨(R u57 Z3021 57),Z6730,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4451,(R (R Z7745 u28 28) u47 47),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5256,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5926,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3385,Z6850,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z594 76),(R Z4696 u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1542 126),(R (R Z5404 u90 90) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z6204,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3617,(R Z6979 u47 47),Z3617,Z3617⟩⟩,⟨⟨Z773,(R Z5029 u109 109),Z773,Z773⟩,⟨(R u106 Z1746 106),(R Z5526 u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2772,(R Z6476 u40 40),Z2772,Z2772⟩,⟨Z3880,Z7298,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4100,(R (R Z7359 u28 28) u47 47),(R u1 Z12 1)⟩,⟨Z811,(R Z5067 u84 84),Z811,Z811⟩,⟨Z1791,(R Z5579 u93 93),Z1791,Z1791⟩,⟨(R u56 Z2831 56),(R Z6568 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4319,Z7598,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R (R Z5167 u84 84) u109 109),Z1032,Z1032⟩,⟨(R Z1972 u110 110),Z5736,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 Z3191 62),Z6763,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4527,(R Z7791 u47 47),(R u65 Z421 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5315 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6017 u47 47),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3469,Z6886,Z3469,Z3469⟩⟩,⟨⟨Z652,(R Z4937 u90 90),Z652,Z652⟩,⟨Z1606,Z5437,Z1606,Z1606⟩,⟨(R u52 Z2620 52),(R Z6284 u47 47),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3725,(R Z7063 u40 40),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4139 u84 84),Z7437,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z5089 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1832 52),(R Z5618 u107 107),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z6636 u40 40),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨Z294,Z4362,(R (R Z7649 u28 28) u47 47),Z294⟩,⟨Z1082,(R Z5202 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z5809 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6802,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z509,(R Z4614 u107 107),Z509,Z509⟩,⟨Z1360,(R (R Z5348 u90 90) u117 117),Z1360,Z1360⟩,⟨(R u62 Z2362 62),(R Z6081 u40 40),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3527,Z6919,Z3527,Z3527⟩⟩,⟨⟨Z695,Z4960,Z695,Z695⟩,⟨Z1655,(R (R Z5473 u107 107) u109 109),Z1655,Z1655⟩,⟨(R u52 Z2668 52),Z6356,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3801,(R Z7155 u47 47),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4191 u90 90),(R Z7512 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5110 u84 84) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1868 u116 116),(R Z5648 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2958 121),Z6700,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4408 u93 93) u117 117),(R Z7723 u40 40),(R u71 Z322 71)⟩,⟨Z1115,(R Z5239 u109 109),Z1115,Z1115⟩,⟨Z2083,(R Z5848 u117 117),Z2083,Z2083⟩,⟨Z3352,(R Z6826 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z581 76),Z4654,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1426 76),(R (R Z5384 u90 90) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2485,(R Z6149 u40 40),Z2485,Z2485⟩,⟨Z3575,Z6948,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z740 71),Z4996,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),(R Z5504 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2690 52),Z6428,(R u52 Z2690 52),(R u52 Z2690 52)⟩,⟨Z3861,(R Z7248 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4256 u90 90),(R Z7573 u40 40),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5133 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1920 u117 117),(R Z5694 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6735,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4456 u117 117),(R Z7753 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5264 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,Z5950,Z2204,Z2204⟩,⟨Z3405,Z6856,Z3405,Z3405⟩⟩,⟨⟨(R u76 Z598 76),(R Z4715 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1555,(R (R Z5413 u90 90) u117 117),Z1555,Z1555⟩,⟨(R u121 Z2542 121),(R Z6224 u47 47),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,Z7003,Z3632,Z3632⟩⟩,⟨⟨(R Z781 u12 12),(R Z5034 u109 109),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u106 Z1753 106),(R (R Z5534 u93 93) u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u62 Z2781 62),Z6500,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3884,Z7308,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4108 u117 117),(R Z7383 u40 40),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R (R Z5073 u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1813 u107 107),(R Z5590 u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2837,(R Z6584 u40 40),Z2837,Z2837⟩⟩,⟨⟨Z247,(R Z4334 u107 107),Z7614,Z247⟩,⟨Z1046,(R Z5173 u84 84),Z1046,Z1046⟩,⟨Z1977,(R Z5743 u117 117),Z1977,Z1977⟩,⟨(R u126 Z3199 126),Z6770,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4536,(R Z7808 u40 40),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5322 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2288 76),Z6036,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3488,Z6890,Z3488,Z3488⟩⟩,⟨⟨Z663,(R Z4941 u90 90),Z663,Z663⟩,⟨(R (R Z1631 u28 28) u64 64),Z5443,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2631,Z6304,Z2631,Z2631⟩,⟨Z3735,Z7075,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4154 u84 84) u107 107),(R Z7449 u28 28),(R u65 Z34 65)⟩,⟨Z868,(R (R Z5094 u84 84) u109 109),Z868,Z868⟩,⟨Z1845,(R Z5625 u109 109),Z1845,Z1845⟩,⟨(R u57 Z2937 57),Z6652,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z298,(R Z4372 u93 93),Z7669,Z298⟩,⟨(R Z1098 u30 30),(R Z5214 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2058,(R (R Z5819 u109 109) u117 117),Z2058,Z2058⟩,⟨Z3320,(R Z6808 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z519,(R Z4624 u109 109),Z519,Z519⟩,⟨Z1373,(R (R Z5355 u90 90) u109 109),Z1373,Z1373⟩,⟨(R (R Z2449 u107 107) u109 109),Z6100,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3534,Z6923,Z3534,Z3534⟩⟩,⟨⟨(R Z703 u110 110),(R Z4967 u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1659,(R Z5481 u109 109),Z1659,Z1659⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6368,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,⟨Z3809,(R Z7178 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4200 u93 93),Z7516,(R u65 Z67 65)⟩,⟨(R Z915 u90 90),(R (R Z5118 u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1873,Z5658,Z1873,Z1873⟩,⟨(R u121 Z2962 121),Z6717,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4422,(R Z7734 u28 28),(R u71 Z329 71)⟩,⟨Z1125,(R Z5243 u117 117),Z1125,Z1125⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5878,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3359,(R Z6834 u40 40),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z585 76),Z4666,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5390 u90 90) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2490,Z6172,Z2490,Z2490⟩,⟨Z3595,Z6959,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z748 71),Z5006,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1734 u42 42),(R (R Z5513 u93 93) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2731,(R Z6440 u47 47),Z2731,Z2731⟩,⟨Z3868,(R Z7273 u40 40),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4264 u90 90),Z7581,(R Z162 u12 12)⟩,⟨(R Z969 u87 87),(R (R Z5140 u84 84) u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1924,(R Z5703 u117 117),Z1924,Z1924⟩,⟨(R u121 Z3046 121),(R Z6743 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4478 u107 107),(R (R Z7762 u28 28) u40 40),(R u71 Z367 71)⟩,⟨Z1187,(R Z5287 u109 109),Z1187,Z1187⟩,⟨Z2247,Z5968,Z2247,Z2247⟩,⟨Z3422,Z6865,Z3422,Z3422⟩⟩,⟨⟨Z606,(R Z4906 u84 84),Z606,Z606⟩,⟨(R u63 Z1563 63),(R (R Z5422 u93 93) u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u52 Z2564 52),Z6244,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3644,(R Z7022 u40 40),Z3644,Z3644⟩⟩,⟨⟨Z787,Z5045,Z787,Z787⟩,⟨Z1757,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1757,Z1757⟩,⟨(R u62 Z2789 62),(R Z6516 u40 40),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3966,Z7320,Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4123 u84 84),Z7411,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R Z5594 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6597,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z269,(R Z4340 u109 109),(R Z7627 u47 47),Z269⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5181 u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2007 71),(R (R Z5791 u107 107) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6780,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4590 u107 107) u109 109),(R Z7827 u47 47),(R (R Z462 u12 12) u42 42)⟩,⟨(R u121 Z1277 121),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u47 47) u61 61),Z6052,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3501,Z6894,Z3501,Z3501⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4948 u90 90) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1638,Z5449,Z1638,Z1638⟩,⟨Z2659,Z6320,Z2659,Z2659⟩,⟨Z3741,Z7095,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4166 u84 84),(R Z7471 u47 47),(R u1 Z38 1)⟩,⟨Z878,(R (R Z5098 u84 84) u117 117),Z878,Z878⟩,⟨Z1851,(R Z5630 u109 109),Z1851,Z1851⟩,⟨(R u57 Z2945 57),Z6672,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4391 u93 93) u109 109),(R (R Z7694 u28 28) u47 47),(R u7 Z306 7)⟩,⟨Z1104,Z5220,Z1104,Z1104⟩,⟨Z2071,(R Z5826 u109 109),Z2071,Z2071⟩,⟨Z3324,(R Z6813 u40 40),Z3324,Z3324⟩⟩,⟨⟨(R Z545 u107 107),(R Z4632 u109 109),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1384,(R (R Z5359 u90 90) u117 117),Z1384,Z1384⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6116,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3548,(R Z6929 u47 47),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z710 7),(R Z4977 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),(R Z5486 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z6392 u47 47),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,⟨Z3830,Z7202,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4223 u109 109),(R (R Z7526 u28 28) u40 40),(R u65 Z71 65)⟩,⟨Z928,(R Z5122 u84 84),Z928,Z928⟩,⟨Z1885,(R (R Z5676 u107 107) u117 117),Z1885,Z1885⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6722,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4439 u109 109),(R (R Z7738 u28 28) u47 47),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5250 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u106 Z2177 106),Z5898,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3376,(R Z6841 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z590 76),(R Z4680 u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5397 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2502 u110 110),Z6188,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3613,Z6971,Z3613,Z3613⟩⟩,⟨⟨Z758,(R (R Z5021 u107 107) u109 109),Z758,Z758⟩,⟨(R u106 Z1740 106),(R (R Z5517 u93 93) u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2740 u61 61),Z6460,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3876,(R (R Z7284 u40 40) u47 47),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4284 u90 90) u109 109),(R Z7588 u28 28),(R Z166 u12 12)⟩,⟨Z976,(R Z5146 u84 84),Z976,Z976⟩,⟨Z1949,(R Z5725 u109 109),Z1949,Z1949⟩,⟨(R (R Z3094 u28 28) u64 64),Z6750,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z387,Z4495,(R Z7771 u40 40),Z387⟩,⟨(R u56 Z1197 56),Z5296,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5984,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3428,(R Z6871 u47 47),Z3428,Z3428⟩⟩,⟨⟨Z621,(R Z4914 u84 84),Z621,Z621⟩,⟨(R u63 Z1569 63),(R Z5426 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2605,(R Z6256 u28 28),Z2605,Z2605⟩,⟨Z3663,(R (R Z7028 u40 40) u47 47),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z795 76),(R Z5058 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1767,(R (R Z5564 u93 93) u109 109),Z1767,Z1767⟩,⟨(R u126 Z2816 126),Z6532,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4064,(R Z7329 u47 47),Z4064,Z4064⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4087 u107 107),(R Z7338 u40 40),(R u1 Z5 1)⟩,⟨(R u76 Z802 76),(R (R Z5064 u84 84) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1788,(R (R Z5573 u93 93) u117 117),Z1788,Z1788⟩,⟨(R u56 Z2828 56),(R (R Z6552 u28 28) u40 40),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4308 u90 90),(R Z7593 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z986 52),(R (R Z5163 u84 84) u107 107),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1962,Z5732,Z1962,Z1962⟩,⟨(R Z3120 u122 122),(R Z6759 u40 40),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z410,(R Z4518 u107 107),Z7786,Z410⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5305,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6004,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3446,(R Z6882 u47 47),Z3446,Z3446⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4924,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5434 u107 107),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6273 u40 40),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3716,(R Z7058 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4135 u84 84) u93 93),(R Z7420 u47 47),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 Z1826 52),(R Z5604 u117 117),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u56 (R u52 Z2879 52) 56),(R Z6620 u47 47),(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩⟩,⟨⟨Z290,(R Z4354 u117 117),Z7637,Z290⟩,⟨Z1077,(R Z5195 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R (R Z5803 u107 107) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3302 126),(R Z6796 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4604 u107 107),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1353,(R Z5340 u90 90),Z1353,Z1353⟩,⟨(R u62 Z2351 62),Z6072,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3521,Z6900,Z3521,Z3521⟩⟩,⟨⟨Z683,Z4955,Z683,Z683⟩,⟨Z1652,Z5459,Z1652,Z1652⟩,⟨(R Z2664 u116 116),(R Z6340 u47 47),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3763,(R Z7104 u47 47),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4176 u84 84) u117 117),Z7497,(R u1 Z44 1)⟩,⟨Z887,(R (R (R Z5107 u84 84) u93 93) u109 109),Z887,Z887⟩,⟨Z1862,Z5641,Z1862,Z1862⟩,⟨(R u121 Z2955 121),(R Z6685 u40 40),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4405 u93 93) u117 117),(R Z7713 u40 40),(R u71 Z318 71)⟩,⟨Z1112,(R Z5233 u93 93),Z1112,Z1112⟩,⟨(R Z2080 u120 120),(R Z5839 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3335,Z6820,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z577 76),(R Z4643 u109 109),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1391,(R (R Z5369 u90 90) u117 117),Z1391,Z1391⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),Z6140,(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,⟨Z3568,Z6939,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z733 71),Z4991,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z5497,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u52 Z2684 52) 56),Z6416,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,⟨Z3858,(R Z7224 u47 47),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4240 u117 117),(R (R Z7558 u40 40) u47 47),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,(R (R Z5130 u84 84) u109 109),Z942,Z942⟩,⟨Z1897,Z5687,Z1897,Z1897⟩,⟨(R u57 Z3022 57),Z6731,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4452,(R (R Z7749 u28 28) u40 40),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z5261,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z5930,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3386,(R Z6851 u40 40),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z595 76),Z4703,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1546 126),(R Z5406 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),Z6208,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3618,Z6983,Z3618,Z3618⟩⟩,⟨⟨Z774,(R Z5030 u109 109),Z774,Z774⟩,⟨(R u106 Z1749 106),(R Z5527 u93 93),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6484 u47 47),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3881,Z7300,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4103,Z7369,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z5068 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1792,(R (R Z5582 u93 93) u117 117),Z1792,Z1792⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6572,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4320,(R Z7602 u47 47),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1038,Z1038⟩,⟨(R Z1974 u110 110),Z5738,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6765,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4528,(R Z7795 u47 47),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5316 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2285,(R Z6020 u47 47),Z2285,Z2285⟩,⟨Z3470,Z6887,Z3470,Z3470⟩⟩,⟨⟨Z653,(R (R Z4938 u90 90) u93 93),Z653,Z653⟩,⟨Z1614,Z5438,Z1614,Z1614⟩,⟨(R u52 Z2623 52),Z6292,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3729,Z7070,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4140 u84 84),(R Z7439 u40 40),(R u65 Z31 65)⟩,⟨Z859,(R Z5090 u84 84),Z859,Z859⟩,⟨Z1833,(R Z5619 u107 107),Z1833,Z1833⟩,⟨(R u57 Z2933 57),Z6640,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z295,Z4364,(R Z7657 u47 47),Z295⟩,⟨Z1083,(R Z5206 u90 90),Z1083,Z1083⟩,⟨(R u71 Z2023 71),(R (R Z5812 u107 107) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,(R Z6803 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R Z514 u12 12),(R Z4615 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5350 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2364 62),(R Z6084 u40 40),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3528,Z6920,Z3528,Z3528⟩⟩,⟨⟨(R Z700 u110 110),Z4961,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1656,(R Z5475 u107 107),Z1656,Z1656⟩,⟨(R u52 Z2669 52),Z6357,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3803,(R (R Z7164 u40 40) u47 47),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4195,Z7513,(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1869 u116 116),(R Z5655 u109 109),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2959 121),(R Z6705 u47 47),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4414 u93 93),(R (R Z7724 u40 40) u47 47),(R u71 Z324 71)⟩,⟨Z1118,Z5240,Z1118,Z1118⟩,⟨(R u57 Z2095 57),Z5855,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,(R Z6829 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z582 76),Z4655,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1427,(R (R Z5385 u90 90) u107 107),Z1427,Z1427⟩,⟨Z2487,(R Z6152 u40 40),Z2487,Z2487⟩,⟨Z3589,Z6950,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z742 71),Z5000,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5509 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2722,(R Z6429 u40 40),Z2722,Z2722⟩,⟨Z3863,(R Z7253 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4258 u90 90) u93 93),(R Z7575 u47 47),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5134 u84 84) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5696,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3032 57),Z6737,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4462,(R (R Z7756 u28 28) u47 47),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),Z5266,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2212 u47 47),Z5956,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3412,(R Z6858 u40 40),Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z4716 u117 117),Z599,Z599⟩,⟨Z1556,(R Z5418 u93 93),Z1556,Z1556⟩,⟨(R u121 Z2547 121),Z6232,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,Z7008,Z3633,Z3633⟩⟩,⟨⟨Z782,Z5036,Z782,Z782⟩,⟨Z1754,(R Z5536 u93 93),Z1754,Z1754⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6508,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3885,Z7309,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R (R Z7389 u40 40) u47 47),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R (R Z5075 u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1814,Z5591,Z1814,Z1814⟩,⟨(R u63 Z2839 63),Z6588,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z265,(R Z4335 u107 107),(R Z7615 u47 47),Z265⟩,⟨Z1047,(R Z5176 u84 84),Z1047,Z1047⟩,⟨(R u7 Z1990 7),Z5745,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3201 126),Z6772,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4539 u117 117),(R Z7818 u40 40),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R (R Z5323 u90 90) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2300,Z6040,Z2300,Z2300⟩,⟨Z3489,(R Z6891 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z665,(R (R Z4944 u90 90) u109 109),Z665,Z665⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5445 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6308,Z2632,Z2632⟩,⟨Z3737,(R Z7077 u40 40),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4155 u84 84) u107 107),Z7461,Z35⟩,⟨Z873,(R Z5095 u84 84),Z873,Z873⟩,⟨Z1846,(R Z5626 u109 109),Z1846,Z1846⟩,⟨(R u57 Z2939 57),(R Z6656 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4375 u93 93),(R Z7690 u28 28),(R u7 Z302 7)⟩,⟨(R Z1100 u30 30),Z5216,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2061,(R Z5821 u109 109),Z2061,Z2061⟩,⟨Z3321,Z6809,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z522 76),(R Z4628 u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1375,(R Z5356 u90 90),Z1375,Z1375⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6104,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3545,Z6925,Z3545,Z3545⟩⟩,⟨⟨(R Z704 u110 110),(R Z4968 u93 93),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1663 1),(R Z5482 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6376,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,⟨Z3823,(R Z7183 u40 40),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R Z7517 u40 40),(R u65 Z68 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5119 u84 84) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1874,Z5661,Z1874,Z1874⟩,⟨(R u121 Z2963 121),Z6718,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4434 u107 107),(R Z7735 u28 28),(R u71 Z331 71)⟩,⟨Z1126,Z5245,Z1126,Z1126⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5886,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3372,Z6835,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z586 76),Z4667,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1459,(R (R Z5391 u90 90) u109 109),Z1459,Z1459⟩,⟨Z2498,Z6176,Z2498,Z2498⟩,⟨Z3596,(R Z6961 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z749 71),Z5007,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,(R Z5514 u93 93),Z1735,Z1735⟩,⟨Z2732,Z6448,Z2732,Z2732⟩,⟨Z3873,Z7274,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4266 u90 90),(R Z7583 u40 40),(R Z163 u12 12)⟩,⟨Z971,(R Z5141 u84 84),Z971,Z971⟩,⟨Z1931,(R Z5719 u107 107),Z1931,Z1931⟩,⟨(R u121 Z3048 121),Z6744,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4482 u109 109),(R (R Z7763 u28 28) u47 47),(R u71 Z368 71)⟩,⟨(R u56 Z1191 56),(R Z5290 u109 109),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2248,Z5972,Z2248,Z2248⟩,⟨Z3424,(R Z6866 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z609,(R Z4909 u84 84),Z609,Z609⟩,⟨Z1564,(R (R Z5423 u93 93) u109 109),Z1564,Z1564⟩,⟨(R u52 Z2573 52),Z6245,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3645,(R Z7024 u47 47),Z3645,Z3645⟩⟩,⟨⟨Z788,(R Z5047 u117 117),Z788,Z788⟩,⟨(R u106 Z1758 106),(R (R Z5557 u93 93) u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 Z2790 62),(R Z6521 u47 47),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z4052 u84 84),(R Z7322 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4124 u84 84),(R Z7413 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6600,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z270,Z4344,Z7629,Z270⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5183 u84 84) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2010 71),(R (R Z5794 u107 107) u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z3229 63),(R Z6788 u40 40),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4594 u107 107),Z7829,(R Z465 u42 42)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5333 u90 90) u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2318 u47 47) u61 61),Z6056,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3503,Z6895,Z3503,Z3503⟩⟩,⟨⟨(R Z678 u30 30),(R Z4950 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1640,(R Z5450 u117 117),Z1640,Z1640⟩,⟨(R Z2660 u116 116),Z6324,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3756,Z7096,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4168 u84 84),(R Z7483 u47 47),(R u1 Z39 1)⟩,⟨Z879,(R Z5100 u84 84),Z879,Z879⟩,⟨Z1853,Z5633,Z1853,Z1853⟩,⟨(R u57 Z2946 57),(R Z6673 u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4392 u93 93) u109 109),Z7699,(R u7 Z308 7)⟩,⟨Z1105,(R Z5222 u93 93),Z1105,Z1105⟩,⟨Z2074,(R (R Z5828 u109 109) u117 117),Z2074,Z2074⟩,⟨Z3325,Z6814,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4635 u109 109) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1386,(R Z5361 u90 90),Z1386,Z1386⟩,⟨Z2454,Z6120,Z2454,Z2454⟩,⟨Z3550,Z6931,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),Z4979,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z5488,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6400,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,⟨Z3833,Z7204,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z88,(R Z4224 u109 109),(R (R Z7528 u28 28) u47 47),Z88⟩,⟨Z935,(R (R Z5123 u84 84) u117 117),Z935,Z935⟩,⟨Z1888,(R Z5678 u107 107),Z1888,Z1888⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6725,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4440 u109 109),(R Z7740 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5252,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z5906,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3378,(R (R Z6843 u28 28) u40 40),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z591 76),Z4686,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5399 u90 90) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2503 u110 110),Z6192,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3614,(R Z6972 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z761,(R Z5023 u107 107),Z761,Z761⟩,⟨Z1741,(R Z5519 u93 93),Z1741,Z1741⟩,⟨(R Z2741 u61 61),Z6464,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3877,(R Z7287 u47 47),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4294 u90 90),(R Z7589 u28 28),(R u76 Z185 76)⟩,⟨(R u52 Z977 52),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z1950 u40 40),(R Z5726 u109 109),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3104,Z6751,Z3104,Z3104⟩⟩,⟨⟨(R u1 Z389 1),Z4496,(R Z7777 u40 40),(R u1 Z389 1)⟩,⟨(R u56 Z1200 56),Z5298,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5988,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3430,(R Z6874 u40 40),Z3430,Z3430⟩⟩,⟨⟨Z623,(R Z4915 u84 84),Z623,Z623⟩,⟨Z1574,(R (R Z5427 u93 93) u117 117),Z1574,Z1574⟩,⟨(R (R Z2607 u116 116) u122 122),Z6260,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3670,(R Z7031 u47 47),Z3670,Z3670⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5059 u84 84) u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1770,(R Z5566 u93 93),Z1770,Z1770⟩,⟨(R u126 Z2818 126),(R Z6536 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4074,Z7332,Z4074,Z4074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4091 u109 109),Z7342,(R u1 Z6 1)⟩,⟨(R u76 Z803 76),(R (R Z5065 u84 84) u109 109),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1789,(R Z5575 u93 93),Z1789,Z1789⟩,⟨(R u56 Z2829 56),(R Z6556 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4315 u93 93),(R (R Z7594 u28 28) u47 47),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 Z989 52),(R (R Z5165 u84 84) u109 109),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1963,Z5733,Z1963,Z1963⟩,⟨(R (R Z3121 u116 116) u122 122),Z6760,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4523 u109 109),(R Z7787 u40 40),(R u65 Z415 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5308 u117 117),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u106 Z2282 106),Z6008,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3456,Z6884,Z3456,Z3456⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4931,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5435 u109 109),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2613,(R Z6276 u40 40),Z2613,Z2613⟩,⟨Z3718,Z7059,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4136 u84 84) u93 93),Z7428,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R Z5086 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z5606,Z1827,Z1827⟩,⟨(R u56 Z2882 56),Z6628,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z292,(R Z4355 u117 117),(R Z7643 u28 28),Z292⟩,⟨Z1079,(R Z5196 u90 90),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5805 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3303 126),Z6799,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4607 u107 107) u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1355,(R Z5346 u90 90),Z1355,Z1355⟩,⟨(R u62 Z2356 62),Z6076,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3522,(R Z6912 u40 40),Z3522,Z3522⟩⟩,⟨⟨Z689,(R Z4958 u109 109),Z689,Z689⟩,⟨Z1653,(R Z5460 u117 117),Z1653,Z1653⟩,⟨Z2665,Z6348,Z2665,Z2665⟩,⟨Z3778,Z7112,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4182 u84 84),Z7501,(R u1 Z45 1)⟩,⟨Z897,(R (R Z5108 u84 84) u93 93),Z897,Z897⟩,⟨(R Z1865 u116 116),(R Z5643 u117 117),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2956 121),(R Z6688 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4406 u93 93) u117 117),Z7714,(R u71 Z319 71)⟩,⟨Z1113,Z5235,Z1113,Z1113⟩,⟨(R Z2081 u120 120),Z5841,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3341,Z6822,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z578 76),(R Z4644 u109 109),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1392,(R Z5371 u90 90),Z1392,Z1392⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),Z6144,(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,⟨Z3570,Z6940,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z736 71),(R Z4994 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),(R Z5499 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6420,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,⟨Z3859,(R Z7243 u40 40),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,Z7567,(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R Z5131 u84 84),Z943,Z943⟩,⟨Z1898,Z5691,Z1898,Z1898⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6733,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4453 u117 117),(R Z7750 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),Z5262,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2191,(R Z5934 u40 40),Z2191,Z2191⟩,⟨Z3388,(R Z6853 u47 47),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z596 76),Z4704,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1553,(R (R Z5408 u90 90) u117 117),Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6212,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z6986,Z3619,Z3619⟩⟩,⟨⟨(R Z779 u12 12),(R Z5031 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1750,(R (R Z5528 u93 93) u117 117),Z1750,Z1750⟩,⟨(R u62 Z2777 62),Z6492,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3882,(R Z7302 u40 40),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4104,(R Z7378 u40 40),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R Z5069 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,Z5587,Z1797,Z1797⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6576,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4322,Z7604,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1041,(R (R Z5170 u84 84) u109 109),Z1041,Z1041⟩,⟨(R Z1975 u110 110),(R Z5739 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3195 126),Z6766,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4532,(R Z7798 u40 40),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R (R Z5319 u90 90) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2286 76),Z6028,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3471,Z6888,Z3471,Z3471⟩⟩,⟨⟨Z654,(R Z4939 u90 90),Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5439 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2625,Z6296,Z2625,Z2625⟩,⟨Z3732,(R Z7072 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u84 84),(R Z7445 u28 28),(R u65 Z32 65)⟩,⟨Z864,(R Z5091 u84 84),Z864,Z864⟩,⟨(R u52 Z1834 52),(R Z5620 u107 107),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2935 57),(R Z6641 u47 47),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z296,(R Z4369 u93 93),Z7659,Z296⟩,⟨Z1086,(R Z5208 u93 93),Z1086,Z1086⟩,⟨Z2024,(R Z5817 u109 109),Z2024,Z2024⟩,⟨Z3318,Z6806,Z3318,Z3318⟩⟩,⟨⟨(R Z515 u12 12),(R Z4616 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5352 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2368 62),(R Z6089 u47 47),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3530,Z6921,Z3530,Z3530⟩⟩,⟨⟨(R Z701 u110 110),(R Z4962 u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1657,(R Z5476 u107 107),Z1657,Z1657⟩,⟨(R u52 Z2670 52),Z6360,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3806,(R Z7167 u47 47),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4196,Z7514,(R u65 Z65 65)⟩,⟨(R Z913 u84 84),(R (R Z5113 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1870 u116 116),Z5656,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2960 121),(R Z6708 u47 47),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4415 u93 93),(R Z7727 u47 47),(R u71 Z326 71)⟩,⟨Z1123,Z5241,Z1123,Z1123⟩,⟨(R u57 Z2097 57),(R Z5858 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3355,Z6830,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z583 76),Z4656,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2488,(R Z6160 u47 47),Z2488,Z2488⟩,⟨Z3591,Z6953,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z745 71),(R Z5004 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R Z5510 u93 93),Z1706,Z1706⟩,⟨Z2723,(R Z6432 u40 40),Z2723,Z2723⟩,⟨Z3864,(R (R Z7254 u28 28) u47 47),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4259 u90 90) u93 93),(R Z7578 u28 28),Z141⟩,⟨(R Z967 u84 84),(R Z5136 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5698 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3033 57),(R Z6738 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4464,(R (R Z7759 u28 28) u40 40),(R u71 Z365 71)⟩,⟨Z1182,(R Z5280 u107 107),Z1182,Z1182⟩,⟨(R Z2215 u47 47),Z5960,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3413,Z6859,Z3413,Z3413⟩⟩,⟨⟨Z602,(R Z4904 u84 84),Z602,Z602⟩,⟨(R u63 Z1557 63),(R Z5419 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2548 121),Z6236,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,(R Z7017 u40 40),Z3635,Z3635⟩⟩,⟨⟨(R Z783 u12 12),Z5037,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u106 Z1755 106),(R (R Z5538 u93 93) u117 117),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6512,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3886,(R Z7310 u28 28),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,(R Z7392 u47 47),(R u65 Z20 65)⟩,⟨(R u1 Z828 1),(R (R Z5076 u84 84) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1815 u107 107),Z5592,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2842 63),(R Z6589 u47 47),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z267,(R Z4336 u107 107),(R Z7623 u40 40),Z267⟩,⟨Z1049,(R Z5178 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z5748 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3203 126),(R Z6776 u47 47),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z436,Z4546,(R Z7823 u40 40),Z436⟩,⟨(R u57 Z1254 57),(R Z5325 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2304,Z6044,Z2304,Z2304⟩,⟨Z3498,Z6892,Z3498,Z3498⟩⟩,⟨⟨Z667,(R Z4945 u90 90),Z667,Z667⟩,⟨Z1633,Z5447,Z1633,Z1633⟩,⟨Z2655,(R Z6312 u28 28),Z2655,Z2655⟩,⟨Z3738,Z7082,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4160 u84 84) u109 109),(R Z7469 u40 40),(R u1 Z36 1)⟩,⟨Z875,(R Z5096 u84 84),Z875,Z875⟩,⟨Z1848,(R Z5627 u109 109),Z1848,Z1848⟩,⟨(R u57 Z2940 57),(R Z6661 u47 47),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4386 u93 93) u107 107),(R (R Z7692 u28 28) u40 40),(R u7 Z304 7)⟩,⟨(R Z1102 u30 30),Z5217,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2067,(R Z5823 u109 109),Z2067,Z2067⟩,⟨Z3322,Z6811,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z525 76),(R Z4630 u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1379,(R Z5357 u90 90),Z1379,Z1379⟩,⟨(R (R Z2451 u109 109) u127 127),Z6108,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3546,Z6926,Z3546,Z3546⟩⟩,⟨⟨Z705,(R (R Z4971 u93 93) u109 109),Z705,Z705⟩,⟨(R u1 Z1666 1),(R Z5483 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2675 52),Z6380,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3827,Z7195,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4204,Z7518,(R u65 Z69 65)⟩,⟨Z917,(R Z5120 u84 84),Z917,Z917⟩,⟨Z1876,(R Z5674 u107 107),Z1876,Z1876⟩,⟨(R (R u121 Z2964 121) u122 122),Z6719,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4435 u107 107),(R (R Z7736 u28 28) u40 40),(R (R u71 Z333 71) u87 87)⟩,⟨Z1127,Z5247,Z1127,Z1127⟩,⟨(R u106 Z2164 106),Z5890,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3373,(R Z6836 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z588 76),Z4668,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1461,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1461,Z1461⟩,⟨Z2500,Z6180,Z2500,Z2500⟩,⟨Z3609,Z6964,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z751 71),(R Z5008 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1736 u42 42),(R Z5515 u93 93),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2735,Z6452,Z2735,Z2735⟩,⟨Z3874,(R Z7275 u47 47),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4278 u90 90) u107 107),Z7584,Z164⟩,⟨Z973,(R Z5142 u84 84),Z973,Z973⟩,⟨(R Z1945 u40 40),(R Z5720 u107 107),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z3059 121),(R Z6745 u47 47),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4490,(R Z7765 u28 28),(R u71 Z369 71)⟩,⟨Z1193,Z5292,Z1193,Z1193⟩,⟨Z2250,Z5976,Z2250,Z2250⟩,⟨Z3425,Z6868,Z3425,Z3425⟩⟩,⟨⟨Z615,(R Z4910 u84 84),Z615,Z615⟩,⟨(R u63 Z1566 63),(R Z5424 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u52 Z2576 52),Z6248,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3647,Z7026,Z3647,Z3647⟩⟩,⟨⟨(R u76 Z790 76),Z5049,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1761,(R (R Z5561 u93 93) u109 109),Z1761,Z1761⟩,⟨(R u62 Z2792 62),(R Z6524 u47 47),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R Z4058 u90 90),Z7325,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4128 u84 84) u90 90),Z7416,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R (R Z5081 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z5601,Z1820,Z1820⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6604,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z271,Z4351,(R Z7631 u47 47),Z271⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5185 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2012 71),(R Z5797 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6793,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4598 u107 107),(R Z7831 u47 47),(R u106 (R u76 Z470 76) 106)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5335 u90 90) u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2319 u47 47) u61 61),Z6060,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3505,(R Z6896 u40 40),Z3505,Z3505⟩⟩,⟨⟨Z679,(R Z4952 u93 93),Z679,Z679⟩,⟨Z1643,Z5452,Z1643,Z1643⟩,⟨(R Z2661 u116 116),Z6328,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3759,(R Z7097 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4170 u84 84),Z7490,(R u1 Z40 1)⟩,⟨Z882,(R (R Z5102 u84 84) u93 93),Z882,Z882⟩,⟨Z1855,Z5636,Z1855,Z1855⟩,⟨(R u57 Z2947 57),(R Z6676 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4400 u93 93),(R Z7700 u40 40),(R u7 Z314 7)⟩,⟨Z1106,(R Z5223 u93 93),Z1106,Z1106⟩,⟨(R Z2077 u120 120),(R Z5830 u109 109),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3326,(R Z6815 u47 47),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4636 u109 109) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1388,(R Z5366 u90 90),Z1388,Z1388⟩,⟨Z2467,Z6124,Z2467,Z2467⟩,⟨Z3563,Z6934,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z716 7),(R Z4983 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5492,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6404,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,⟨Z3835,(R Z7210 u40 40),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4228,(R Z7534 u40 40),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,(R Z5125 u84 84),Z938,Z938⟩,⟨Z1893,(R Z5680 u109 109),Z1893,Z1893⟩,⟨Z3018,(R Z6726 u40 40),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),Z4446,(R Z7741 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5253,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z5910,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3382,(R (R Z6845 u28 28) u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z592 76),Z4688,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5401 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2504 u110 110),(R Z6196 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3615,Z6973,Z3615,Z3615⟩⟩,⟨⟨Z762,(R Z5024 u107 107),Z762,Z762⟩,⟨(R u106 Z1743 106),(R (R Z5523 u93 93) u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2743 u61 61),Z6468,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3878,Z7295,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4295 u90 90),(R Z7590 u28 28),(R Z190 u84 84)⟩,⟨(R u52 Z980 52),(R (R Z5159 u84 84) u107 107),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1951,(R Z5727 u109 109),Z1951,Z1951⟩,⟨Z3116,Z6753,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z392 1),(R Z4498 u117 117),Z7778,(R u1 Z392 1)⟩,⟨Z1203,(R Z5299 u117 117),Z1203,Z1203⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z5992 u28 28),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3441,(R (R Z6875 u40 40) u47 47),Z3441,Z3441⟩⟩,⟨⟨Z625,(R Z4916 u84 84),Z625,Z625⟩,⟨Z1585,(R Z5429 u93 93),Z1585,Z1585⟩,⟨(R (R Z2608 u116 116) u122 122),Z6264,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3671,(R Z7048 u40 40),Z3671,Z3671⟩⟩,⟨⟨(R u76 Z797 76),(R Z5060 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1771,(R Z5567 u93 93),Z1771,Z1771⟩,⟨Z2825,(R Z6544 u28 28),Z2825,Z2825⟩,⟨Z4076,(R Z7333 u28 28),Z4076,Z4076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4092 u109 109),(R Z7356 u28 28),(R u1 Z7 1)⟩,⟨Z808,(R Z5066 u84 84),Z808,Z808⟩,⟨Z1790,(R (R Z5577 u93 93) u117 117),Z1790,Z1790⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6560 u28 28) u47 47),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4316 u93 93),(R Z7596 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R Z5166 u84 84) u109 109),Z1023,Z1023⟩,⟨(R Z1971 u110 110),(R Z5734 u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6761 u47 47),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4524 u109 109),(R (R Z7788 u40 40) u47 47),(R u65 Z418 65)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5313 u90 90) u93 93),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z6012 u40 40),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3458,Z6885,Z3458,Z3458⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4935,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5436,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u52 Z2619 52),(R Z6281 u47 47),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3722,Z7061,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4138 u84 84),(R Z7429 u40 40),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z5088 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1828 52),(R (R Z5617 u107 107) u109 109),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6632,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨Z293,(R Z4356 u117 117),(R Z7646 u28 28),Z293⟩,⟨Z1080,(R Z5201 u90 90),Z1080,Z1080⟩,⟨(R u71 Z2021 71),(R (R Z5807 u107 107) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3306 126),(R Z6801 u40 40),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z493,(R (R Z4608 u107 107) u117 117),Z493,Z493⟩,⟨Z1358,(R Z5347 u90 90),Z1358,Z1358⟩,⟨(R u62 Z2358 62),Z6080,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3524,Z6918,Z3524,Z3524⟩⟩,⟨⟨Z692,Z4959,Z692,Z692⟩,⟨Z1654,Z5462,Z1654,Z1654⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6352,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,⟨Z3799,(R Z7153 u40 40),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4184 u84 84),Z7503,(R u65 Z62 65)⟩,⟨Z909,(R (R Z5109 u84 84) u93 93),Z909,Z909⟩,⟨Z1866,Z5645,Z1866,Z1866⟩,⟨(R u121 Z2957 121),(R Z6692 u47 47),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4407 u93 93) u117 117),(R Z7715 u47 47),(R u71 Z320 71)⟩,⟨Z1114,(R Z5238 u107 107),Z1114,Z1114⟩,⟨(R Z2082 u120 120),Z5845,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3351,Z6823,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z580 76),Z4652,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1393,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1393,Z1393⟩,⟨(R (R Z2480 u40 40) u64 64),Z6148,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3572,(R Z6941 u40 40),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z739 71),Z4995,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z5501,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2686 52),Z6424,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3860,(R Z7245 u47 47),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4254 u90 90),(R Z7568 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R Z5132 u84 84),Z958,Z958⟩,⟨(R Z1919 u109 109),Z5693,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6734,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4455 u117 117),(R (R Z7751 u28 28) u47 47),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z5263,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,(R Z5942 u47 47),Z2198,Z2198⟩,⟨Z3390,Z6855,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z597 76),(R Z4714 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1554,(R Z5410 u90 90),Z1554,Z1554⟩,⟨(R u121 Z2541 121),(R Z6216 u40 40),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z6987 u40 40),Z3620,Z3620⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5032 u109 109) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u106 Z1752 106),(R Z5530 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u62 Z2780 62),(R Z6496 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3883,Z7307,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4107 u117 117),(R Z7380 u47 47),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z5071 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,(R Z5589 u107 107),Z1803,Z1803⟩,⟨(R u63 Z2836 63),Z6580,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4324,(R Z7613 u40 40),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5172 u84 84),Z1044,Z1044⟩,⟨(R Z1976 u110 110),Z5741,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3197 126),Z6768,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4535,Z7799,(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R Z5321 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2287 76),Z6032,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3472,Z6889,Z3472,Z3472⟩⟩,⟨⟨Z657,(R Z4940 u90 90),Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5441,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2626,Z6300,Z2626,Z2626⟩,⟨Z3733,Z7073,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4144 u84 84),(R Z7446 u28 28),(R u65 Z33 65)⟩,⟨Z866,(R (R Z5093 u84 84) u107 107),Z866,Z866⟩,⟨(R u52 Z1838 52),(R Z5623 u107 107),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z2936 57),(R Z6644 u47 47),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z297,(R Z4371 u93 93),Z7661,Z297⟩,⟨Z1088,Z5209,Z1088,Z1088⟩,⟨Z2057,(R Z5818 u109 109),Z2057,Z2057⟩,⟨Z3319,Z6807,Z3319,Z3319⟩⟩,⟨⟨(R Z518 u12 12),(R Z4623 u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1372,(R (R Z5354 u90 90) u107 107),Z1372,Z1372⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6092 u47 47),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3531,(R Z6922 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z702 u110 110),(R Z4966 u93 93),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1658,(R Z5479 u107 107),Z1658,Z1658⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z6364 u28 28),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,⟨Z3808,Z7174,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4199 u93 93),Z7515,(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5115 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,Z5657,Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z6713,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4416 u93 93),(R Z7731 u47 47),(R u71 Z327 71)⟩,⟨Z1124,Z5242,Z1124,Z1124⟩,⟨(R u57 Z2099 57),(R Z5864 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3357,Z6832,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z584 76),(R Z4659 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1439 76),(R (R Z5388 u90 90) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2489,Z6168,Z2489,Z2489⟩,⟨Z3594,(R Z6956 u47 47),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z746 71),Z5005,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R (R Z5512 u93 93) u107 107),Z1712,Z1712⟩,⟨Z2729,Z6436,Z2729,Z2729⟩,⟨Z3866,(R Z7262 u47 47),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z160,(R Z4263 u90 90),Z7579,Z160⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5139 u84 84) u107 107),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5700,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3034 57),Z6741,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4470,(R (R (R Z7760 u28 28) u40 40) u47 47),(R u71 Z366 71)⟩,⟨Z1184,(R Z5283 u107 107),Z1184,Z1184⟩,⟨Z2242,Z5964,Z2242,Z2242⟩,⟨Z3415,(R Z6864 u40 40),Z3415,Z3415⟩⟩,⟨⟨Z605,(R (R Z4905 u84 84) u90 90),Z605,Z605⟩,⟨(R u63 Z1560 63),(R Z5420 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2560,Z6240,Z2560,Z2560⟩,⟨Z3642,Z7018,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z785 76),Z5040,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u106 Z1756 106),(R Z5540 u93 93),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6513 u40 40),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3898,(R Z7317 u47 47),Z3898,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4121 u84 84),Z7404,(R u65 Z21 65)⟩,⟨(R u1 Z830 1),(R (R Z5077 u84 84) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1816 u107 107),Z5593,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6592 u47 47),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z268,(R Z4337 u109 109),(R (R Z7624 u40 40) u47 47),Z268⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5179 u84 84) u117 117),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u7 Z1996 7),(R (R Z5790 u107 107) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3208 126),Z6778,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z440,Z4548,(R (R Z7824 u40 40) u47 47),Z440⟩,⟨(R u121 Z1276 121),(R (R Z5327 u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,Z6048,Z2313,Z2313⟩,⟨Z3500,Z6893,Z3500,Z3500⟩⟩,⟨⟨Z670,(R Z4946 u90 90),Z670,Z670⟩,⟨Z1637,Z5448,Z1637,Z1637⟩,⟨Z2658,Z6316,Z2658,Z2658⟩,⟨Z3739,Z7084,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4162 u84 84),Z7470,(R u1 Z37 1)⟩,⟨Z877,(R Z5097 u84 84),Z877,Z877⟩,⟨Z1849,(R (R Z5628 u109 109) u117 117),Z1849,Z1849⟩,⟨(R u57 Z2941 57),(R Z6664 u47 47),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4390 u93 93) u109 109),(R Z7693 u28 28),(R u7 Z305 7)⟩,⟨Z1103,(R Z5218 u117 117),Z1103,Z1103⟩,⟨Z2069,(R (R Z5824 u109 109) u117 117),Z2069,Z2069⟩,⟨Z3323,Z6812,Z3323,Z3323⟩⟩,⟨⟨Z531,(R Z4631 u109 109),Z531,Z531⟩,⟨Z1381,(R Z5358 u90 90),Z1381,Z1381⟩,⟨(R (R Z2452 u107 107) u127 127),Z6112,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3547,(R Z6927 u40 40),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4975 u93 93) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R (R Z5484 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2676 52),(R Z6384 u40 40),(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3829,(R Z7199 u47 47),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4219 u107 107),(R Z7519 u47 47),(R u65 Z70 65)⟩,⟨Z926,(R Z5121 u84 84),Z926,Z926⟩,⟨Z1879,(R Z5675 u107 107),Z1879,Z1879⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6720,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z334,(R Z4437 u109 109),(R Z7737 u28 28),Z334⟩,⟨Z1128,(R Z5249 u107 107),Z1128,Z1128⟩,⟨(R u106 Z2171 106),Z5894,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3375,(R Z6840 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z589 76),Z4675,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5395 u90 90) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2501 u110 110),Z6184,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3610,Z6965,Z3610,Z3610⟩⟩,⟨⟨Z754,Z5010,Z754,Z754⟩,⟨Z1739,(R Z5516 u93 93),Z1739,Z1739⟩,⟨Z2738,(R Z6456 u28 28),Z2738,Z2738⟩,⟨Z3875,(R Z7278 u40 40),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4282 u90 90) u109 109),(R Z7585 u47 47),(R Z165 u12 12)⟩,⟨(R u52 Z974 52),(R Z5143 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z1948 u40 40),(R Z5723 u107 107),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3071,Z6747,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z370 71),Z4494,(R (R Z7767 u28 28) u47 47),(R u71 Z370 71)⟩,⟨(R u56 Z1195 56),(R Z5294 u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2259,Z5980,Z2259,Z2259⟩,⟨Z3427,(R Z6869 u40 40),Z3427,Z3427⟩⟩,⟨⟨Z620,(R (R Z4913 u84 84) u109 109),Z620,Z620⟩,⟨(R u63 Z1568 63),(R Z5425 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2585,Z6252,Z2585,Z2585⟩,⟨Z3651,(R Z7027 u40 40),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z791 76),(R Z5052 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1765,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1765,Z1765⟩,⟨(R u126 Z2815 126),Z6529,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4060 u90 90),Z7326,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4130 u84 84),Z7417,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z5082 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1821 52),Z5602,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6612 u40 40),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z287,Z4352,Z7634,Z287⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5188 u84 84) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2013 71),(R Z5800 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6794,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4602 u107 107),(R Z7837 u47 47),(R u106 Z473 106)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2320 u61 61),(R Z6064 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3517,Z6897,Z3517,Z3517⟩⟩,⟨⟨Z680,Z4953,Z680,Z680⟩,⟨Z1649,(R Z5456 u109 109),Z1649,Z1649⟩,⟨(R Z2662 u116 116),(R Z6332 u40 40),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3760,Z7100,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4171 u84 84),(R Z7491 u28 28),(R u1 Z41 1)⟩,⟨Z884,(R (R Z5103 u84 84) u93 93),Z884,Z884⟩,⟨Z1857,Z5638,Z1857,Z1857⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6677 u40 40) u47 47),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4403 u93 93),(R Z7702 u47 47),(R u7 Z316 7)⟩,⟨Z1108,(R Z5228 u93 93),Z1108,Z1108⟩,⟨Z2078,(R (R Z5833 u109 109) u117 117),Z2078,Z2078⟩,⟨Z3328,Z6817,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z575 76),(R Z4641 u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1389,(R Z5367 u90 90),Z1389,Z1389⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),Z6128,(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,⟨Z3564,(R Z6936 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z719 7),(R Z4987 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5494,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2681 52),Z6408,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3837,Z7216,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4232,(R Z7536 u47 47),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R Z5127 u84 84),Z940,Z940⟩,⟨Z1894,(R Z5681 u109 109),Z1894,Z1894⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6728 u47 47),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4450,(R (R Z7743 u28 28) u40 40),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z5254 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5918,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3384,Z6849,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z593 76),(R Z4695 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1541 126),(R Z5403 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2506 u110 110),Z6200,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3616,Z6976,Z3616,Z3616⟩⟩,⟨⟨Z768,(R Z5027 u107 107),Z768,Z768⟩,⟨Z1744,(R Z5525 u93 93),Z1744,Z1744⟩,⟨(R Z2744 u61 61),Z6472,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3879,(R Z7297 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z194,(R Z4306 u90 90),(R Z7591 u28 28),Z194⟩,⟨Z982,(R (R Z5160 u84 84) u107 107),Z982,Z982⟩,⟨Z1954,(R (R Z5728 u109 109) u117 117),Z1954,Z1954⟩,⟨(R (R Z3118 u116 116) u122 122),Z6755,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z4506,(R Z7779 u47 47),(R u1 Z398 1)⟩,⟨Z1222,Z5301,Z1222,Z1222⟩,⟨(R u106 Z2279 106),Z5996,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3443,(R Z6877 u40 40),Z3443,Z3443⟩⟩,⟨⟨(R Z646 u93 93),(R Z4919 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5431,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6268,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3675,(R Z7050 u47 47),Z3675,Z3675⟩⟩,⟨⟨Z799,(R Z5061 u84 84),Z799,Z799⟩,⟨Z1773,(R (R Z5568 u93 93) u117 117),Z1773,Z1773⟩,⟨(R u56 Z2826 56),(R Z6548 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z4080,Z7334,Z4080,Z4080⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34331 ok34331)
