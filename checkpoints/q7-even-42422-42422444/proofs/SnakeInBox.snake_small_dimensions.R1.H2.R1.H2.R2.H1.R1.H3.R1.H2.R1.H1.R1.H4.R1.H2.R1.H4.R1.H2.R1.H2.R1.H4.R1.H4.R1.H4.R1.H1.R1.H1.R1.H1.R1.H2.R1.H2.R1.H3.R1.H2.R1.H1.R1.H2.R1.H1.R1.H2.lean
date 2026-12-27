import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s28058 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347495645195) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 126450683035700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714443) (lf 7305586267904576503816) (lf 16040714443) (lf 16040714443)) (node (lf 3244301) (lf 114361021169744) (lf 3244301) (lf 3244301))) (node (node (lf 110511187370117) (lf 8486367048604578218008) (lf 110511187370117) (lf 110511187370117)) (node (lf 169328347742228) (lf 9150503900445091135552) (lf 169328347742228) (lf 169328347742228)) (node (lf 12691792317210304249880) (lf 855785093665898508) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3227975)) (node (node (lf 1812127763) (lf 918844280247222312) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 1008922871206723668) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1071953478404653078) (lf 61029808136231) (lf 61029808136231)) (lf 3408255)) (node (node (lf 10335977612) (lf 7822338316140471222316) (lf 10335977612) (lf 10335977612)) (node (lf 12101460473106039078920) (lf 16443572256) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2023651) (lf 101166076330020) (lf 2023651) (lf 2023651)) (lf 125351036878855))) (node (node (node (lf 1138823) (lf 1117019159478976523) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 8412580088802280210486) (lf 11611234467) (lf 11611234467)) (node (lf 123709085524113) (lf 7231871349203642138632) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326231) (lf 108863999901766) (lf 3326231) (lf 3326231))) (node (node (lf 1155085) (lf 9150539907251877609496) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 1035933474525855808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321423) (lf 891794094777696276) (lf 15101321423) (lf 15101321423)) (lf 3178841)) (node (node (lf 10268876933) (lf 1026937269984591912) (lf 10268876933) (lf 10268876933)) (node (lf 97926090784102505085681668) (lf 1035951066443415642) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394278) (lf 127553684307994) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1008889888475185176)) (node (node (lf 14966579351) (lf 1116987273641672748) (lf 14966579351) (lf 14966579351)) (node (lf 58829979623499) (lf 134703463399494) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712130791) (lf 855780697364217894) (lf 16712130791) (lf 16712130791)) (lf 100064618692662))) (node (node (node (lf 1409392645) (lf 774702702281457688) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 954863182601158710) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973385285) (lf 891813890416492552) (lf 5973385285) (lf 5973385285)) (node (lf 3522857) (lf 127556100227134) (lf 3522857) (lf 3522857))) (node (node (lf 647185) (lf 900814488306286632) (lf 647185) (lf 647185)) (node (lf 12752142506) (lf 1008916274136957000) (lf 12752142506) (lf 12752142506)) (node (lf 17181712606) (lf 96766956077076) (lf 17181712606) (lf 17181712606)) (lf 3408231)) (node (node (lf 12282224791) (lf 864785690750517292) (lf 12282224791) (lf 12282224791)) (node (lf 117111747289221) (lf 1117019159479009382) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098538) (lf 12348751904) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 125351036780551)) (node (node (lf 11208532131) (lf 1035927976698888244) (lf 11208532131) (lf 11208532131)) (node (lf 5436448837) (lf 134705745264708) (lf 5436448837) (lf 5436448837)) (node (lf 1153058410315284664) (lf 7674737338654227218470) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1008916277022687304))) (node (node (node (lf 1105927) (lf 1008889885857579032) (lf 1105927) (lf 1105927)) (node (lf 11879678096) (lf 1026920777712959542) (lf 11879678096) (lf 11879678096)) (node (lf 122059885166742) (lf 936823495189987336) (lf 122059885166742) (lf 122059885166742)) (node (lf 3522871) (lf 999913472794493008) (lf 3522871) (lf 3522871))) (node (node (lf 1187857) (lf 7113965608) (lf 1187857) (lf 1187857)) (node (lf 175926223028256) (lf 954875278302806092) (lf 175926223028256) (lf 175926223028256)) (node (lf 195719848542244) (lf 999880487445659668) (lf 195719848542244) (lf 195719848542244)) (lf 3391859)) (node (node (lf 101715094446217) (lf 9150404810258172526636) (lf 101715094446217) (lf 101715094446217)) (node (lf 13893181639) (lf 134702523645972) (lf 13893181639) (lf 13893181639)) (node (lf 16040902862) (lf 828753601907441700) (lf 16040902862) (lf 16040902862)) (lf 94567328858156)) (node (node (lf 55528894308389) (lf 1117002666804314164) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695823) (lf 6051198663690790535176) (lf 1695823) (lf 1695823)) (node (lf 3195139) (lf 108864000622662) (lf 3195139) (lf 3195139)) (lf 1117004867103031372)))) (node (node (node (node (lf 155655) (lf 1035951066443415563) (lf 155655) (lf 155655)) (node (lf 100066766635142) (lf 1035951066443415604) (lf 100066766635142) (lf 100066766635142)) (node (lf 1712209) (lf 747672307484590088) (lf 1712209) (lf 1712209)) (node (lf 3211535) (lf 130853695766616) (lf 3211535) (lf 3211535))) (node (node (lf 900799099506311300) (lf 8412616101106624823320) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11437512784544503578646) (lf 8486457142587358347328) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905995) (lf 7453367388276404027404) (lf 52232909905995) (lf 52232909905995)) (lf 3457353)) (node (node (lf 14161191059) (lf 1035937872303685672) (lf 14161191059) (lf 14161191059)) (node (lf 13624729795) (lf 1117009263874228308) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012120989734) (lf 127555698081814) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 83571943604235)) (node (node (lf 4228128799) (lf 918828889097732140) (lf 4228128799) (lf 4228128799)) (node (lf 128107132035271) (lf 134701180977188) (lf 128107132035271) (lf 128107132035271)) (node (lf 1859763) (lf 855774095059959844) (lf 1859763) (lf 1859763)) (lf 7113965575))) (node (node (node (lf 1204363) (lf 136348770959466) (lf 1204363) (lf 1204363)) (node (lf 164929764409380) (lf 900819987072614454) (lf 164929764409380) (lf 164929764409380)) (node (lf 1008921229322190992) (lf 792727002032717832) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211553) (lf 127556906319946) (lf 3211553) (lf 3211553))) (node (node (lf 9887797121270329483274) (lf 83569997987864) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 136902151184567) (lf 918844281186779208) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338137) (lf 127553281196052) (lf 6510338137) (lf 6510338137)) (lf 3342685)) (node (node (lf 954846693886673028) (lf 125351037190184) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 117111478853827) (lf 125351439925338) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870067985174806694) (lf 127554354970656) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 83571944275992)) (node (node (lf 53330676293657) (lf 9150593961442522431532) (lf 53330676293657) (lf 53330676293657)) (node (lf 927853687049044106) (lf 16443572400) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577781943) (lf 96768164036646) (lf 16577781943) (lf 16577781943)) (lf 954868683447631936))) (node (node (node (lf 4630683653) (lf 7822194189957278826520) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907596) (lf 954863183674900534) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544182333624451366932) (lf 855758701897170952) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3375405) (lf 936856480538820676) (lf 3375405) (lf 3375405))) (node (node (lf 647215) (lf 1026915279751708712) (lf 647215) (lf 647215)) (node (lf 1564735) (lf 8412724213885960978504) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 127555698065428) (lf 6913040483) (lf 6913040483)) (lf 3359083)) (node (node (lf 13745439023113) (lf 1008900880973856812) (lf 13745439023113) (lf 13745439023113)) (node (lf 7822338331541218279556) (lf 134702523547656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676909) (lf 891820483057057824) (lf 15906676909) (lf 15906676909)) (lf 136347495235591)) (node (node (lf 11476983971) (lf 954868679756480564) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 134705745363024) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105581) (lf 1044949473899970598) (lf 2105581) (lf 2105581)) (lf 1035937872303685643))) (node (node (node (lf 581639) (lf 1116976278525083672) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 7527172407557188288576) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568218308758) (lf 1071984263790706696) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3408193) (lf 1071984268622544976) (lf 3408193) (lf 3408193))) (node (node (lf 2214731785) (lf 100061598367784) (lf 2214731785) (lf 2214731785)) (node (lf 141300197744825) (lf 1035940071327088716) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108474425509) (lf 101165136347158) (lf 128108474425509) (lf 128108474425509)) (lf 3252619)) (node (node (lf 828746454143238280) (lf 8265006130714777223212) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8486430125394151096454) (lf 134701986791446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 24696963152) (lf 855780697230000164) (lf 24696963152) (lf 24696963152)) (lf 1026915279751708683)) (node (node (lf 125905692565667) (lf 1026932871938015284) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 7305577260705321746440) (lf 7449747535) (lf 7449747535)) (node (lf 3350935) (lf 130854233178222) (lf 3350935) (lf 3350935)) (lf 1026937269984591883)))) (node (node (node (node (lf 548883) (lf 1117015861950873696) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 125351439925300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510223433) (lf 882780298318970888) (lf 6510223433) (lf 6510223433)) (node (lf 3195157) (lf 936853188446388286) (lf 3195157) (lf 3195157))) (node (node (lf 106507) (lf 918817892907712536) (lf 106507) (lf 106507)) (node (lf 105015777091751) (lf 1026926274868363328) (lf 105015777091751) (lf 105015777091751)) (node (lf 745549) (lf 127552744783884) (lf 745549) (lf 745549)) (lf 3244363)) (node (node (lf 14161240211) (lf 112156226453544) (lf 14161240211) (lf 14161240211)) (node (lf 15235375299) (lf 9150593983432754987092) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 7674737329858134196246) (lf 135805324288199) (lf 135805324288199)) (lf 774702708119928856)) (node (node (lf 6375596059) (lf 8412670155297269645356) (lf 6375596059) (lf 6375596059)) (node (lf 114912455598217) (lf 1103486373450989606) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007269) (lf 1044942876695887908) (lf 2007269) (lf 2007269)) (lf 136348502523956))) (node (node (node (lf 1597587) (lf 918817891967893528) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 9150485880549023481910) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 855780695350951944) (lf 6107603027) (lf 6107603027)) (node (lf 3162407) (lf 15570763864) (lf 3162407) (lf 3162407))) (node (node (lf 11610988677) (lf 9150593950447406153752) (lf 11610988677) (lf 11610988677)) (node (lf 136352328261814) (lf 918844282260521032) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332689952801) (lf 792724803814735892) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 10256632912558071889926) (lf 1026943867054456872) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 125908377182403) (lf 8486529217773582450784) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835899593) (lf 91265370996768) (lf 136904835899593) (lf 136904835899593)) (lf 9328558120)) (node (node (lf 10625756967207516225560) (lf 9150620983040286703660) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 113263322349706) (lf 134703463465030) (lf 113263322349706) (lf 113263322349706)) (node (lf 25233924214) (lf 882806693175001126) (lf 25233924214) (lf 25233924214)) (lf 105560230330379))) (node (node (node (lf 11074084997) (lf 8486276976612030644248) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 1035927976699183158) (lf 4228243499) (lf 4228243499)) (node (lf 1098995421161226388) (lf 882780299661443080) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3522861) (lf 127556502880324) (lf 3522861) (lf 3522861))) (node (node (lf 1302673) (lf 105557411659816) (lf 1302673) (lf 1302673)) (node (lf 11732417495893667069982) (lf 9150611991234194735176) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504023779) (lf 882786896731209748) (lf 15504023779) (lf 15504023779)) (lf 3285391)) (node (node (lf 48929945346057) (lf 1116987273641361452) (lf 48929945346057) (lf 48929945346057)) (node (lf 8412670172896167501956) (lf 134705744773128) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7449960551) (lf 127556502716448) (lf 7449960551) (lf 7449960551)) (lf 94567328546860)) (node (node (lf 15235113123) (lf 1035933474257109044) (lf 15235113123) (lf 15235113123)) (node (lf 114912724033677) (lf 134706148212846) (lf 114912724033677) (lf 114912724033677)) (node (lf 210014640652382) (lf 127555161374762) (lf 210014640652382) (lf 210014640652382)) (lf 954875276826345483))) (node (node (node (lf 1630343) (lf 819738701105381400) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 8412616123096857378880) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 127552744325132) (lf 66526426865737) (lf 66526426865737)) (lf 3547567)) (node (node (lf 11879456909) (lf 1116992771199516712) (lf 11879456909) (lf 11879456909)) (node (lf 140750441922744) (lf 1008918473831350348) (lf 140750441922744) (lf 140750441922744)) (node (lf 128108474179749) (lf 792723704437309462) (lf 128108474179749) (lf 128108474179749)) (lf 3449251)) (node (node (lf 1270031589404983306) (lf 7527172396562072010796) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 40136939708425) (lf 134701314785312) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 936845490522816548) (lf 811091) (lf 811091)) (lf 1116987273641295879)) (node (node (lf 1026915284114751620) (lf 116554273030196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 1044916486537379848) (lf 6375989319) (lf 6375989319)) (node (lf 3383707) (lf 107763951403076) (lf 3383707) (lf 3383707)) (lf 1117009263874179083)))) (node (node (node (node (lf 1138821) (lf 1117018060974129252) (lf 1138821) (lf 1138821)) (node (lf 162730472669192) (lf 136347495776308) (lf 162730472669192) (lf 162730472669192)) (node (lf 123709085573321) (lf 738665111585325064) (lf 123709085573321) (lf 123709085573321)) (node (lf 3211543) (lf 936856486981271620) (lf 3211543) (lf 3211543))) (node (node (lf 1155211) (lf 8265096191712208519192) (lf 1155211) (lf 1155211)) (node (lf 105015642742935) (lf 8412724209487914467392) (lf 105015642742935) (lf 105015642742935)) (node (lf 1567305452923551820) (lf 6124994653782087483412) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 3260753)) (node (node (lf 10182981044251920580612) (lf 112157300195368) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 46734412161093) (lf 1035944469642133588) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 828753601236353050) (lf 127008828350631) (lf 127008828350631)) (lf 900803497686532120)) (node (node (lf 10671579287) (lf 1008900880974168108) (lf 10671579287) (lf 10671579287)) (node (lf 936859236700815496) (lf 134701986955306) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121147447) (lf 1071946878650351652) (lf 8121147447) (lf 8121147447)) (lf 1026920777309929479))) (node (node (node (lf 872488965) (lf 1026904284635398168) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 8412634131997808754742) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728707) (lf 96766150770696) (lf 1728707) (lf 1728707)) (node (lf 3309863) (lf 7305793463174249873470) (lf 3309863) (lf 3309863))) (node (node (lf 7527046280383705464964) (lf 1116976278525526040) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 136352328261784) (lf 8412670170690432434248) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287299617) (lf 7453250299084138692628) (lf 53332287299617) (lf 53332287299617)) (lf 3457381)) (node (node (lf 10268893331) (lf 126450951569448) (lf 10268893331) (lf 10268893331)) (node (lf 125908377215173) (lf 9150621011627589025888) (lf 125908377215173) (lf 125908377215173)) (node (lf 136355080093896) (lf 11811880992) (lf 136355080093896) (lf 136355080093896)) (lf 112159514787880)) (node (node (lf 2617548835) (lf 954863182198259764) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 134702925807678) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905775456441) (lf 101166210547750) (lf 136905775456441) (lf 136905775456441)) (lf 954873077803057159))) (node (node (node (lf 13221601413) (lf 900803493190074392) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 8486511180285328752694) (lf 7449600047) (lf 7449600047)) (node (lf 14161600663) (lf 891787498916200456) (lf 14161600663) (lf 14161600663)) (node (lf 3473717) (lf 127556637098054) (lf 3473717) (lf 3473717))) (node (node (lf 1302663) (lf 6040223784) (lf 1302663) (lf 1302663)) (node (lf 12819292319) (lf 954875277229064268) (lf 12819292319) (lf 12819292319)) (node (lf 15504007331) (lf 1044943975133790228) (lf 15504007331) (lf 15504007331)) (lf 3457393)) (node (node (lf 48930482233353) (lf 819749696221659180) (lf 48930482233353) (lf 48930482233353)) (node (lf 98531217785703672605851654) (lf 134699570364428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909359) (lf 127557308121120) (lf 909359) (lf 909359)) (lf 900814492534374444)) (node (node (lf 29140078370853) (lf 954873077803057204) (lf 29140078370853) (lf 29140078370853)) (node (lf 936861435992506508) (lf 7453115184498247565320) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17249018081) (lf 1044943976610185258) (lf 17249018081) (lf 17249018081)) (lf 1008918476045942860))) (node (node (node (lf 79790579942186610048679940) (lf 7527136356769936703512) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 169328347856932) (lf 918839883140268096) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332287234073) (lf 7453250294686092181516) (lf 53332287234073) (lf 53332287234073)) (lf 3260741)) (node (node (lf 14027202705) (lf 1008911876090232872) (lf 14027202705) (lf 14027202705)) (node (lf 4765294659) (lf 9150611993433217990732) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 882802294054748182) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3219847)) (node (node (lf 10403094669) (lf 8412616112101741101100) (lf 10403094669) (lf 10403094669)) (node (lf 48933703852101) (lf 134703462531104) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023669) (lf 855785095276511268) (lf 2023669) (lf 2023669)) (lf 100064618266676)) (node (node (lf 1368103) (lf 116555346772020) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 792716006916276232) (lf 14966989007) (lf 14966989007)) (node (lf 3260681) (lf 999907980739330118) (lf 3260681) (lf 3260681)) (lf 7114276871))))) (node (node (node (node (node (lf 155653) (lf 136348770959450) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 7114276916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966972615) (lf 7674521149379438624776) (lf 14966972615) (lf 14966972615)) (node (lf 3260685) (lf 127557308907600) (lf 3260685) (lf 3260685))) (node (node (lf 110511187435657) (lf 864774698452910104) (lf 110511187435657) (lf 110511187435657)) (node (lf 1499191) (lf 954868680159297600) (lf 1499191) (lf 1499191)) (node (lf 6376087635) (lf 101164465717260) (lf 6376087635) (lf 6376087635)) (lf 3260743)) (node (node (lf 10134659219) (lf 954873077803057192) (lf 10134659219) (lf 10134659219)) (node (lf 13624713411) (lf 1026937269984641108) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 891813891356016662) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3441023)) (node (node (lf 1212556) (lf 918828888023990316) (lf 1212556) (lf 1212556)) (node (lf 114912455614661) (lf 134701986906148) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023635) (lf 127555698196516) (lf 2023635) (lf 2023635)) (lf 125351036878859))) (node (node (node (lf 1204359) (lf 1117019160754192486) (lf 1204359) (lf 1204359)) (node (lf 94569476931722) (lf 864791191127326774) (lf 94569476931722) (lf 94569476931722)) (node (lf 1008921229322191048) (lf 7305658325498614562824) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3162395) (lf 127556637884486) (lf 3162395) (lf 3162395))) (node (node (lf 9887652990688889487364) (lf 1008889885857890328) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653869361651826838) (lf 9150620994035402981440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321375) (lf 936830091722489876) (lf 15101321375) (lf 15101321375)) (lf 3227993)) (node (node (lf 14295441557) (lf 116555346772008) (lf 14295441557) (lf 14295441557)) (node (lf 97926681079912863791333380) (lf 123152416637018) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 96768029392928) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1008889888743620632)) (node (node (lf 14966841503) (lf 8412724198492798189612) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 134703731834954) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040055) (lf 882802295128490022) (lf 2040055) (lf 2040055)) (lf 100062672109579))) (node (node (node (lf 2483134469) (lf 6715389545532692463640) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 8265096208204882935862) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973385237) (lf 936849886690279432) (lf 5973385237) (lf 5973385237)) (node (lf 3162411) (lf 1071984267414585406) (lf 3162411) (lf 3162411))) (node (node (lf 253963) (lf 954857684640038952) (lf 253963) (lf 253963)) (node (lf 12752142490) (lf 1026930672914874440) (lf 12752142490) (lf 12752142490)) (node (lf 140752589668560) (lf 127555161194516) (lf 140752589668560) (lf 140752589668560)) (lf 3424615)) (node (node (lf 6715326495144419672198) (lf 900814488306352172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 125907840311429) (lf 1103463281693196296) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545428901930) (lf 15570763808) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 125353386082344)) (node (node (lf 11476967587) (lf 100062672109620) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 134703462678598) (lf 44535388872717) (lf 44535388872717)) (node (lf 1121531563521933496) (lf 891803991590617126) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1026930675263766600))) (node (node (node (lf 73735) (lf 1026904284635496472) (lf 73735) (lf 73735)) (node (lf 105564995944592) (lf 1035927976967716918) (lf 105564995944592) (lf 105564995944592)) (node (lf 135254830104726) (lf 1044949471886704648) (lf 135254830104726) (lf 135254830104726)) (node (lf 3244351) (lf 127557308186704) (lf 3244351) (lf 3244351))) (node (node (lf 1140957193) (lf 136347495333928) (lf 1140957193) (lf 1140957193)) (node (lf 175926223028256) (lf 9150539935839179931724) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603336999258325028) (lf 127553281654804) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424627)) (node (node (lf 828746454143238280) (lf 7379562415175108132908) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15503794375) (lf 1103489670777962516) (lf 15503794375) (lf 15503794375)) (node (lf 24696963152) (lf 747687704002871332) (lf 24696963152) (lf 24696963152)) (lf 1008900883591462956)) (node (node (lf 55528088969221) (lf 954875276826345524) (lf 55528088969221) (lf 55528088969221)) (node (lf 5436465227) (lf 6124985639985762959368) (lf 5436465227) (lf 5436465227)) (node (lf 3252619) (lf 114361558761552) (lf 3252619) (lf 3252619)) (lf 116554273030155)))) (node (node (node (node (lf 155659) (lf 123154362876000) (lf 155659) (lf 155659)) (node (lf 126455045701766) (lf 123152416636980) (lf 126455045701766) (lf 126455045701766)) (node (lf 53331750395977) (lf 96766150311944) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244303) (lf 130857454403694) (lf 3244303) (lf 3244303))) (node (node (lf 900803497552822404) (lf 8486403077401597247512) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11437512780695877238806) (lf 954868681233039424) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 1044942875085275148) (lf 52232909840411) (lf 52232909840411)) (lf 3490121)) (node (node (lf 10403111059) (lf 109958276907048) (lf 10403111059) (lf 10403111059)) (node (lf 14161600707) (lf 8412724220483030745172) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 855766398478565398) (lf 128108608643271) (lf 128108608643271)) (lf 83571943735320)) (node (node (lf 6375612447) (lf 9150503889449974857772) (lf 6375612447) (lf 6375612447)) (node (lf 114912455614601) (lf 134705745002532) (lf 114912455614601) (lf 114912455614601)) (node (lf 1728691) (lf 1044939578160955428) (lf 1728691) (lf 1728691)) (lf 9060565044))) (node (node (node (lf 1335435) (lf 774702701744554008) (lf 1335435) (lf 1335435)) (node (lf 164929764409356) (lf 8265042165009354391606) (lf 164929764409356) (lf 164929764409356)) (node (lf 1008921229322158224) (lf 7453250292487068925960) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244321) (lf 1071967774337515594) (lf 3244321) (lf 3244321))) (node (node (lf 9731940485) (lf 1116976278525394968) (lf 9731940485) (lf 9731940485)) (node (lf 136901614297241) (lf 8265060189303468556360) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510338129) (lf 792723704303091732) (lf 6510338129) (lf 6510338129)) (lf 3211615)) (node (node (lf 1237015) (lf 126450683035688) (lf 1237015) (lf 1237015)) (node (lf 125907571876035) (lf 1117018059967332442) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835916005) (lf 96768163627040) (lf 136904835916005) (lf 136904835916005)) (lf 83572212711448)) (node (node (lf 53330676293649) (lf 1026915280154820652) (lf 53330676293649) (lf 53330676293649)) (node (lf 927853687049044106) (lf 134706147754094) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023607) (lf 127555161341990) (lf 2023607) (lf 2023607)) (lf 105562445135936))) (node (node (node (lf 4630814725) (lf 774702704831594520) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 9150539923744552026166) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 7305793433487435923464) (lf 117112149942421) (lf 117112149942421)) (node (lf 3391789) (lf 8191291225207982391364) (lf 3391789) (lf 3391789))) (node (node (lf 81605370723245044590002182) (lf 94565113888808) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362592311) (lf 1008916274808094792) (lf 4362592311) (lf 4362592311)) (node (lf 7181475939) (lf 855765298966937620) (lf 7181475939) (lf 7181475939)) (lf 3391851)) (node (node (lf 48929945346069) (lf 1026915279751774252) (lf 48929945346069) (lf 48929945346069)) (node (lf 8412634141899923931268) (lf 1103489669972656136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906480301) (lf 936856480001851424) (lf 15906480301) (lf 15906480301)) (lf 136348502523944)) (node (node (lf 12013854883) (lf 105559156588596) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 134705073340504) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007277) (lf 8781587019075087368230) (lf 2007277) (lf 2007277)) (lf 109960223342664))) (node (node (node (lf 1122439) (lf 7379517368183718068248) (lf 1122439) (lf 1122439)) (node (lf 3557187619) (lf 7822320312737077985344) (lf 3557187619) (lf 3557187619)) (node (lf 53332287332425) (lf 882782497342226444) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440961) (lf 127558247759960) (lf 3440961) (lf 3440961))) (node (node (lf 5435957257) (lf 1008906378532012072) (lf 5435957257) (lf 5435957257)) (node (lf 141300197744817) (lf 112157300310092) (lf 141300197744817) (lf 141300197744817)) (node (lf 125909316706469) (lf 855766396733489174) (lf 125909316706469) (lf 125909316706469)) (lf 3375481)) (node (node (lf 101165338640520) (lf 8412580083304722071596) (lf 101165338640520) (lf 101165338640520)) (node (lf 1646665) (lf 134702523662358) (lf 1646665) (lf 1646665)) (node (lf 3014736) (lf 882802294994272292) (lf 3014736) (lf 3014736)) (lf 1035922479140667403)) (node (node (lf 125905692565637) (lf 1035940071326974004) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 7674512142180183867400) (lf 5302214727) (lf 5302214727)) (node (lf 3449251) (lf 104465416519742) (lf 3449251) (lf 3449251)) (lf 1035944471588290644)))) (node (node (node (node (lf 548899) (lf 1035953267681312868) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 1117018059967332404) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553310987325458780586000) (lf 74772696530952) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227925) (lf 104465953390654) (lf 3227925) (lf 3227925))) (node (node (lf 221195) (lf 8486421091800106762264) (lf 221195) (lf 221195)) (node (lf 105015777091735) (lf 1035933474257322048) (lf 105015777091735) (lf 105015777091735)) (node (lf 794709) (lf 1071984264059142156) (lf 794709) (lf 794709)) (lf 3375437)) (node (node (lf 7748434236364146507923) (lf 1008918473160097832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8338874188302428700867) (lf 8486529211176512684116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 891795195497594902) (lf 128108608413863) (lf 128108608413863)) (lf 83572212269080)) (node (node (lf 4228112407) (lf 8486457131592242069548) (lf 4228112407) (lf 4228112407)) (node (lf 128106595131529) (lf 134701315194918) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007253) (lf 891802892078989348) (lf 2007253) (lf 2007253)) (lf 900819990092513334))) (node (node (node (lf 1597603) (lf 954846689523728408) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 7822338321638029361206) (lf 97318390292621) (lf 97318390292621)) (node (lf 1745107) (lf 882802293115224072) (lf 1745107) (lf 1745107)) (node (lf 3211559) (lf 130854232637528) (lf 3211559) (lf 3211559))) (node (node (lf 13758472325) (lf 1026904285038542872) (lf 13758472325) (lf 13758472325)) (node (lf 1116998273120780440) (lf 9150503904843137646664) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510288977) (lf 828753600833699860) (lf 6510288977) (lf 6510288977)) (lf 3375461)) (node (node (lf 10256632915856673923078) (lf 123152416636968) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 117111747322053) (lf 1026943867457142880) (lf 117111747322053) (lf 117111747322053)) (node (lf 1117020816129425608) (lf 909820588183601184) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 100064618266664)) (node (node (lf 87046201075363972919787536) (lf 1116987273641803820) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1679437) (lf 134704134553680) (lf 1679437) (lf 1679437)) (node (lf 206716307161176) (lf 891813892429758502) (lf 206716307161176) (lf 206716307161176)) (lf 1116998269764829248))) (node (node (node (lf 13221568645) (lf 774702705905336344) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 100062672404534) (lf 7449468971) (lf 7449468971)) (node (lf 134154714382484) (lf 1044942874816839688) (lf 134154714382484) (lf 134154714382484)) (node (lf 3375413) (lf 1044946177512521798) (lf 3375413) (lf 3375413))) (node (node (lf 1695889) (lf 109955995041832) (lf 1695889) (lf 1695889)) (node (lf 12953575607) (lf 1035937872572366920) (lf 12953575607) (lf 12953575607)) (node (lf 15369789635) (lf 1044942875622146068) (lf 15369789635) (lf 15369789635)) (lf 3375473)) (node (node (lf 18143619751945) (lf 7379517379178834346028) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630279) (lf 1103472078054785036) (lf 1630279) (lf 1630279)) (node (lf 909419) (lf 936857579513495584) (lf 909419) (lf 909419)) (lf 819749699241558060)) (node (node (lf 8338730055520019054755) (lf 105560230330420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323533) (lf 792710509358055432) (lf 130306155323533) (lf 130306155323533)) (node (lf 210014640652350) (lf 101166478983210) (lf 210014640652350) (lf 210014640652350)) (lf 112159246467148))) (node (node (node (lf 1122313) (lf 8412535036313332006936) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 8486403099391829803072) (lf 12282388627) (lf 12282388627)) (node (lf 48933972287513) (lf 792723703766220812) (lf 48933972287513) (lf 48933972287513)) (lf 3178821)) (node (node (lf 14026940557) (lf 900825483422728232) (lf 14026940557) (lf 14026940557)) (node (lf 140750441922736) (lf 9150593979034708475980) (lf 140750441922736) (lf 140750441922736)) (node (lf 130307497435301) (lf 738672808166719510) (lf 130307497435301) (lf 130307497435301)) (lf 3473785)) (node (node (lf 10404368998033136959498) (lf 7822320301741961707564) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 48933703852103) (lf 16443113504) (lf 48933703852103) (lf 48933703852103)) (node (lf 811059) (lf 96768029818916) (lf 811059) (lf 811059)) (lf 1116987274648551468)) (node (node (lf 125355399856260) (lf 1008922871206674484) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 675614713043927048) (lf 7449731143) (lf 7449731143)) (node (lf 3178761) (lf 127556503601220) (lf 3178761) (lf 3178761)) (lf 123154362794074)))) (node (node (node (node (lf 1204357) (lf 126450951569419) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 7379562420672666271798) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 1044925282630533128) (lf 123709085556937) (lf 123709085556937)) (node (lf 3227927) (lf 107764488273988) (lf 3227927) (lf 3227927))) (node (node (lf 1269899) (lf 8412670144302153367576) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 8486529200181396406336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 792716007721582612) (lf 1826911) (lf 1826911)) (lf 3342673)) (node (node (lf 10268876947) (lf 1117004865827602472) (lf 10268876947) (lf 10268876947)) (node (lf 55530505183301) (lf 9150621005030519259220) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 7453250302382673575962) (lf 131407143297191) (lf 131407143297191)) (lf 918817895927611416)) (node (node (lf 12819095707) (lf 1026915279752085548) (lf 12819095707) (lf 12819095707)) (node (lf 1044945627757707400) (lf 16443179184) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 974951) (lf 1071984265669754916) (lf 974951) (lf 974951)) (lf 1026920779659116598))) (node (node (node (lf 1409359877) (lf 1035911484024356888) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125901) (lf 8486421108292781178934) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728659) (lf 127555161096200) (lf 1728659) (lf 1728659)) (node (lf 3408169) (lf 7674737351848366751806) (lf 3408169) (lf 3408169))) (node (node (lf 139275) (lf 94561490010152) (lf 139275) (lf 139275)) (node (lf 12819259547) (lf 8486457146985404858440) (lf 12819259547) (lf 12819259547)) (node (lf 141302345490641) (lf 882802293920530452) (lf 141302345490641) (lf 141302345490641)) (lf 3506533)) (node (node (lf 10671562903) (lf 1117019159478976552) (lf 10671562903) (lf 10671562903)) (node (lf 117111478853765) (lf 1117015860944126048) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355080077512) (lf 15570698272) (lf 136355080077512) (lf 136355080077512)) (lf 116557292929064)) (node (node (lf 2885984291) (lf 100061598367796) (lf 2885984291) (lf 2885984291)) (node (lf 5167996997) (lf 134705745215550) (lf 5167996997) (lf 5167996997)) (node (lf 141303956185273) (lf 999900283486847014) (lf 141303956185273) (lf 141303956185273)) (lf 954873081225707592))) (node (node (node (lf 11074183301) (lf 918817891967991832) (lf 11074183301) (lf 11074183301)) (node (lf 106114751766673) (lf 1008906379203444790) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577716423) (lf 1044943974328483848) (lf 16577716423) (lf 16577716423)) (node (lf 3522869) (lf 1071984267951456326) (lf 3522869) (lf 3522869))) (node (node (lf 1695879) (lf 123151745187880) (lf 1695879) (lf 1695879)) (node (lf 105565935550622) (lf 8265096220299510841420) (lf 105565935550622) (lf 105565935550622)) (node (lf 1035953273856082082) (lf 936830092259754004) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3482023)) (node (node (lf 84122774184073) (lf 8264961094718503436332) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736546106405347334) (lf 134705744805900) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7449960551) (lf 15569977376) (lf 7449960551) (lf 7449960551)) (lf 900814492802809900)) (node (node (lf 24741763391493) (lf 109957203165236) (lf 24741763391493) (lf 24741763391493)) (node (lf 1062963875027697804) (lf 630578720528236552) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17249018049) (lf 909820589123387434) (lf 17249018049) (lf 17249018049)) (lf 1026932871938015243))) (node (node (node (lf 79791760533807327459983364) (lf 7822284261949826400280) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 169328347856916) (lf 8265060184905422045248) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526963769369) (lf 101166882062348) (lf 66526963769369) (lf 66526963769369)) (lf 3342661)) (node (node (lf 1543675923) (lf 1026926274868150312) (lf 1543675923) (lf 1543675923)) (node (lf 5033730115) (lf 1035940071595622476) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 891809493309505558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3416479)) (node (node (lf 10335977612) (lf 8486403088396713525292) (lf 10335977612) (lf 10335977612)) (node (lf 44535120437257) (lf 134704133701664) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007267) (lf 882806693040783396) (lf 2007267) (lf 2007267)) (lf 109960223064116)) (node (node (lf 56628540153895) (lf 1117009263874179124) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040730831) (lf 828744803935240200) (lf 16040730831) (lf 16040730831)) (node (lf 3326217) (lf 127556637818950) (lf 3326217) (lf 3326217)) (lf 9060565082))))) (node (node (node (node (node (lf 286725) (lf 1026943869403299936) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 136347495645236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 675614716802023432) (lf 16040714439) (lf 16040714439)) (node (lf 3326221) (lf 122057602613336) (lf 3326221) (lf 3326221))) (node (node (lf 684626317392527492) (lf 7822320290746845429784) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 34638307581975) (lf 8265096213702441074752) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087627) (lf 127555697999884) (lf 6376087627) (lf 6376087627)) (lf 3293511)) (node (node (lf 10403094675) (lf 109957203165224) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 1035944469373599828) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 936849887629803542) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473791)) (node (node (lf 2214846491) (lf 8265060173910305767468) (lf 2214846491) (lf 2214846491)) (node (lf 128106595147973) (lf 134702523777060) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023603) (lf 7305766427282834440228) (lf 2023603) (lf 2023603)) (lf 126452897726516))) (node (node (node (lf 1335431) (lf 136348502524010) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 7527172402059630149686) (lf 1417261) (lf 1417261)) (node (lf 8265082710607389065360) (lf 747672310840082440) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195163) (lf 1071965575314260038) (lf 3195163) (lf 3195163))) (node (node (lf 9887797105876965343236) (lf 1026904284635807768) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653868811560468630) (lf 1116998268758081600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269275294) (lf 81369766297620) (lf 123160269275294) (lf 123160269275294)) (lf 3277145)) (node (node (lf 117108257235077) (lf 1117009263874179112) (lf 117108257235077) (lf 117108257235077)) (node (lf 97926681115941660810297348) (lf 1117015860944044122) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076843046387410583718) (lf 891802890870751264) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1026904286984699928)) (node (node (lf 35736342749209) (lf 8486511174787770613804) (lf 35736342749209) (lf 35736342749209)) (node (lf 99740291179273090748661770) (lf 134704134488144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130743) (lf 891809494383247398) (lf 16712130743) (lf 16712130743)) (lf 1116992772206690358))) (node (node (node (lf 4630618117) (lf 7379472332187444281368) (lf 4630618117) (lf 4630618117)) (node (lf 792728653582860428) (lf 8412670160794827784246) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972254741) (lf 101164197281800) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195179) (lf 7674737355146901635140) (lf 3195179) (lf 3195179))) (node (node (lf 385031) (lf 94564040146984) (lf 385031) (lf 385031)) (node (lf 12752076954) (lf 109958277054536) (lf 12752076954) (lf 12752076954)) (node (lf 17181712592) (lf 855785094202769428) (lf 17181712592) (lf 17181712592)) (lf 3457383)) (node (node (lf 1253401) (lf 954857684640104492) (lf 1253401) (lf 1253401)) (node (lf 125908377182341) (lf 134699301470216) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630361895557480490) (lf 891817184522125344) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126452897726504)) (node (node (lf 12013838499) (lf 1116992771199516724) (lf 12013838499) (lf 12013838499)) (node (lf 5436448781) (lf 134705745281094) (lf 5436448781) (lf 5436448781)) (node (lf 1153058410180968632) (lf 1044946175365038118) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 1026930675532202056))) (node (node (node (lf 188423) (lf 1035911484024455192) (lf 188423) (lf 188423)) (node (lf 12886352016) (lf 9150620988537844842550) (lf 12886352016) (lf 12886352016)) (node (lf 135254024700054) (lf 127552476348424) (lf 135254024700054) (lf 135254024700054)) (node (lf 3277119) (lf 1044957173300052048) (lf 3277119) (lf 3277119))) (node (node (lf 2214731789) (lf 900819985864507432) (lf 2214731789) (lf 2214731789)) (node (lf 21475368992) (lf 1008918473160212556) (lf 21475368992) (lf 21475368992)) (node (lf 195719848296484) (lf 1071984264596013076) (lf 195719848296484) (lf 195719848296484)) (lf 3473779)) (node (node (lf 84122707067016) (lf 7822284272944942678060) (lf 84122707067016) (lf 84122707067016)) (node (lf 15503777987) (lf 134705744871444) (lf 15503777987) (lf 15503777987)) (node (lf 3014766) (lf 765702102512386084) (lf 3014766) (lf 3014766)) (lf 1008900883859898412)) (node (node (lf 29140078338053) (lf 112156226453556) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436465223) (lf 792714907404632072) (lf 5436465223) (lf 5436465223)) (node (lf 3260675) (lf 12349472856) (lf 3260675) (lf 3260675)) (lf 1008922873824018516)))) (node (node (node (node (lf 548875) (lf 123152416636939) (lf 548875) (lf 548875)) (node (lf 1035927981061849222) (lf 1117015860944044084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436448841) (lf 101164196823048) (lf 5436448841) (lf 5436448841)) (node (lf 3260687) (lf 882809992917844030) (lf 3260687) (lf 3260687))) (node (node (lf 900803498022609030) (lf 900803495471939608) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 105015777091763) (lf 9150539929242110165056) (lf 105015777091763) (lf 105015777091763)) (node (lf 794715) (lf 1044943974596919308) (lf 794715) (lf 794715)) (lf 3162443)) (node (node (lf 12013723795) (lf 1117002666804314152) (lf 12013723795) (lf 12013723795)) (node (lf 15235342531) (lf 8486511196778003169364) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 882787996242837526) (lf 131407277777095) (lf 131407277777095)) (lf 83572212170776)) (node (node (lf 2080595991) (lf 954857685043019820) (lf 2080595991) (lf 2080595991)) (node (lf 128106595147913) (lf 134701986922534) (lf 128106595147913) (lf 128106595147913)) (node (lf 1108019663920054450) (lf 7305793448880598712356) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 7113965579))) (node (node (node (lf 1597579) (lf 83566373699608) (lf 1597579) (lf 1597579)) (node (lf 1351104630041640972) (lf 8412616117599299239990) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1008921229187940496) (lf 765686709349597192) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3277089) (lf 114361558040656) (lf 3277089) (lf 3277089))) (node (node (lf 11611021453) (lf 8412724187497681911832) (lf 11611021453) (lf 11611021453)) (node (lf 136902151184537) (lf 8412634141893413404744) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690018385) (lf 7674584206371291693076) (lf 53332690018385) (lf 53332690018385)) (lf 3277151)) (node (node (lf 84022336846697872777953286) (lf 7114276904) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111747289283) (lf 1117019159478976602) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608659657) (lf 101166210138144) (lf 128108608659657) (lf 128108608659657)) (lf 1116976279532273688)) (node (node (lf 10625612834976808763408) (lf 9150611975841031946284) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 113263389532298) (lf 134702926594110) (lf 113263389532298) (lf 113263389532298)) (node (lf 2039929) (lf 1071953479478394918) (lf 2039929) (lf 2039929)) (lf 1026926277485690944))) (node (node (node (lf 9463472261) (lf 8264916047727113371672) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 1008906378532306998) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134154714497220) (lf 7453367386077380771848) (lf 134154714497220) (lf 134154714497220)) (node (lf 3440941) (lf 1044949475913236548) (lf 3440941) (lf 3440941))) (node (node (lf 1187979) (lf 1116987273641295912) (lf 1187979) (lf 1187979)) (node (lf 4362592303) (lf 9150593976835685220424) (lf 4362592303) (lf 4362592303)) (node (lf 6778806307) (lf 7305793440084505690132) (lf 6778806307) (lf 6778806307)) (lf 3441003)) (node (node (lf 18143619768329) (lf 1035922479140732972) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412670170696942895236) (lf 1103490769484300296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307430383788) (lf 107758045659168) (lf 130307430383788) (lf 130307430383788)) (lf 136347495235595)) (node (node (lf 15235080355) (lf 1008911876090232884) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 16443572312) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181868268) (lf 1071947978161979430) (lf 17181868268) (lf 17181868268)) (lf 1117002667811340360))) (node (node (node (lf 1237127) (lf 7527091320773662916632) (lf 1237127) (lf 1237127)) (node (lf 3557187603) (lf 900825484630753344) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769429) (lf 891789696731185164) (lf 66526963769429) (lf 66526963769429)) (node (lf 3473729) (lf 130857453863000) (lf 3473729) (lf 3473729))) (node (node (lf 5436088337) (lf 1026920777309929512) (lf 5436088337) (lf 5436088337)) (node (lf 141300197695665) (lf 1117004865827717196) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132933) (lf 891795194289324054) (lf 130307766132933) (lf 130307766132933)) (lf 3408249)) (node (node (lf 101165338624136) (lf 864785693569187884) (lf 101165338624136) (lf 101165338624136)) (node (lf 44535120453701) (lf 134705744887830) (lf 44535120453701) (lf 44535120453701)) (node (lf 974947) (lf 891809494249029668) (lf 974947) (lf 974947)) (lf 94565113888779)) (node (node (lf 94569074278532) (lf 112157300195380) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 666607517547266056) (lf 6375989323) (lf 6375989323)) (node (lf 3482023) (lf 127556100948030) (lf 3482023) (lf 3482023)) (lf 1035944469373550603)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953265466703883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 162730472685604) (lf 126450951569460) (lf 162730472685604) (lf 162730472685604)) (node (lf 114912858317001) (lf 127552475889672) (lf 114912858317001) (lf 114912858317001)) (node (lf 3277077) (lf 127556101013566) (lf 3277077) (lf 3277077))) (node (node (lf 352267) (lf 9150503878454858579992) (lf 352267) (lf 352267)) (node (lf 101717107859607) (lf 105560230543424) (lf 101717107859607) (lf 101717107859607)) (node (lf 794701) (lf 675621310113693716) (lf 794701) (lf 794701)) (lf 3211601)) (node (node (lf 1220629) (lf 1026932871938015272) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1026937270387376212) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 936831191771381782) (lf 131407143526599) (lf 131407143526599)) (lf 819738704125280280)) (node (node (lf 6375596055) (lf 954857686116761644) (lf 6375596055) (lf 6375596055)) (node (lf 128107132035209) (lf 134705745018918) (lf 128107132035209) (lf 128107132035209)) (node (lf 991351) (lf 909817290588504100) (lf 991351) (lf 991351)) (lf 954863185621057590))) (node (node (node (lf 7158066364012550996100) (lf 83568923836440) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 918834385582129206) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 891809492369981448) (lf 14295916739) (lf 14295916739)) (node (lf 3227943) (lf 127558248497246) (lf 3227943) (lf 3227943))) (node (node (lf 112711552835717) (lf 9150611964845915668504) (lf 112711552835717) (lf 112711552835717)) (node (lf 136351858475160) (lf 954873078205808712) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510288929) (lf 7674593213570546450452) (lf 6510288929) (lf 6510288929)) (lf 3391845)) (node (node (lf 10256632915856606773254) (lf 125351439925288) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907840344261) (lf 9150612004428334268512) (lf 125907840344261) (lf 125907840344261)) (node (lf 136355080093924) (lf 107763951239200) (lf 136355080093924) (lf 136355080093924)) (lf 109960223064104)) (node (node (lf 10625756967207516176400) (lf 864791188308672564) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 44535388921925) (lf 16443179096) (lf 44535388921925) (lf 44535388921925)) (node (lf 25233924184) (lf 909828290939273254) (lf 25233924184) (lf 25233924184)) (lf 918844280247222279))) (node (node (node (lf 10000375941) (lf 819738698689445912) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 1116992771199811638) (lf 4228243495) (lf 4228243495)) (node (lf 14967005383) (lf 8781532959386884407304) (lf 14967005383) (lf 14967005383)) (node (lf 3391797) (lf 936857580050448454) (lf 3391797) (lf 3391797))) (node (node (lf 1302667) (lf 112155286732840) (lf 1302667) (lf 1302667)) (node (lf 12953575583) (lf 9150620998433449492552) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 7674737328758622568468) (lf 15369789603) (lf 15369789603)) (lf 3408241)) (node (node (lf 48930482233365) (lf 7527091331768779194412) (lf 48930482233365) (lf 48930482233365)) (node (lf 56630151028807) (lf 134701986709516) (lf 56630151028807) (lf 56630151028807)) (node (lf 909415) (lf 108857557303328) (lf 909415) (lf 909415)) (lf 819749699509993516)) (node (node (lf 1351717) (lf 1116998268757737524) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 828739306377019400) (lf 130305886822541) (lf 130305886822541)) (node (lf 210014640521278) (lf 127555698245674) (lf 210014640521278) (lf 210014640521278)) (lf 112159514902604))) (node (node (node (lf 40134926016521) (lf 819738702179123224) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466531) (lf 900825485704495168) (lf 1466531) (lf 1466531)) (node (lf 66526426865689) (lf 1044925282898968588) (lf 66526426865689) (lf 66526426865689)) (lf 3195205)) (node (node (lf 11879456905) (lf 954868679756480552) (lf 11879456905) (lf 11879456905)) (node (lf 140750441873584) (lf 8486529206778466173004) (lf 140750441873584) (lf 140750441873584)) (node (lf 9003074085041039229124) (lf 792724803948953622) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3539321)) (node (node (lf 1302683) (lf 900814489514475564) (lf 1302683) (lf 1302683)) (node (lf 44535120453641) (lf 16443179040) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 127555161325604) (lf 679987) (lf 679987)) (lf 1116987273641295883)) (node (node (lf 1026915284114751620) (lf 1026937269984591924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448523) (lf 6051207670890045292552) (lf 14027448523) (lf 14027448523)) (node (lf 3211529) (lf 936857585956028486) (lf 3211529) (lf 3211529)) (lf 123154631229530)))) (node (node (node (node (lf 1335429) (lf 126453166194790) (lf 1335429) (lf 1335429)) (node (lf 10994466657705893576714) (lf 7822284278442500816950) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724066449) (lf 792724803009429512) (lf 114912724066449) (lf 114912724066449)) (node (lf 3277079) (lf 127556503666756) (lf 3277079) (lf 3277079))) (node (node (lf 1400971) (lf 8486457120597125791768) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651925158) (lf 1026926275271098432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338139) (lf 7010438369321756573716) (lf 6510338139) (lf 6510338139)) (lf 3473749)) (node (node (lf 117108257235091) (lf 116554273030184) (lf 117108257235091) (lf 117108257235091)) (node (lf 55531042054213) (lf 1117009263874359380) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 127555698114586) (lf 135805189808295) (lf 135805189808295)) (lf 954846692946640920)) (node (node (lf 14966579355) (lf 1035922479141044268) (lf 14966579355) (lf 14966579355)) (node (lf 1044949476249747592) (lf 134702926528574) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 974903) (lf 828755801064947750) (lf 974903) (lf 974903)) (lf 1035927978913873974))) (node (node (node (lf 2483101701) (lf 83569997578264) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 918834386655871030) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 1071953477465128968) (lf 1744981) (lf 1744981)) (node (lf 3424553) (lf 1044943977952362558) (lf 3424553) (lf 3424553))) (node (node (lf 253969) (lf 819749693805658152) (lf 253969) (lf 253969)) (node (lf 12819194011) (lf 954873079279550536) (lf 12819194011) (lf 12819194011)) (node (lf 140752589668560) (lf 891809493175287828) (lf 140752589668560) (lf 140752589668560)) (lf 3539301)) (node (node (lf 12282175639) (lf 136347495776296) (lf 12282175639) (lf 12282175639)) (node (lf 125907571875973) (lf 1035953265735155812) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076604459) (lf 108863999754272) (lf 61030076604459) (lf 61030076604459)) (lf 9328869416)) (node (node (lf 2886000675) (lf 1008906378532012084) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 1103490773510832196) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153058410315284712) (lf 127555698212902) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 954873077803057163))) (node (node (node (lf 13221666949) (lf 954846689523826712) (lf 13221666949) (lf 13221666949)) (node (lf 105564995944592) (lf 9150593966940080570422) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966907031) (lf 909801897425715208) (lf 14966907031) (lf 14966907031)) (node (lf 3359031) (lf 1044949476315889738) (lf 3359031) (lf 3359031))) (node (node (lf 1695903) (lf 125351036878888) (lf 1695903) (lf 1695903)) (node (lf 1581121) (lf 8412670172889455689804) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 8191291198819703324692) (lf 1876069) (lf 1876069)) (lf 3539313)) (node (node (lf 101715094462613) (lf 8412535047308448284716) (lf 101715094462613) (lf 101715094462613)) (node (lf 12027736546106338197510) (lf 1103472078591655956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1958118) (lf 127558247759904) (lf 1958118) (lf 1958118)) (lf 918828887084204043)) (node (node (lf 55528357437477) (lf 1008916274136809524) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062962225558880396) (lf 5534689829625983565832) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248821441) (lf 104465954111550) (lf 17248821441) (lf 17248821441)) (lf 1035940071326973963))) (node (node (node (lf 79791760605864921497911300) (lf 864774697379168280) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1387137825643986964) (lf 8486421113790339317824) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426767385) (lf 909823891147931660) (lf 66526426767385) (lf 66526426767385)) (lf 3162439)) (node (node (lf 1812111379) (lf 105560230330408) (lf 1812111379) (lf 1812111379)) (node (lf 5570601027) (lf 9150621000632472748108) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041038983332) (lf 96767090294806) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359103)) (node (node (lf 1261716) (lf 900814490588217388) (lf 1261716) (lf 1261716)) (node (lf 48933166948361) (lf 16442392608) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 891813892295540772) (lf 2007251) (lf 2007251)) (lf 9060433972)) (node (node (lf 30239724199971) (lf 123151745499188) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198023) (lf 7010438362724686807048) (lf 13893198023) (lf 13893198023)) (node (lf 3178765) (lf 1071965574777389126) (lf 3178765) (lf 3178765)) (lf 7114276875))))) (node (node (node (node (node (lf 548869) (lf 1026943869671735392) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 1026943867054456884) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040845519) (lf 738665108095631368) (lf 16040845519) (lf 16040845519)) (node (lf 3162383) (lf 15570698328) (lf 3162383) (lf 3162383))) (node (node (lf 7379382255801213173892) (lf 8265042148516679974936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11437512784544503578662) (lf 8412670166292385923136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586635) (lf 7305793435686459179020) (lf 6107586635) (lf 6107586635)) (lf 3342663)) (node (node (lf 12013707411) (lf 1008916274136809512) (lf 12013707411) (lf 12013707411)) (node (lf 15235326147) (lf 116555346821204) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238163494748198) (lf 101165136805910) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539327)) (node (node (lf 2214846487) (lf 8486421102795223040044) (lf 2214846487) (lf 2214846487)) (node (lf 110514274869385) (lf 1103496268921569316) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 7674701308757696561188) (lf 1859795) (lf 1859795)) (lf 126453166161972))) (node (node (node (lf 1597575) (lf 136347495776267) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 7822320307239519846454) (lf 24741897609229) (lf 24741897609229)) (node (lf 941365585509941392) (lf 1044926382142177288) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3178785) (lf 111063023157322) (lf 3178785) (lf 3178785))) (node (node (lf 81000834017446539126980612) (lf 1035911484024766488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106115288719513) (lf 7822338331533634011208) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843297) (lf 999880487445200916) (lf 1843297) (lf 1843297)) (lf 3342681)) (node (node (lf 14295408773) (lf 123151745499176) (lf 14295408773) (lf 14295408773)) (node (lf 112713432342723) (lf 1035953265466703962) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266164902) (lf 90165859352608) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1035911486239457304)) (node (node (lf 35736342700049) (lf 1008900881645305900) (lf 35736342700049) (lf 35736342700049)) (node (lf 113813212455107) (lf 16443113560) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023655) (lf 936845490657034278) (lf 2023655) (lf 2023655)) (lf 900825487650652224))) (node (node (node (lf 2483200005) (lf 7527046284777389129752) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280693907620) (lf 8486457137089800208438) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704818709) (lf 127555697967112) (lf 5704818709) (lf 5704818709)) (node (lf 3260715) (lf 891820484265033796) (lf 3260715) (lf 3260715))) (node (node (lf 647199) (lf 1008900880973791272) (lf 647199) (lf 647199)) (node (lf 11946770586) (lf 1117002666804461640) (lf 11946770586) (lf 11946770586)) (node (lf 1859683) (lf 891813891221798932) (lf 1859683) (lf 1859683)) (lf 3539303)) (node (node (lf 18143619768341) (lf 94564040212524) (lf 18143619768341) (lf 18143619768341)) (node (lf 8412670172896167502018) (lf 134701986676744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676941) (lf 104459510726688) (lf 15906676941) (lf 15906676941)) (lf 9060565032)) (node (node (lf 15235063971) (lf 918839882200645684) (lf 15235063971) (lf 15235063971)) (node (lf 12248998395249496195084) (lf 1103503968455868496) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2105589) (lf 936839987864404006) (lf 2105589) (lf 2105589)) (lf 1035937874518523976))) (node (node (node (lf 319495) (lf 83569997676568) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 1116992771199942710) (lf 1466419) (lf 1466419)) (node (lf 135254830006422) (lf 1071931485487562760) (lf 135254830006422) (lf 135254830006422)) (node (lf 3350935) (lf 8781650092559614853200) (lf 3350935) (lf 3350935))) (node (node (lf 5435957261) (lf 954863182198259752) (lf 5435957261) (lf 5435957261)) (node (lf 106115691389105) (lf 1026932871938129996) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474425541) (lf 96767089836054) (lf 128108474425541) (lf 128108474425541)) (lf 3539315)) (node (node (lf 101165338640532) (lf 864785692495446060) (lf 101165338640532) (lf 101165338640532)) (node (lf 15503843527) (lf 1103472078725873686) (lf 15503843527) (lf 15503843527)) (node (lf 24696963152) (lf 101166882258980) (lf 24696963152) (lf 24696963152)) (lf 1026915279751708679)) (node (node (lf 55528894341157) (lf 1008918473160097844) (lf 55528894341157) (lf 55528894341157)) (node (lf 6376005711) (lf 7231790284410349322248) (lf 6376005711) (lf 6376005711)) (node (lf 3318163) (lf 15570763952) (lf 3318163) (lf 3318163)) (lf 1008922874092453972)))) (node (node (node (node (lf 286739) (lf 123154631311456) (lf 286739) (lf 286739)) (node (lf 126456052375686) (lf 1035953265466703924) (lf 126456052375686) (lf 126456052375686)) (node (lf 6510223437) (lf 855758700152094728) (lf 6510223437) (lf 6510223437)) (node (lf 3326223) (lf 891817192172601406) (lf 3326223) (lf 3326223))) (node (node (lf 1138699) (lf 9150485864056349065240) (lf 1138699) (lf 1138699)) (node (lf 101717107957911) (lf 1008911876090445888) (lf 101717107957911) (lf 101717107957911)) (node (lf 745557) (lf 909804096448970764) (lf 745557) (lf 745557)) (lf 3195211)) (node (node (lf 12013756563) (lf 954875276826345512) (lf 12013756563) (lf 12013756563)) (node (lf 14161633475) (lf 1008922871877861460) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 1044942875756363798) (lf 131407277777063) (lf 131407277777063)) (lf 774702707851493400)) (node (node (lf 4228112411) (lf 8265096202707324796972) (lf 4228112411) (lf 4228112411)) (node (lf 128107132035269) (lf 134702523793446) (lf 128107132035269) (lf 128107132035269)) (node (lf 2040053) (lf 7453367401470543560740) (lf 2040053) (lf 2040053)) (lf 9329000500))) (node (node (node (lf 1335443) (lf 900803493189976088) (lf 1335443) (lf 1335443)) (node (lf 164929764360204) (lf 900819988146356278) (lf 164929764360204) (lf 164929764360204)) (node (lf 1728595) (lf 101166882029576) (lf 1728595) (lf 1728595)) (node (lf 3326241) (lf 127557308973136) (lf 3326241) (lf 3326241))) (node (node (lf 13758505101) (lf 1008889886529028120) (lf 13758505101) (lf 13758505101)) (node (lf 105565532897432) (lf 8486421118188385828936) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332690018337) (lf 738671708655091732) (lf 53332690018337) (lf 53332690018337)) (lf 3318163)) (node (node (lf 10256524826167014998022) (lf 136347495645224) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125907840311491) (lf 136347495776346) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835915977) (lf 891803990382395424) (lf 136904835915977) (lf 136904835915977)) (lf 9060122664)) (node (node (lf 10625756950164884619280) (lf 1035922479409578028) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 112163810721930) (lf 134703329247300) (lf 112163810721930) (lf 112163810721930)) (node (lf 206716307161176) (lf 855785095410728998) (lf 206716307161176) (lf 206716307161176)) (lf 1035933476472012864))) (node (node (node (lf 10000343173) (lf 8412490000317058220056) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 1026920777310224438) (lf 3154468903) (lf 3154468903)) (node (lf 134154714497172) (lf 7674728314962298044424) (lf 134154714497172) (lf 134154714497172)) (node (lf 3457325) (lf 999906875724726340) (lf 3457325) (lf 3457325))) (node (node (lf 1187975) (lf 100059182432296) (lf 1187975) (lf 1187975)) (node (lf 4362592287) (lf 1026930673317609544) (lf 4362592287) (lf 4362592287)) (node (lf 7181492323) (lf 7674728321559367811092) (lf 7181492323) (lf 7181492323)) (lf 3457387)) (node (node (lf 48930482233367) (lf 94565113954348) (lf 48930482233367) (lf 48930482233367)) (node (lf 8412670172895966150788) (lf 134699301928968) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 999906875724562464) (lf 1957999) (lf 1957999)) (lf 94561490010123)) (node (node (lf 12013887651) (lf 1026926274868150324) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323589) (lf 134705745477726) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449862207) (lf 1071984265803972646) (lf 7449862207) (lf 7449862207)) (lf 1117002668079775816))) (node (node (node (lf 1368199) (lf 7822239225953552613400) (lf 1368199) (lf 1368199)) (node (lf 1499315) (lf 8265042170506912530496) (lf 1499315) (lf 1499315)) (node (lf 53332287332377) (lf 909804095509102604) (lf 53332287332377) (lf 53332287332377)) (lf 3522881)) (node (node (lf 9731940489) (lf 100062672109608) (lf 9731940489) (lf 9731940489)) (node (lf 106115624272048) (lf 8412724216084984234060) (lf 106115624272048) (lf 106115624272048)) (node (lf 130307766132901) (lf 82469277925398) (lf 130307766132901) (lf 130307766132901)) (lf 3424633)) (node (node (lf 1269787) (lf 9150449846254446313516) (lf 1269787) (lf 1269787)) (node (lf 48933166964805) (lf 134701180551200) (lf 48933166964805) (lf 48933166964805)) (node (lf 974899) (lf 909823892758544420) (lf 974899) (lf 974899)) (lf 94567328989228)) (node (node (lf 125355869642914) (lf 1117004865827602484) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 8191020976244990836744) (lf 7449731147) (lf 7449731147)) (node (lf 3547567) (lf 891820490170613828) (lf 3547567) (lf 3547567)) (lf 116555346771979)))) (node (node (node (node (lf 1106053) (lf 125351439925259) (lf 1106053) (lf 1106053)) (node (lf 162730472685576) (lf 1117019159478976564) (lf 162730472685576) (lf 162730472685576)) (node (lf 123709085573325) (lf 792723703497785352) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162391) (lf 891820490707484740) (lf 3162391) (lf 3162391))) (node (node (lf 614411) (lf 954846689926742040) (lf 614411) (lf 614411)) (node (lf 105015642841239) (lf 1116998268757950528) (lf 105015642841239) (lf 105015642841239)) (node (lf 696397) (lf 6051207677487115059220) (lf 696397) (lf 696397)) (lf 3244369)) (node (node (lf 46732801155093) (lf 1035940071326973992) (lf 46732801155093) (lf 46732801155093)) (node (lf 42336097181763) (lf 9150611997831264501844) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407143526567) (lf 8781587010278994346006) (lf 131407143526567) (lf 131407143526567)) (lf 900803497418096664)) (node (node (lf 6375858207) (lf 9150539918246993887276) (lf 6375858207) (lf 6375858207)) (node (lf 1044949476249747652) (lf 1103512761730449446) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121147495) (lf 127554355396644) (lf 8121147495) (lf 8121147495)) (lf 100064618561590))) (node (node (node (lf 1089541) (lf 1008889885857480728) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 8265060179407863906358) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 936845488643768328) (lf 14295916691) (lf 14295916691)) (node (lf 3260711) (lf 130857454469230) (lf 3260711) (lf 3260711))) (node (node (lf 13758734477) (lf 9150620972045170425880) (lf 13758734477) (lf 13758734477)) (node (lf 1116998273120780440) (lf 8265096218100487585864) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510223393) (lf 747678907909849108) (lf 6510223393) (lf 6510223393)) (lf 3424613)) (node (node (lf 100615582834835) (lf 1117018059967332392) (lf 100615582834835) (lf 100615582834835)) (node (lf 112713432342661) (lf 1035951066711900256) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108541542600) (lf 108863462883360) (lf 128108541542600) (lf 128108541542600)) (lf 109960491499560)) (node (node (lf 1335331) (lf 900819985864507444) (lf 1335331) (lf 1335331)) (node (lf 5436448843) (lf 16443572408) (lf 5436448843) (lf 5436448843)) (node (lf 141303956300009) (lf 936849888703545382) (lf 141303956300009) (lf 141303956300009)) (lf 918844280247222283))) (node (node (node (lf 11074117765) (lf 864774695634239512) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 8412724203990356328502) (lf 7449468967) (lf 7449468967)) (node (lf 14967005335) (lf 7674737322161552801800) (lf 14967005335) (lf 14967005335)) (node (lf 3424565) (lf 1044949476047454278) (lf 3424565) (lf 3424565))) (node (node (lf 1695883) (lf 116553870114856) (lf 1695883) (lf 1695883)) (node (lf 106115691372703) (lf 1117002666804592712) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 891794095985967124) (lf 15504007363) (lf 15504007363)) (lf 3441009)) (node (node (lf 48929945329673) (lf 7822239236948668891180) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027628456416746422278) (lf 134702523580428) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 909391) (lf 127556636950560) (lf 909391) (lf 909391)) (lf 900814488306286599)) (node (node (lf 55528894275619) (lf 918844280247222324) (lf 55528894275619) (lf 55528894275619)) (node (lf 1062963875027697860) (lf 7231754255613330292744) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 210014103650366) (lf 7453367404769078444074) (lf 210014103650366) (lf 210014103650366)) (lf 1008918475777507404))) (node (node (node (lf 40134926082057) (lf 7379562404179991855128) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466515) (lf 7822338327135587500096) (lf 1466515) (lf 1466515)) (node (lf 66526963769417) (lf 828753600296828940) (lf 66526963769417) (lf 66526963769417)) (lf 3227973)) (node (node (lf 14026940553) (lf 105559156588584) (lf 14026940553) (lf 14026940553)) (node (lf 1597507) (lf 1026932872340865100) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 828753600967917590) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3187075)) (node (node (lf 1269907) (lf 8265042159511796252716) (lf 1269907) (lf 1269907)) (node (lf 48933166964745) (lf 134703328296992) (lf 48933166964745) (lf 48933166964745)) (node (lf 1666396739890462770) (lf 1071953479344177188) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116987274916986924)) (node (node (lf 125355869642884) (lf 1035944469373550644) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448519) (lf 6124994647185017716744) (lf 14027448519) (lf 14027448519)) (node (lf 3227913) (lf 108863463030854) (lf 3227913) (lf 3227913)) (lf 126450683035659)))) (node (node (node (node (lf 1597573) (lf 1117019160485757030) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 864791190053584950) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085556881) (lf 828753600028393480) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293463) (lf 936857586492899398) (lf 3293463) (lf 3293463))) (node (node (lf 1663115) (lf 954846691000483864) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925142) (lf 9150611986836148224064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913153249393756454942) (lf 675621313871790100) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3539285)) (node (node (lf 14295408787) (lf 1008922871206674472) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 1026943867054456922) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 1044943975536443418) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 83571944144920)) (node (node (lf 12819095703) (lf 94565114265644) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 134703329181764) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 101166882275366) (lf 7986798647) (lf 7986798647)) (lf 100062672109575))) (node (node (node (lf 4630585349) (lf 1116976278524985368) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 9150503894947532996662) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704933445) (lf 882806691161735176) (lf 5704933445) (lf 5704933445)) (node (lf 3457321) (lf 8781587032269226901566) (lf 3457321) (lf 3457321))) (node (node (lf 385041) (lf 864785690750451752) (lf 385041) (lf 385041)) (node (lf 12013887643) (lf 9150539933640156676168) (lf 12013887643) (lf 12013887643)) (node (lf 15101313232) (lf 936845489449074708) (lf 15101313232) (lf 15101313232)) (lf 3359079)) (node (node (lf 12282159251) (lf 819749693805723692) (lf 12282159251) (lf 12282159251)) (node (lf 125908377247941) (lf 9150621013826612281444) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098570) (lf 114361557975072) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 123154362794024)) (node (node (lf 3422904355) (lf 1026920777309929524) (lf 3422904355) (lf 3422904355)) (node (lf 5167996941) (lf 134703328460868) (lf 5167996941) (lf 5167996941)) (node (lf 9445854497302812360888) (lf 1071957877524906022) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 109960223211592))) (node (node (node (lf 13221798021) (lf 83568923934744) (lf 13221798021) (lf 13221798021)) (node (lf 12886352044) (lf 8486529194683838267446) (lf 12886352044) (lf 12886352044)) (node (lf 135254830104774) (lf 1044946173351772168) (lf 135254830104774) (lf 135254830104774)) (node (lf 3424567) (lf 1071984268219891786) (lf 3424567) (lf 3424567))) (node (node (lf 927828394321723526) (lf 126450682724392) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 21475369022) (lf 8486457149184428113996) (lf 21475369022) (lf 21475369022)) (node (lf 195719848542276) (lf 1044949472692011028) (lf 195719848542276) (lf 195719848542276)) (lf 3359091)) (node (node (lf 101715094462601) (lf 819749697295401004) (lf 101715094462601) (lf 101715094462601)) (node (lf 13490512067) (lf 134701986775060) (lf 13490512067) (lf 13490512067)) (node (lf 1958094) (lf 792724804888477732) (lf 1958094) (lf 1958094)) (lf 954857684640038923)) (node (node (lf 29139809902597) (lf 109958276907060) (lf 29139809902597) (lf 29139809902597)) (node (lf 1062963875027648652) (lf 666607513789169672) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303889002688) (lf 107764488994884) (lf 141303889002688) (lf 141303889002688)) (lf 112157300195339))) (node (node (node (lf 79791760605869320014209030) (lf 8412580072309605793816) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1387137825643986964) (lf 918839884214009920) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691900407449987481672) (lf 127555161128972) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3211591)) (node (node (lf 5570207763) (lf 1116998268757737512) (lf 5570207763) (lf 5570207763)) (node (lf 5033746499) (lf 1117004865827848268) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 127555161210902) (lf 1892455) (lf 1892455)) (lf 3383707)) (node (node (lf 1261708) (lf 9150485875051465343020) (lf 1261708) (lf 1261708)) (node (lf 48933703852041) (lf 134705073340448) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007219) (lf 936849888569327652) (lf 2007219) (lf 2007219)) (lf 123154631229492)) (node (node (lf 88858040197222780681601030) (lf 125351037190196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972619) (lf 7231799291609604079624) (lf 14966972619) (lf 14966972619)) (node (lf 3195149) (lf 127556906254410) (lf 3195149) (lf 3195149)) (lf 136348502523994))))))
set_option maxRecDepth 524288 in
private def p28058 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6a33dc6670cf51a9636886a48c5b1b4431645e18df2178233ac6f90ce915de37385768d531b942bb45e58dbe15da24cc6a9093100562f280148bc3178400a4f5981d2018c7ac4ef380ce3bca787c10100ca3c3a7d2c0ef009a3c227d1c5a11dc13b8e2d18ee28b8b163c2e240b9813202e227bc59109ed082603782088757027c1d543af813e0eba106c06f0419082e037820a841f01bc1074223813a088a2dec58f0b79113e2c9844e86d301c41b4414380da050a043c06b010d0236035808c89eb164427a44fd8b2213f227cc59109f113ee2c884fa88a7164c229444d8b261132228c59308a1022603580888b7f163c2df45c38b1e170a2e0c58f0b813d760ae8f5c9d2b014474a4f1581ee3c52108c06f04213e862a385cc9eb33d6403c4f9f87a2109a327c6db0c9d198e2ee8e7c8c6b18d437486629d6b014475a4085809e0212311c6f70c453e7607d814702593e6e15382649f3303d41324f97871611927cac1e11d053e4e0e081f28d5b07040f8460d86c61192065c0cb0c1a1b44356849e9d0f014c7434f9180d601440444f8f880614a27c6c38d01113e2e07c83f701bd3e2607c83f901bd02160ad80848c2b1b4430a4f878cfa17ca2f4c063012e17a47b64f858dba3e0e338866f05c93e0679c82789de7093c7794f7f82b206ba347c6f90d1d3df604e80de875b027c1d64f7b81be02640bf4f7981e23de21d8c09f07613de603780de9eef0dec2094f7581a609827b9c039014d3dc606982649edb0f8c03182ff1ed93dbe0318f6d86ea0d627b5c4010abd183e30780ca825f018c0a6812e9ed303441304f678bee1a5a303c60701951b8637d86e10aed3d160a68f449ecb018c109803d00f13d8e16e82649ec3018c0a681328ccb1b443324f07802a032c78385e08cef1ba433b4f5f838609227aec1031e4d1a1e3338686846f015c11b8f5b838607b2304c60901953d6679081ac9eaf0a441794f1183823c427aac06301c6028c03d8f538bee180210ec09504393d467738f4f842a18fc37946558df619527a6c05b00ae060a7a5c24704963d2607882649e8f09ec08a81649e8b018c0748187035a04b47a1c61b0c553b6e068826484ff3b6c13f4f4181e208f412e4f3f8dde19aa79ec4a50806119279dc6590c7f1b6c31f4f398cb619c437a8ee69e27034406c8f128ddf1bc43774f379e3609ea79ac5210a4a3cce202855e9e630fec2af46118c221be42fa4f2f87f6037a796c1c103d93cae02b817e9e4f01b40cf8f269e5303742af4f278526050a321c6f70c853c962a989389e471ba431a4f218c5617de37485f69e3f01940974f1d829a06b22f1c0650bc53c6e76d85b08cab195413c45ff8df217fa78cce750d65191637c86449e2f019c78b4ef787ea3bda2f4c687019617a4307460b8c16032a357c0cb06b2182c340c6e90d0118e631c86af0d093c5e0de82009def026477b4f1580a23a6a789c04f0109252e4a580ca8c2f185c065461b8dd2186a4a5c61b0dd2182a30bc60d0c3a04b22f1c0cb0c16178c30d813483c71bdc30b41db83b6078c0ef894a9e0701947814ef181963bc42f94f1180de0a441044efd82be1192318cefd0c613c3e0c6812c9e1b14b40f94f0b8dee18c2784c06b0109189637c86248cfb1bdc33e4f078df21822782c627035d3c0e0808f018196182c2f1861b025d3bfe30b8efd8dee17ca77dc6291df31be43084ef787960eb2751c09f1d45179e2f386389deb1c04365c6fb0d9507de078826083df07bc00e81f69de706f40ff4ef18dee181a777c06f03820822045c06b01153bb603781c104151b662b285ed8bda1b62775c5951dae174a774c01f006607b2744c0531d1139de24789a08dfb165473b45f18dfa17c43758ee78b2a16c2772c5ab054e04f4138829e8cc3164c199844c8bdf17bc3304ee38b2617020e5c1cb039a1632770c58f0a5e16f276bced70df93b7e09e82a09dbb02bc1ef45d58dd617c437e85950ba93b6e3768ed98df619522f5c6ef0bd619ac16f4ed78be21bac2d94ed58b4a163c2ed82a90b813b4e2ca85b29da33a9401a4ecf8b3a1752766c1a905c1197637f865c9d97164c2198123089d3b2637e86ff0ca53b1e134827a8dc71b8c2bb4ec58bd6197c1444ec385860b1413a82228caf1bc432b4ec1815e05fa0d3c1a705c93afe2a3833f07ad10b62e885630dfa1bfc36944238846034c2164ebd8b22113275dc1c503860b1a75cc2c71d6f02740e182229d6b01ac07a808487530c241d44eb3813e0ff418483b09d63142c2c645c58bb21712757c5a30b853ab61b98c5a9d571a0c30ec6d10c393aa61b485118a1614442c64ea781ae036c01a4ea5838a071c2c64ea387fe0ec2750c5a30b793a7e20380de9d3b16042c384629d3701ac1ca80889d33163c2e24e9787f210aa74ac06b01ea0222233c06b072602221d4c09f07fa0ea2230c4670b061182749c4bb0b993a461fc842b01a21292747c5dd0b993a3623184610b4e3a2a742c09f06063a12745c3f700e20e0c18083689d1301ac07b839101113a1e03580f70722021a742c3c907ea0ea2741c5b109c23a0637686b58df61ad273fc57d1cfb152c2e64e7b8832108406f4e798b2a14a42a78e778b62174c3758e758dfe1bf2739c5870b0608242924e718b3216ca21bc435086e00d2108c1c9042139be206841115e5) (q (ReplayFast.packedGroup 6 0x435635186d6a1a707ec6de50d18bb61b0a867c4d1219b0d8c29250cb8bb616fa864c52d09e9431e0ee84e4a18b10342b14f0785fe3c1a861ce750ba5430613d90bf8cb61bd42d950bd8b221f2285dc099013a09241228549214942e635c86588c1b169c30650b78dde16c285ac4cb09c142ce04c80290032026c0948180a1630e842a250af803200ac0f650ad807201e2855c265048942a612480cd04c9429e268858ca14b006401581f2a14342842d850a38b32428a762cec50e05428e14485b3214317bc37a509f9d2a0bd284ec42b07b5426e01c807b1ea61b6a84cc099013605fa84bc099013605ea84ac5a30b81424e0668260a123168c2ed85c0a11f0724105508d80b202e20e7c1cf03a21632845c58d03a20b1a727c0552111353e0a881329a9b353425684b91a9d353672784b11a99422607882330171421e2cd85d2a10b386c1bd8e2ca1070fdc213508189ca41fe74085b0a0fb0d7c01a506f80da41ba83dc4cb09c541e62b290778bda1bca83ac2ff07d60ddc80ad01506ad41ce2ec90718b460abc2e0506f80e211827c3c3e506ea3e1c1ad506d80720ee4052506b80b604a27dfc0491f7d41a622284808c230df4222807b0c220462780c0651e01419e26b85a90b194196069820b003a02223eec3fd0fb9252e0c3894b0265418e2a090618592086c160505f81e202e282ec6570cd5416e169826f0581416605b81829037206c17a50498aaa1592818c55510431044216481b9fbe131240ac4c909c1199e28286670d651fde2ed85cc8fdb154c2e9435186a220543fb8097012a206c2a184cb0d9a1a8c26f848f062a1fb2404c5d90d850d468188809209220842ec835120af14c43615055889a161c27a5037883613123b5c2ad0b810d46824882106a217643b547dd86120da23b5d03110110d461a890370ed50d4682488210b1e0d4440a87c98a9217321a8c7c9209220842c78097012217342a587dd10360c6c1a85037812e024404a822b0c921afc81b47ed9ff21fb2829c4df0d461b32349c27d078f15cc2714351881a409434983c6868f0d1c00f8350a0a317b42b5504f81e602e2826c57309bd412677386ed0d964122825c091012a08aa824c097012a40da14fc5ab053d411e19c8452a08b177425e504389361742820c26905960a2281fc58709ee13d402f8305069140f6219844ea0771afc3245039867e13ea81bc81b0a87154c2a146938d7e1a4a81ac5ab027a118a819c4d500693e862c88fa0a06312343fb502f862a137a816c12708a140ae26a84d3006940a6091844ea04f0ce42265025812e025481050238dde1b32810c4cb0a893dee00d81ec9d833b047bd4fd3835a3f4c051501f875a0ec418183dea03b016c0f9501b8bfe19fa7c3cf8700f940662c881f2a02f00fc1b88359202b3e1c03d5013a02237dc1be8deea0230dc41bb8df0a01f152c1ee500d81a6157a805c0a31fa606ba233c05308cd40260ae8142a00f1634752803509a607d2096c193050a04b2802c44f069d400e07380450786029a800c0f904c13ffe05b817e861b00f403e430b861a0c2c2c64ffd85ce3fd27fdc3f706d13fe6219844c9f5b09047d64ff783723d940ffc63103fd18e631c82029feb03e41324ff380da067c06f4ff189e214ea7f7cf5301493fb60d081429fd703d47dcc04f1f713fa67f182da9fcf03e42134fe585d617327f1c26f058d3f8616a80de9fbf068c7c44fdd83463a7a7edc4330cc13f6625c84129faf0be41ab4fd5835e02947e9c5ff0c513f4620385608c7318e41ad4fcf8c2618027e6c3c301493a6e07b8e9a9f9709e476c866905bd3f2625c81ae9f8f0fdc2124243848617327e2c5f90c5a06ba7e1c00706ad3f0633a83b306453eee0768fba9f7f111408c4fbd9d7607b27ddc4b91e0b181c7824fb982c23c227dbc61500293ed601281ec9de718c47794fb3880a0c041b44fb18bca194a7d7c2f906b13eb61e980b89f57067c7d4c10302853e9e0c681011e3d3e7602080a29f1b0c041c2834c9f1713c41a64f7788d606ba0b8c101030a17f431181709ee713c40f74f6f81e60f4405c4f5586020d32757c6011d5b186c78f4ea98cde0b82750c307060a163237fc05704860f5405c46fb809e3c22332c5ab05490a8e2d5829c85370a6c2c282a2826b040409a46478c8e199416846f980e23aa22f4c3eb0bd11bde0758f768de302447aa46e98b1e3aba373c1871f391b960388f8c8dc701c47c5412f830e04ba36fc3e51edd1b6e0488f728da3016c0f646cf86fe3ab203ec06300f901e6031807880f7018c03d407f80c601fa0b8c09302e107fe03381fe814f0244053421f812a087a0b9c09302e50d6603483588147024405143a5812e0e921abc06906ad0d76034835c86b701a41ad420380ce080a102c067040908060338200826b019409a413180ca04c2099c065026504b6032812c8747025c1d140a581220292054c09101511b0e2c78ea0810b01b404246b78de21b8a358c6f10d85197e378865e8c7b1bc431e46a38de21ada325c6fb0c951a3637486a28c271ba430946078dee181a338c6f70d1919be338866e8cb719c432d46518ce21942320c6710c811a2e358868a8d931b6c36746c58db61b12344c6db0d111ae636d86b88bcb1bfc2f246bf8dfe1b22333c6ff0d7d126633384988d4f199c353469b8cce) (ReplayFast.packedGroup 6 0x1b470f8dc11a2203ec89682dd05ce2fa47a2514fa23e2d3439f8153022a01c4036806b1c3e058c8a8513d80e2453c1098d6ca23f2d3439f911f022a0dac06d80cf084e033c038905907a20984809511f8e7e04540c14fb5802e3ed25a6c07100d61cfc6208b4d18b132b604a81bd0bc1300607280a4969b300421e807100d61114625836b195a01c40358b4d1c4230d2600c06b00e201b4600814b022a40460b2903d0e393fde02081189f8b010407287ea9e37161c2284f17a0ee158a6c9c14d1b25398626884f49c771bcc2da4e21a25a37de17685cc9b870b9c8964ce18aaa140a234c07100da161c2c08468988715541659086987f0ddc1b78c3e8e7f1cfc24d906e97df03642ee82da977f17742604b4b80e2310c5a5837706ea38b25a5ce2106fe387a3e4c37706ea398a39fd13b169633843e4873f098a0dac1b8837719c22efc06d80cf1c76109a39fcb4b0f9240445a587c906ee381c5a587c906ee01b467e873f16961f241bb916d00de00946d48d3922c603a40a6818717de35ca6c9cfc500f135560f38281178742e42724bbf99a22efa3e4d13b169633843e484c4977b093c78b47c9969601b40388bbd1a2644ec39f8d55029a03a45e1806f1b8633848b680251bee3d946c986d10f9240726fbc06d00e2344c6aa8187029a03a42fc862d03660b747fa8df6999f036c0678cce9bf3036c0678df9084d38061098ff6977b2d2c1be913b19c20dac06d80cf00e2109c7008bbd202638ee73e82609c03033c1b580db084e44ec5a58ce119a237e61e785cc99c301c42ee8ce11c0212ec7fa8df89c0301c48968df506fe37da670c5dd06ea0ddc67084bb225a3802670d13d1cc12d2e89d807100d62d2c67084c50bba44b461a4ce199c2131403585dd225a30e2670c06b06e613142ee912d186d335e2ea8ee6988701c40358c41188a0dcc6214b4b86d6036c0678427227641bc66b8ce100e201ac5a78b4d06de2d2a670c4bb019e01ac67085cd0a96098461c4ce189763384749806b00e2033c2a5826118693386067806b06de17342a582611865335e1b58cd1079e44ec749906e99ab3c6c7634c2997a6305c1138c2899a3009c00b85930b220d32667c3cf084d32d60118017196933360678260996b164c0944cad804e005c1a685470691308e69f83751a792fbe7e28f6497d71bb476c8ec697d30a1471d4be780e201bc6e18c231b812d8e72b837f1cb11cfe39f807100d62fa45b18cd506fe335a38fd03d0e3a123c38f4b6380d601c439f8be906d6335c1be8beb19991cfe5f3837719c62f9c8b6836b16c6447c1b88375199e1cfc8908cac8e7f01bc65a82130e7d2d8e1b58be706e20ddc1ba8b6297d7036c0678f9f03052d8e670903d19b62d8c25d915519a12f9e0358bef22e644ec2d185d917da16f41b9836f17d645d45f35173a2da01ac5f790f900d645cc1b9836f17d62fc45f391750e4211f4408517580d62d0c1b5903d097645568aa85cca2e701ac5f651718bca1baa8b7c6830d021874305800b1e3d45b6253913aa2d7134427b51698b0e160423251678a7614e426884faa2cb132426f516389e240728b0c5a72281149e76c82808a47149c2c0852296c7009c00b85930b220d345b1515f9c620ddc7114e199c3e0dc470c4f8b804e005c7c5512ba25244aa890c4f122413286038806d19da0524650515d8b2a17428adc54b016e0f7a781c18d1e05456632a86ec9f9f079c27247eb814a3f3c08c473b8fd61cea70bc37506f6385a8abc5f30cfa0d5a80dd01b01494556013801709da0d32865c5a50552432a8a9c7c903e5454620887209f9709a47e5501785f2405a8a7c07100de3692611c07100de01ac1b9837f18454536038806d08c93ec67d88278a29720548a4d0b904f1451e16482a49a4f33cc60c814d1a4d45160ab8caaa287168c8a04c9980de01b4035914317ee055c64c514380de01ac0a8814b17c54506038806d227f10cc23247eb8fd607ec3ca513d9fea3812897c70b225e1c5289dd06f01b603642525139988a053c5fd51378aaa174289ac2dd225944ce1658ecf22630b7c3378706a25f07ec393512d819e0992895c06f1b3d44a61098d66a24f152427e512580e201bc891c4d10a4935f6038806b1882084c6be5121802e00940f9511f81b6033c215511d8bf21a0c1ba8357000e01ea88dc5870b16074a88cc10f020e05f288bc26f0585445617c836f06ad444e2268128a2230d6406482008d230134077808687470f8c1da83a3064219dc348510f9d4e0da2886c40506d1442e0698560a2130f34883c303075544160e58208826b063409a431188720c442c65103849e0812880c05d073a0d2a87fc0ef011143f61a2805b09f543ee25e906f1cf543e6036806b02c943de37686b509bd43d621985ab0b191a7e027808a8d2710d41a545758b4a14dc2de4571863a1a4c22485710aea138c85c827a8d271a7434f86b90cb61a4a879c57304f943c618e90ef8996137a876c5ab08c509fe87686b909c215b42b9827f0b6143b632c86f304fa15bc2d850eb8a7e3bd42e850e98daa15aa873c17f02fa015405c50c989a24322872c5ab08bd413632b86a3209a09ea871c55320a7132c829853ea1c31544267853ea1bf152c05b8248a1bb0cac19e8034a1b70b2c17050d9983e36c41b88db2a1af36746da853d1b7d))) (q (q (ReplayFast.packedGroup 6 0x39827dac6cb1f5b1b542b14f9f8822158a7c5c59b226d3e1e24689f29eff132c6924f778b46117a7b2c5a10a3d3d662aa8b189bd7173c6f54f458a4e1bb27a0c03504ee3cb621d858c9dff132c7ca4ed791c2285486989c29d5f42146224e4b803e07ca71cc5790b99389e12d824c8fef163c3fb45d58baa16ca710c1c309f5387e20d84bc9c37154c7754337866e0f7a70cc65b04f52fae5f58e709c2f0d0c6fdc1eb09f535362aa9086929701944a5477b800e1dea6a5c5951d05329e2d385389797408c2a147bb800e1eea5bfcbcb095a12e45bf4ca3994612b425c8d4d088a329a651cca31c9612bc6a54bcb96fa12c45e54cdd88d611b44f04ca3888a33742578ca29bf30394805435d81ca0d72670c59b19c137d6075911c87470bec1d14def81d23dfa6e1c0eb1f0d17a607585e89b83164c87a4d9381ce3f32378c0390de12fa60ce8be8980301046004d8581ea09826bfc2cb1d9d35f60d182da9af703cc7d646e780ca1b9a372c0f50dc91b6e07186da9aa7176484a4d49809a43fa6a2c2ad212134fe2e484bc9a7b1db42a488169a6f14ac2de4d2f84de0a72692c1e109c1344e2a985628e9f1e342a98d130e9e025c04880951a2b08ac32486bf0a85344e2a487830f1a4094688c6cb1a1b1b542b24d0583ba2052681c02f003607ca676c1c1041933461858ffa999f408c2d94ccd81920d6a656c56b20ee16d2650c58b054131b677f807a98bb014479641bd837a440a62ace291c6e14f46ea4ad38aaa154c5694b638b52134428f47c9858e08c475c46cf8f92318c3678c648f931f245b14c3f89ca30b686a8564984701341ca90fe9843070c0f84c038b1a3a845ffc4d900691c262ca870897f714348864bef8392088a5f4c3ff09492f6e0858f2697af040c1479008969b169c28f4667899220542aa86669697072c105473f86f20f0c02280e707ca0be488a867f0d0219d434b832108de104a390c2f907ca400c300868106ad1c7e0298393010d1c6e2cb84c921ee16c2096d1710b61001e0368007025a1c6c1bb836b06ea34541b88d0d17d233f238dc06d00d60dac602837306de300c5ff8be917f11c2676b85d086bb01047ea41fd822a40f20b1c5eb0b6901860728fd2800f1cfc0038149022a01b403581650e3d001e89d8061000e1cfc0a5816303fa0d562ec84c483fb01ac08a806d02ca1cb20b1c06100d61cfc0a5811500da11c480840078e7e0184096814b06de03ec08a836b00e201b4035816508c244ec25d81fd1822061c78f86190c42186c2ff86870c56058c00341fd99a237e2003c36f06d6036c037806b1842001c39385010ac23152003c0db019e01ac27f835d084e001c17f83b3180231341e58bd682c703041aa872722c23ddc38e40618e7e03ec096811500da01ac5a58c1302ca061c03083e506aa0fac63087271e3e31748b086191d0a1c742ff8c510632012438d8c0107962f6a030cb4b00d61cfc08a806d02ca304c0378c2502c604b40308283050a31240fe806b0e7e0454036816518c210443908bef098907f60358ffd18710186384818700d601bc61280fb06d6033c03086e70c322d3430b80ed01ca31845ed8c3903fa314417c8049195a30b45eac23304c12d36037806b184a095461c8dc318912d2e035873f028e304a0b1c73f00d6058c5a58149029631125a5c12d00da01ac5fd83771a0d058e5a5806b02c604b45a68c3f18892d365a683b30e7e01ac0b1836b03fa2f54020806d17f603ec60681871d5e30025a6c73f022a0dac0138017062d07f606d80cf1f3d058e0b180e3025a0dc41bb836b01b6033c0fe842719060f4470d41fd80e2058c0748c2282c704b41ba807100de058c0fe8e191b6e38bc7b291211afd07f60b1812d06e20dac06d80cf00de07f45d78db11eca35ec6ef82611fea08fc5a641fd8e7e00ec0b1807906d607f45f4912122552fa66678cd101b6033c7fa8b4d9d1e10aa0fec07122bd058e5a685f303c617d439f803b025a0ddc08a806f00da01ac03081630e122fa46a08d071b723a14373818701f6389c1f582ff03f92fa639f806d0be6078c09683751a7e34145f3c18701f63c7a0fec1fd0bc106560ca8f1e83fb07f43034b4d825a0dc41bb8e1a862f40f41a4412d969a1cfc0388be71a7a34dc0968ccd048201c45bc8e20825b01c40368ced01f601bc6978115194200ec1b58061004e005c636809101c604b430080a3014a08941d98fb51a4a3d940dc85f50bc23be418b81191a9210f41a4412d80e231b4071806d19da03ec0378d2f022a328401d836b0bee184c30d8f65023204b4692843d1a8a355c7c58ffd1a920dec6a94be7969a01c4036911f17ce2fa40c38d1106fe344a5f4c0711bea2d3439f815301d200ec1b5837b082206bc31585f70c2601e489e807100da37bc6fd8cfb1f1603ec21e811897cf2d34074873f007601c408a80cf00de01b45f4841117ce2ec46d98d03229e385c0c38d93030635f437f8e8f1e812f9e5f48411169a0dfc1bd873f02a603a401d811506d6033c0388027002e370407d818717ce0b9c0d7862b04ba184c82c8119087a0d247234be786d61cfc5a68be906f6447c5f3837f1b8203ec89a8d849b8301c40368d129b0b054c074803b00e2061c7a281ad1eb20a1431582131c7238f43098d85023210f47c54be9a23e2d3439f807100de) (ReplayFast.packedGroup 6 0x380612a8e00a2bf12542468a34a21f457c1ee50f7a4622662554c1191df606ba52cc57304d214fc2a88a588faf154c8ae47d3a1ee1f4c3eb8ff9221e48fc8ff8af306722aa291fd23f21ee1f4c3eb8ff9221e48d4579510f868a0cc421985a32276113c08f8e91006a3a9c06a84a49d23164413a84d50b191f5e75f8fdb1d211f567ed842a8fa73fe43eb9247091a125419f8aed0fa61f54887524d9d9622aa923cff906720cfc3eb91ff1553123424a92471552154c2088f179e2e3b4a843c4cf0ab6418c843524b88f611dc765888ca49314ac2e1524788f63b2c44852378b5634ba572c12303051f5e91f87d70fea1fcc2a98ff9067e0ce45728ac1081a48dc8878b248fb344c42e947d79ff248fc91a833f09222bcc3eb87d9221d49160ec8278a21f0d1419c83310b2210cc904903d023e443c2d1803504ea1632887c4d509a2443a8acc4f522b213f2921c3fb0aba404421552418aa61bb437586cb1cea150c242915ca47f2c8c7fc833f23ed48f62aa8562a4773b9c3758e75090a469a8b3c4d123b134460d18ec2999f3ddc87b9167199e12346884fcd948245dc8c84d119d663f346888b04999f3ddc87b9167073e12345848553199e134491d8ab50a5a40441d78033003e0c0c0f684f8a023151c808523b882248de78b8ee6a2cf48dc8b35239a1fe0b2c89852379d6634447e68b0c9a23154c1cf8d1121c12b6e580849115b5459e91a8b10a1ef43dc9029166a46b154c919d0791dcd28de5268491146d48c624889849f9b3dac7e6466b8c9a19ac16f82c90582060c10d80a1045548be2a9853f0ada174a916c64d245708bc914c0a10305459e1d78033003e459a913c1e1119548960f39203088e09fa911c1d9230148862a78564a4232c1c9088b189eef3ddc90fd21b243b124c2468b06a43746a45874c03806a09d46015219934e2ccc90bc1e7242b165432a520f867e11327c0c48d165d3dde7c08eb3241e10cc2468f76a41f3e04907521386060eba7bbcf77165d484624e8f8aa41f2cec759920988663dda7c0cf812412483c18a848d133e480c594520f8866114408a848d133e2ca40f3827ea41b2a544cf8b2914a6482e0f38fcaa4133e048ff9205867e3fe27c0cf812409481e08a827e8cab3b9c74186ed0ae61952902c9a71666079c13f811524060c54229520383ce42047e792018ade45227c0cb23240247dc2a3833f1c42416c52d920304d2151c81c81d51f01480659191f70a8e16b42c99200a407161c22652018bbe17327a2cf450b6947fe24a91fd891a2baa8fbc49115e122be16485ea878f269c59981e7078e113c3308123159611f445743c7a3ee16cc08a86ed08a21ad476c8315078d47ee0918452a3f301748e151f7967645b450551f5892a123457348c783ce078446351f383ce4722579d1f30922123457951f3964a125457651f194aa0b2c54b4ef59dea2ce28f7c5a909b216328f6cb2b091a2cd28f5c1e703c223328f4c9e723cf12444fe51e59dea47928edc5870b06476a8f2ca09091a28028f1c223058d47864ff848d140d29ee8f08a7b09222a3a8f0c48d092a29e28efcaef09222c7a8eec1e71189476e1038528a3b309bc6e051d78cae1a8c13e91c509c5475622691d3862a41fa8e8ce810b5d473e02e834a9ff73fec87051cd822a3b1a8e5c315022a4722498c1d9126147268c9907aa38f169c60151c5862a045422851c38b52300a8e0c05f00b611428dfcb0509222b7a77ac55b21c23bd484351bd8b1e09bc2d2858ca377195c8c04e219c42088a8dcc0df04460b5416051b79482123452151b5931a12344c751af83b208a22f5c5eb0b61333e2ca8b01160a46bc87084a9199d46ce0f391b185963f2a83fd07f21dd46be8708ef5234d46b60f3895e917f079c0f088bea357123c24b8ae69c43135471043c7878e09e28d4c48f09262c8a8d3c55b0b3617428d2c1dd1d05468e247849313f94686247849709262b928cfc1d9124146762398570a33709bc82d82d30b4a0aa45f7829ca333007410451978992165c741503389fa13dc1a19032a32b07844615193a1720a028c8d13121fd45662c48eb8a14f16ac853443f899609a42ce91810cb2194c35c85e5087e41ea738c1e722b239c28c7c5b30dda1ad476c907b088e0a028c6d05d0501462e83085d2a313156c50b51878b4e0d8c22f51858b2e16c28c1c1e7230309a413c517f8cb609f28bec26f05a60b0a8bdc0070f2545e620484bc9d5309bc83347079d521c1a8bbc2cb148145661349158a2eb13441d8c5a70b190c3e18781111d4e0ec28b9c3c907ea113421a83b0a2e30fd4215516d9e8a16ca8b3c09f086e11342278303023e00d28b1ca19201628528afc3b107ea0f7a444c88922ab2b2423e88ac911311dc23d8888a05b0d0481647cd800e1f323d3c0070f4d454600387caa29f459c27e513d8062007c0945137891a2a12143c2c9050d44d6134827ca2570cd48ad5121883a037a88fc11704f543de01390f6a23b163c2ec85cca21b04f4230510385722e1287fc59d0596174a87bc0db076143d62d3845ea1a7169c294412d899e165c09650b783a2070c27b4f879f0e27c2842c5f11f15408e23684711595404619a90c8a017155477550098596270a7fec12b08c13fee2ca90b70d993f562468a049fa70c441d84fcd8a5613447b24e618a56)) (q (ReplayFast.packedGroup 6 0x154c12f8e0a889311243e9921c868702bc2d0912509a2151c410834309ee05d416d8f7688d302bc2d0912509a21f4c13791bd24be2b0423481770b6533762e485bc99472fbc14882c0958309bc92f912509a2151c41084f709ea0cbc92881c119451fce3f98cdc8feb0b6c16147f3815e3e842dd87f30a5615743fa4aa78ad615942088ad29147154c2b247f584be154c6f447f388921f4c3f9849509262b823f9c4490fa602bc2958fa10b76124c2ae825f16321f962aa8de8889302bc224869d8bb63e8466e444988923372234c26f11462a9a224c0af08922b0434e87e48687151c8ac833506864274234469d891e3e843fa88210fe611a42a9869c8fcb2b0422487d30fca1f9c2a980af0fa62084234852b24de097c7de855d1aed2b063e9921a889302bc3e984490bb63e8456d44498fa6112456d45b38b66228e2e486c28b6714ac2688e6109ee40fc86e836303821492224c0af0a8e20847d0809b2016123c8d487f3151e154c2d9869d09ea13dc19781d5216e112492382c1149a0b247e54449813620843f985b30a8e3e8434e84f5066a2b042d284490b860aac23988a28d3b14ac2dd825f0aba37a2224c09b10421fcc2d9906308921b6434e44498b4a09bc3f988210a8e026c8de842f09ea13dc18a832f0892494408b81c111460aac76f50638a56097c2ae8e08a0171f4c5878a850aa615943698e7521fe46dc137900b0baf1b5436986cb1cea17442eb856d20c5402e13787d3161e154c58084850aca3e1e36a86d30d9639d42a19061245d3cd62e482f49deb154c2ce85d09dcb154c2f8c5f122b93b5e1ff83aa9bd713446f54ec18b4e433275dd18103b224ba75cc5c909f9386e0ec892c9c0b134427c4deb86c62d326bcc1a905c9333e66789f28ccb04f43324d63a0b62fbc698c2d3246d34be00e8033069102be0578cdd8fa62b6e8d08adb092a123456c4aa7a4ee3ae427b47098b22429a31acaa7092a2ada2d9c4d509a64942234d2770a8e13d427b832f1d764942168c2d111610ba6236847108ea221a0dbc48f09262932057c0af24ee151c0db833509f63ef4059805b030106de3e98635015e49b41648ef50a8e02bc93b88211f7a13ec93c832f09ee14e4410926d05aa0b242d38547213a49dc3e987bb1d82491c1b382c717de39e2057d2790a8e2084057846909ea42dc82d833509ee3e843e98f771dde0b2417482eb194615740db8ed70b66462470545b399ba1c2470d41b78a8e49e44108469015e13d485b905b09ee3bbc65183350fa616cc93981b68b67151c93c882108d202bc27a90b720b613dc7bb8eef05920cd477a84f703aa1f4c2d98ca38b4e3cd22d9c59524ea328c38087031db21bbc13c85b304d249aa651c7ed242120862a3801f01660d0c88747099da61bcc2f6848f13fa276c5008411247906de58d8b1116122c7455f859b0ab6127441040af815e11a47c384f1066a1f4c29c81b719ba468c4f889f913f627cc2a9849d0e1106de3e981b70c6b49cc93142d188de11cc56641b782ea11a404d832f24d216442a392790b4e05dc932900b0b160b04111821b09fe0cd43e98d79036e0b4491a902285a318d46518ee70dda192c76c82d108ee460451346358b16169c1528ee508b214a42a78ee70dda1bac3258e7505a2457423d849d112d06de0db9235235106de0bb81b70b6a1bb476c91b704d249bc13c42d1931e49c411441b7836e0b741418d2f1dca37dc094818307a238140cb82d11b8e358c69884b124e10b4612a82050c6a0b426bcc5910a8e49e419a87d31dea37ac6518d791bee35a2805c5a7094a11542038528994749c423b8ca29bd7384c6fb86fd1bd6335a7c3c54709f63dde7ad81ed14b309d416040af815e0cd416487d314b233748d18e1b93f2386c4fd4a59815e0cd41648a5924e63bd67bb8ef520453dde70d91a89deb154c37e4a59815e3e8493c82eb05d20cd427887d31bca359c9388ca308ee2962651c90303b225ca52cc92503b2265a057c0af08d305dc0ba809b09aa134c753846924a102be93c82d302ea026c2a384fb03da3bbc0128033221e02bc0bc80df248629641b390d294b314e41b084150a8e0f5c5f492790fa6402c230812b14b23e1c6518ccf891e27f252ccbe9073e0b4c1648f77199e328c77a85950b621bb437586cb0cba123c52c82891499402e1cf82c9201647948b1500b97d249e416982c9199e49cc247900b04d23ff4851500ba0162942921c54724863dac1eb52798bbe3e8293bc58909aa478a93ac6fd161a156c58752738926123c5925271923e07644c7526fa36a076448e848d123d49b616182c504ea088a931d2631621337666e89e1141a11ac4fd4cdda4da337423b89d8a4db277423889f2a4d711dc51342e185c219a476c918114aa123452e52558926123c54748b19162223c23588a09a230354688509d8132027c06680d721391c5e00387168043026c0109254a16f42dc1114e6b9cc6356c2588e6aa4d301bc5f79267a48e0b02932c5911d22300c753806f00e2157c2945263891a2c22930c09b01aa0b6c92a525f813600ac8f1525d899e15442a0525b8aa616742165259881e158a653cca70b1911a6252846883ef07dc1795257892a12344f2525585860b1404e9246a4a7026c04e82c4a4a3491c01a924f82ee478a923c27504ee00d291fc4d503a5) (ReplayFast.packedGroup 6 0x1cac92349a79052209445c803508f20ca456b49a589c60b8413789a5134e123452eca531ce2267a4d3c4e303a23e024d2c4e3102312345014763a43a138e91a876305c209bc0e884e303ce123485c8a548ec707447ea44e3891a26821e3ca5d0b3a079c59284cb04d20f1c8da84831de90f1e2658fb085c3269c8dd82e103a202bc2718b23167610cc2488af10b2a0f1a271c4e3134e46ec170859324be10cc7658595102226643b1884d23ae09a44ad8491130a40b466787ff1349475e21991d6a3d3079c74151d7a38625dc7ed9230a38711f483f91c52181204627184cb2376079c741920109c1138e8dd82e103a226a40f38811134e164c7cf925f0866138c57986cd0e0640b48438b391f2b169c2c68bff89ae2ffa4d3d1bb05c23e544d381e7242a463a7cac2e12376463c740c4cb0b2a3e544638e81123d46ee1708a0b05c225248dd85950893112446d51bb85c2074450642e1891a0b828d2cecb10a5175610d86cb24d9112626591a4868716542ea42e185c20d0c7658433089246ec23d903d089a212c4548115062a47ca8ddc44905c246ec90b899ea377112417084cb23ba46a671d84e088930d0c76582e1128e280c42f847b11b20774224507b892624721a1c2e10686165490e849309963e5448e47ffa0ce47bc928465583ce1952359c56b096e0b92170c48d05c1138e3518657050209e408a857309c61142170d18f0b2607441708433140a268459781e72172295482d85ab039e088a170d18f0b2607447cf925f05c210cc50289a1165e1ffc0f391a9022a114418a907b0d6639d435f908715e62cb481691c2a35310cc8d451b58e021c0c8eb86e085c3463c0e88a0513422a5c92691f103ce06a417051a9889a0c548e4518f83a249cc8c746b784d2167435b519d8aa615028c7c1d124c5430e50c8aa52416299a71dc6b91c75112622485b49d03463c3fdc441088647222b3c5af08933a0485a41d18ace112405781d121861fec58550c38ace1124057880e83a3159c22480af03a2477a407c48f163d074622480af0ace2ccc40388050b1e2c7c4078a5704de3e7c2a9848f161610cc8ec8ff9205a0c1c8e19251166207442cd82c10aca0b2459bd0c30da5203e2b38449015e2a64599880b8596154c8c8476580ee08622b3c4490ace2c8c8fb84490ace269c50581e71016203c2c791a9161e168c2198ff9207a40b418a832d023e300c59b8555187d159e3b2844915b643dc2b391e89e7b045c8ce47658b4611242c78f3d12921d8c4cc87650aa6123c4c784331ff240b42278315065a045408f8c03134a4134871859b0e0612142e84f3d8b46132c224858f015e46d476584331ff2450c7ed9099205a113c18a832d023e48dc0bc8c0302ea154c79e81430aea172487786b30d6a1afc36a853f0ac60e7c20483daa36b46d4247855313e6079c86351b593fa079c2a990c6a3372664247898ea18f30b485a4fb184d23ec27cfc02f249d244e4898491124d1df6059818288931df4057844924ca1fee2ed858f015e450c2e690c70a991df6224919b0bb602bc3be8f9f091a48748ff87fb218d3e7e2468f9f23ba2a9a7cfc48d0926176c8db91b5237609a40f386d70aa6452c7cf8b051f4648f288fc269223d46ee4c691bb14811df605784490bb6123492b83430efa431a8ebc42f23ad47760f091dca377079c8dd50b783ce42da863c58f0b463f6c2198ff9205a16f481e832d0a6e047c84c8c028d1701dc34590c6a45f15546cc51cb91b216740ee85530ba2463678c90b4889302bc22491f5091a112424a91ff24ae2b6c4c1856783ce2a9a224c449015e159c76592648acf1124057922f091a2294594855303520b9433685ed24ca159c7ed841115852a9e7fc91cb207911262468449128e267c2a98aa709262632553cfdb1ff240f44ba8315022a3e7c82686d688931124765849313e22c1c2a9856524861b52224d2772132124c2248a0311522c1c0f381a9207a0b9408a918c8893168c2c784491fb610cc7fc903d023e450c0938315065a300c93a8aa6889327c422492430cd149de2468a950aa649dc2498a82a4ef3f6c7fc8a6d062a3e7c93ad0d521dd48de2d1858f08663fe48a18127246e422a271c31509c549c624991b4a4df35fc764cec9230149b62658540a4d349a485a508ba116478a935c2ab0b8108b60f38fcf045a49a632886bca4cb124c2468b02a4871ad40f390b5243948f6249848d156920b60ee882ca47740b491bc32d248d42e68c090b9216948be2468a90a45b079c8a4d14921693e167c2856aa43715ac908cffb05bd3b36766905d04f54796594899f09ca1a8c91651a1899e167c2a8918983f61412890c33323f5105620a9120a2c70c547fc51599d96219a35dcac51152267c08b81e70ae11a2e35d868b070143360f090b784d2452a79ecf3d08c5429e0be817f21470154094506389ea017c0f6503f8aa638ca805c479157d3fee2f6866c9f9b11cc4ee4fcb8aaa48ca189c43906be0c4a3e9c5650daa1f4c36943ad87fe0eb27dec4390b1935e61fa83ac999f48ec7fd47f39df219fa3e9c6cb1cea421a057c0af0fa61a766678343892612344f840af815e1a741a14469a4b6255a224cd79112d060602c818086871fcc3e9844908d20d0c56d4f779506154c7e64ac1a1ba13d22d9c55321fd112622487f30aba)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4605785d903ea1d443aa90b923651d5605785d92292079c3fd4751815e333c7bb90c104ce175a388c5a70a4110fe239885283eb02bc21f859303ea17742e6854d087e07d4243c0af0b2617748dc85cc84eb0f3c7fc41f5887e3594243858b089a113c09187510b5a09bc1598275024e07d46c081e71c7609bc133858b06661c4480389a68e231d54388875b0ede16648e147ff88ca3fb422f4751887e3594243858b089a16b4137844f02460acc13a812703ea36043a88dd3062a16d437686b521de1ffa6e9c3330ef6269a3a8c09d01321d446e9822719052ac655884911589121e6b2843f090e3b4c71d84530b6a0c5437686b521de3f3c4038491131138ee08a8e3b04fe079c4c48491133d3b4e6b2843f090e3b4c22983150b6a1bb435a90ef09ca3f3c9134ed3887e359471d843f015e1984769925f0b26454421985ab21163e060ba81791f013b4e21f8d65090e16d471d86ed1db207f47e946efa2c643ba243cd65087e121c3778e3b0fff280c24889ec8ddf02bc3308e3b22a2274c4a78ed30de61bbc2f685650aaa28543358593024e10cc3ff4e3b899610cc22683151c76137a243cd65090e270c4e985990b5e1bd4337900905bd121e2438d648cc30ccc20d8661086a13142e483d71d4612fa803c0070eb13f4e13d828104d246b22a2c21b0a89359621f8593015e46ec81f826f24be3e7c81e84330b563704093844d211645047508c0309b605d40bc90070aba073c7c083af1aca26cc50c8b4103ce48ba6b2cd65238e3f4c0f3849113413e060e88f80a07f46ec21f903f207a10cc08a844d062a299c8e386bb239212447e951c7940a12444f7503f94ce164c8e5925f1f3e40f42198ecb1fb6049c22682b30f9a471c2ae903ea397162c2268661205a0cb43e69261248d46ee057911d0a9a176421f91b99ff20f3c26251b393a63a044e14d999156124444a4a6794ce2a941658d988a8b0e7c2a247ffa4be1ffa861c5d71409366686189b29b2b0ae41504d659aca365429e8d989fa73f4c4c54fb1899614fa0fbc26f03ed39c6012822283ef3e7c05785dd20b60b4c17882a7044607dc52ec01d0252060a21fc43f1f6209bc8d98a5d2372123c73851b9891e27e28dad133138546ce234843ea1d7123c24b8aea94bb29745014e71932a39c45244fb1887e43ac2438fb0a32b123c4cf518f891e280a875c46913f2485c4ca4fb1891e280c912899e9dd717b445145d585960b7a243c5531dd63b4c16486ed0baa0b02234c55320f23b4a13bc31f04ed10fe21f8469089209bc7d88483164a3b840574483963a27ec5258b09099616742a9918f090e120c875518f8aa61adc36687030a7e121477a4fb184de15de2bb868b091e1aee54b89a114aa47c4905468b891e28122bbc997163a27ec5258a8d1612132c2bb4469815e44742a680af0bb209bc234868b1f6235143b584c503de107c046918f091e1aea8c7cabd132a227c49181e700ee30627d8d0b9199d1a2e2ec89f9129e270c74089d31a8a1dac262886711c2277c204868a88d302bc13785d9223a099c3b584c5098210241e9849b030604548bc8469245a3ec2234d22d08d145e68bc848f128e472c4dd5179a4b626e27c3c9591f0e25d42a990f11e3243fa8a4c48f13963a044dd50c18bb243048a4915583ce4652860c9c91d0226e285cc48f152a294c165920c999f2a2c4ca89f92366292221fc43f199e11227e9c1dd1235333e057854d223910fe667843e9f5b2c9458e4571822e15c2770c48f0aa630fc204841b158e43c473bc6b51f5930fe2ee84c4887f3b845928ee11cee3b842478ee1015e28140f38553087e29542d58c3f158e106c7e94c3f863a30fa7e9ca0503ce3f4c0509269045d3f4e0578f81897e131425085c90b8e3f4c1ed4ee1932e2c742a98b31124915de0f3859d230649bc134865b090615da667cf9f24be02bc88e85d9199e351426084c50942107c1e981830252007400b91b8999f02bc88e8ee104be333c7c0841b079e37c418e8fd5891e2b127c0c355015d333e057825f0bb244747c0841b07a60f3c0c18115199e3ec6247894712ea47742b84f87891e259a667c48f1be20c7466789049f031314057468b863a1a2a770cd11132a097c0f7892303ba35ca740c2cb2266486c24d91789a2334442ebc5d7114534464c6891d199f154c598c1dd218d2c962478b2e934b05d468845d78aa6175c2428f86900f267c8f281e7140520162d085d91dc11dae2ec90368ec717643b544498892123c2488ae288932c2424b8aec84ef0c7455941d1883e105c06f40af815e074413b8449166a20143b191df1d963f6c8aa480584ee02bc2248805100e074459a8763134a162c133826f140e295c2cc90c1022a11448ef89a78b1648ea4d2c7630b2609dc05784491666074459a8805100e3e7c58f849115de10cc8168ccf1f2a2cc23b1c277015e11244078b0a889309dc0e880af089212348fa899b23c210cc7658fdb205a22940f789290a76022c56181d900ee306a224c277015e49921e3c49515f10b8683082de84ef09dc1708a0b03a22cec057921885c348d40e8827705c2283422489a904de0f1a271c32d08991126224918f04ee3a02224d18f04ee0b841378949137a1664224427785c209dc13a858b03a2138c3b189a5089e11340918127134e492c23d83290e52) (ReplayFast.packedGroup 6 0x16ac09e8464a49f12748ae4aa981f6061c55450b9809a42e2926c057209d492e81e805d0899490e2cc85b0a47b151c27e523b8aaa166c2164e5f81c601f2307c18901da183a6e2cdc51ca6140472f5139926e238c0f388cc942707640ee8a12a0ef41dc2b5493f927e26fc0ec895c927f07840ee893e9a0f00f403d4cf3a27205640a68d06983330640ac814d19f9306660c8bf897eb2fd40ac8cf29833053c61c4bf59832053c5fa52379d4a4072918c5f90d4a1202917c2ff07d60d62913c03900f546ee06880dd084d1f068dd87c117c9489674484c48cf719ec302521d80a207cc0f6854909e93f260768fc8a433134429584f6839307241044f1382063c4c0a1520d809e04a2905c3c5045d44c68988d4ca4073dc42b04fd986e63f62900c3031dad1aae03280670515189609e816a893f162c2c2846282e7127c0b986250d5547fe2a98e77216947de206831b21ab158c86a84dea3eb10dc22651f38d8a1c12323c43b08c908766a68f19102906fe0df864704393ed67da853ea3d3017c64f51e58bb216f28f0c5011c453b162ce8ec51d9d3b0e161857f058a02742e6854b1d85005617d804b0029477e1f89114a3af0f9488a51d587d60bfc1ab51cb81fa06140b951c9895e062c6f74611807618428e3c2f906de470e2228320a377054c0a68c9a99e7053467951b98e361c928dac0e9035a3c8403d5077a0ee16c28d9c06f00da46b62c485810541469606d85608db31b6438251958a923c6c27d518f8b5214a28bcc2a50b161192333c59b0ccd37d61f28df497cf051c5f3500f816e403a70bc54b1c2d40e62a39038a2df17642604f9d81ca3e7281fc549207d458e2d285d924d53ab60a58eac8c2f019430b515980ca45ba8a2c21322891fae02087ea9a6f168469b5015888a0c92097c37b007e01ea001c14d1bea0dd430e812f0022000c80a4f0381263c0a8a8c25b01bd45262478a52a28301741a45023a0462af423b8b0ea253416c169823105e5389e0568e26a187014c04543dd8132027c1ee50c1827e11947698462a06b04fc1504d65956e359214fc13d206a162c14f40218136027406a8fe90041402e9238035023605dc21d900aa17303bc05c508b89a60cc427a4f9f9f3e29e424b8a828f83054c0a38bf88e471c8c23b847b0e311c8e391847d0f81418e2d584649557156c4fb46358c6a124c24b8aaaa08316a4292503f89aa07a427b502d830605fc082906aa03f2c6c2ad8b1ca01704e4089475184de1d42803d1470bd53ef62d58fbc9fdb07b40e087509fab126c2604fd39b0632141138dd49f5b27c424889e29f3f123c2488a769f0f0efc29f4f81886640b2796c5a71e593dee04d809d058d327e04f8c9e9eef0a7433282b89edf017c27a4d93808a364a770c589038a418a76fc1990216050a652c02f1ef5327e181803497db30146528bed029a327a677c91f03f62c32602cc13180a054c6774c13828e0524609421f8a7a087a769c40306d13b262ce90409ce316a455b858c9c7700ec03d4dd383b208526c0c1a308c135962d58f2c956f09c455b49a980b23dba4bfc97f135211ac4cb4b259d960ae258cc13702c92ade1398034934b0fe421248b1800e1cd244fc89f110a11ec55b489f88ea11b444342d185a222c48058b10900f16ac21d82730b191dbe21b8035023e113a3a8c5ab1dbd195605b83da8aef367c8948c2e890f01740944107820e04242c644179d9243fa205c40b082d1106056817e887f149c36a4417863211ac72441f7802e009c0358071069e0e620fac441090e07dc05781f508821774262841b090e10fc20b85950b8211c44fc86551329105e05785dd09822694262841b090e426420b84710f76074220bc0af0bba13044d2849b098a106c20b841f0812121c241875104ce45e491685768ea30b047388f7c8cd7154c21644838592335a21fc1f50882121c2418fad015e1774262841b090e44746a283d3030604542e0866b0ea210fc4ca475183ce3f4c32c86b90c7e3f3c18e837d0432248a335c9f908e6219a2e0cfd51579120e0578441090e170477084828b8302bc2ee84c1134a13142439099223a35141e9817f030605dc094801703a115de92d8952888315dc220859304de497c057903d086616ac84591411f0111063a8876f03ea1d4422085c11aca463a2e0c5950caa27e2220c5770b561d443358b2504de3e7c0fa80af0bb2170415581ef04be11042478807140604a40f3805d1ad519ae2d5826f015e2c744fc8a8b0bb217040f382ab113e07bc12f892316323e8c55e80770432305c31e869f0cd52c662ae8b190aaa35da6b2c4412405344690b89c88ea31d440fa8441199f43bc35a86d51145299e20484c48ea315dc1378d10874f0f6c80f83a71d4515de0fa80af0aee1d443308a67134e25f423e91a494cf07d42bb8751015e19844d385950caa277c23e9158934f16543adc43323a91d462bb81f5134e1dbc3a8855312ca1d6c4ab49a78aee07d405789a7199e11c490b8a6713be126c20d84be94cf46d44e949a78ea2132c2ca91e9139226e43fdc5530eb70b2c37e47558d6a43ba3a8c5950d77110483f45d7891e21f22bbc75114ce15dc8e590c30bae1aea3a8c7510eaa02ba3a8c7510eb61dbe8ca89948eb702bc3b5875b091e3e1a3adc94512ae09a48604751815e1d443aacecb20e5)) (q (ReplayFast.packedGroup 6 0x104c24b8480a3770e5406e80d104c23fd4215866323754a261e484269b03067c6c052878c421a1c1ad5285846209827cdc0f51f3549fe17d83a4a22b0f9434b8681222918c6318807c862f014c18b5065871a144c8328368a4fb01ac07a80dea4630254128860a9ec73d8c0d95221872a02328e8c3f306b546668cc8088a0bb0e1c78d4d41847a26a244fc38517f52266056818286e30b7c82e924485d30ba462883751c910ba61b6837118c10b46168889f05d211f423b889899d311d423d8b0a981b3504606815119d132560a8815702b2325278ec0e91e393fde0428ff7176945ce2c88f92a29b2e241448b5c99df02546775103830e04ca871c05f069d426e071909a96af163c15c8b56a143163c881503380b216442c983032509407e8358b618b1e0ae45b04ff785122d827f1c28917993e5e2c782b916913e36780915900220d5a7a9cd831b7a084c623495b937a256c0f38a5691f7234445f88fa9e4303d478dc05301113c1e07a808c876310cc1d84efd8a8e0cfc1ee4e1986723fe26fdc099013a17241254cef84a2185a5e7c49110052f161f58f06972f16445c3c5491d1d2dee04e809b1fc52dde2a3903296cf151c27a4b45867e3c6c81c4b11a1de41fc35e856f1c312c368e890ee955708cc163819b01bd0f6e1ef83db062a0e7c87144a9895212cc2164a4b82464162521c549068a37ea4fcc4d503d240e24d2c33f22b645cc80742e3895e0b8a4a4cb5112922f2236dcf530db524c649889fa93470dd41bd927f178925261ba8bc492630c7c4f748c7871a11923f5c0eb17491f9e07d8130840706e410982028dcb0f941ad46c791b6281c0ee89488a0f231c49889a28513110c14444b58ae609e2241c07b1e4206d2144cb45022a1b940b28289090604f42c988e70b2229140f0858f14963b9c37686b5216a2922241c593027a26e2144c5070af615e42bf858f0b2615f4141828913f6117c24d84830be2153c16081c921a62aac4fc44838b26163c24189fa85132d1408a86e502ca05b43f58507051212d42be857908be126c2c78593124a164458b81e1027609a4141927d056201b409586c705923b12363c57d0af2117c2c78593124a0a0c2bd857f0b8e0bcc36382c10392434c80f8b1b03f62e5a363c591080e45447c481ef170e12e45b744b584d22d1408a86e502ca05b43f58507051204ac2cc85b10de61bac2f6865d051607e42bd8579096a17bc91085288bdf16442c78534896b12d45c0428980da04ac2c8857b0af2171c2c785930afa1f9c5888b0b13e604ec09e845f0562290c134859921420a2c14481f919de0b2486982f3080e17ba283c7eb168a0454372816500da04ac0b685910b8e163c2c98353134a04ec09e82b124fa2d9c5888b0b13e6290c2cc82690a0e0d9c850828905920bcc2f7d151242e263a283cb0d19de1324283828b0bde1b1a5b3c5910b1e2dec5b38aa917012d9e5bd85910b1e12bc5e78aa9871214ea4d2cb45022a1b9422e81648fd72d1408a86e502ca171c26084a70b22163c22e87eb0a761b945a2814517022d445e2803b01d20ddc918807a8fd749f48a646e5968a051437284450fd626945db8bc102be3a245b68bc917ce061c30d862b1f9126965a286e5088a15e42be8b53071a0e4c77e8bae8fd716442bc85930afa2dd45c08b7702be014c7c684648dcb2d142c885790b1e15f43728b751702057c232838d0a751b9655486e525122d1425c87eb02be2edc5d9839516a51fae94484b9168a05142bc857d08ca118c5b38d4916a62d6c5e48b6d01ca03dc4d280fb07661faa5b3c38d07162f225a9c5910b1e14ea372cb45028a4a1c3728b8b170a057c5b380fb17ce18643108ef90d4e3e5c6a48ff716a53e5e1b58395090212e45c346e5968a05142bc857d251e0dac3728bb702be2db45f386210d4e120425c8f9717911b96947859100a207cc0e181ef1e2a1b94945528f8b2201440f981c303de172c6a48e9504914a2e5a2814506d60e4c945815f175e2ecc5d884b907ca120488a928d8cfa1a82945c5790afa1192943c5910af215f45ba8b8116de057c0f7805103e6070c23286e58b960e343728d4904912aa62e384a7098a4a1c5548b811e2a2dba554c0f7168a05149458f911a9202245c28b53006e057c0728aa916cd4a1e2e384c5094e2d142c8858f008e4a1c9458d490a7605145db8b5b02be03945548b6ca5172d140a2836b072a12045db86a102be078c5f38b6ca50f16442c78b81072a14ea5a2cb45250d4a262c885931616247c0f089f2968b055c0aa811503063e945a25287a50e163c2c9844311414a1e2c9928708862172943c593250e110c9348832a50f16442c98443113543ee2e390fb01bd49fe5e0805f24fd2f1e12b8baa96ff17fc6004b7b96fe2f1c5bd46738cfa19ca5e3c4af09722f1a942c3cd069d406e07391d50772406a097c0eb025d4a0e2e392818946130293fc5910b263d5287dc4a121f545368a685c7098213142518e7aa4fb15fc7bd514d8af215f48a6527b884213128e3c049238d49e62d482a48e231c44869927786c614ea8c6d18d0fd946262cf9188a4eb3cec6e952738b261732937c1dd216949ae11082c6a4d3078490a52638a9213da930c40d0ad535966b28034a413126c904525f9876495e6d582131ae909ae135827a9bfb0f941f48dfca4a3) (ReplayFast.packedGroup 6 0x25ee2cd897a821709cc085400d81da0032865c14f22053d860c38f608763164c1d841f589ba07d283cc0f9166d4146155929ca0130f949454fc781ea46627bcc0f904b93c4e04c8f789da3038c9134ecf82b63c4a72fc0391cbd008601680209c3f176470f4ead8866492a390c36d0e4139de07d8eac9827052c609402180320082736c27123dd391e1c18fc69c8b016c7684cdd81ca06ba1ebc4c50b920f5a650c05906060f341a54c5787ea4a22627c19b1ef92f5e2c18ca085d32f5c174837706e60dbc6274bd797ae33741be837918ad3376722837f18952f5e5eb8e469433176425e4a15824e047c5ff4a118a8e106c19a83d694170e541c9915a93db10242b549df89663b8a4e9c5bb1cd9270e73e80ae929f0cfc8fd481189ba14d23b1c7631022282a470c20b1dda135427b464f8c9e08ba44cc2570409219e2a785f08f1f0cec228478b840e074a3b1c8e1059e286466e8a15100a277c2d08e770936402420485d90b7a14ac3c589c30f1e274c3b1886700ee28441fc858f0ad61b5c369863d1cea086476781dd0592253c17985cd01f243523c7cd7f20a21c123c5ccdd142a0b3c50c85a10bb239dc80485bd0a5628441fc840911c220144ef858f0f161e3c8b1886700ee15ac36b863d043207744a7826f0b9a152c86a89ed015a226407b80f9063605fc6198177068e112c8fc5009859e0d5450c4cdd859e286466e840906a9337673b849b2475280e2aa842c9037155436c8f8a8f1b177440d92968f13152c939460fa0f216c2167cee70de617b473b849b0be2335c2b586f50cde18fc16485590aae16b43c4878d1fda274c167900905ca183c076869b0c0e189c50180ed11c2129c66e84129fdb3b9c37985ed0ad6102461f4e778982176450c85950b621bcc2f6856b1cab102425f4cdd84de06bc0a2807705720a8c0fc821688bf0d8c2d3843308bd31662649188940712445014bd798b239525e2c52b21952d2e2a9855516812cde1fd842a92ff169c232497b899e156c2824343831606241a1497989923e2c8f98ce092eb154c73b90ee89532cdc2b1426b88ca040c3ff41a5918209ac76c8669034a254c25485d512c512a6254826b0cb21b140d2895312fa25d48d0897a92eb176c2d085bc895309ac32c86b9128625d425481e1216a25f24bac26b0cb21b140d2895312f61d5e8d0897c84d7250c0d291cd12a5069613581a512e6123c4ba41a592861d5c42281a5022a1a7c46082dd04be25fc4bc81e11b9e305c6b9866902b20b924bfd03912e325c424889748eaf1d5c09182ab22c625dc14f82dd04be37923abd0cb034a16944a188c104be1d5c4bc8cdd09ed1d5e0f08d7483bf464c40a41a5834a161c8b189772052124c4b941a5928606944bc8115098e25fc46041a5822a21140d285890b0e1c2426a81df04d73b544b141df85ba230434f825f041615da0d2c589098e161c4a187570552258c460897f12f21c244bd897d0aa2159436a86d70dba3b6436586b10cde09ec140826b21c249740d382e505be15bc13681df034a09445e2850292ff07848c98d24928b2d2c150456989924a6a259c433207a113402e834b00620c1c180845f08ca06840ae814317ae370214fc493053d12a6295852f12f10a7e254829f12e614c429789911186264c26484b30daa1ad46928944896712cc2b544a98ad211b44a285690b2a0a7c23689730952264c29688c324d22642254c55509511d4625392708ba718ec334821505be07e48a345698926265a171c13d1dd2484455b8fec853f11ac253847706d625fc23c88491a8a25942088569053e264c461825f0ad61b5c36986dd0c7a39d433782e312ae1d440fc8513042e0ddc6f042e385960b8c6bf45698556255c4a288c30ad214ac4c881e1230215ac2f686588ad3230c4ab89930b3e07ec2aa85690dae18f4358821706ee142214fcd4512ca166c2aa85690da639d42e985d121fe0b2424d829f12ad19ee02283210cf6029295ac1e71b9d4ace0f386b51db212d427052b185564252957c6fd0f99000e1f28002a55b061c0d752ab82aa3f22954c1551f7d0ace2ee85d905654a9e19a923ca0fb43b4872813f20f94a964eb92a3863e2762950c55324d94a7e15382f0a51b1204350868d0cfa18ac1ab80c7018206ba1f8c3f1095e0d5c94684809df705547e48efb1f7d184607e8610a1e705fc02a817c978b025c5e24d2b9a46302c1098d2a811701440454c2d8aaa30b46824dcf8d6a3b6487984e09b37373c6cd821318d1042e8be905b05a6042c84782a49e9f3d3c2d8529d8b4a170a94dc31f09bd484602d805102d13fee90885649f5f3fec2b24ae9892e2ba263fcfaf18fd4a6620d83dea52f17741784c5985d20dec62c50d58a96109a74bc4c921a933ce07c8e96981b33cc60652958a9213ea813c583204d456618a839f201d19562a586549f5f37441138d7497ab03c45ea4f1d830e3c72331c4270cc610aa318c1c91dde092a101c203007a18c27c6c0531e1100361f28187029e0dcc7d7800d1f193ebe0a78373030e4562797c3e506da3eba44fc301113d147607c8ff51bee152c130411181f23cba087c10f02221472002c00504094a4e0af8f088a3b146428e858ca3b709c48ed91eea5230fa412c860aa51f03a40ac807a843f094c10f5159a2b20d5a945c36d1fad1a9e310869b0d4e))) (q (q (ReplayFast.packedGroup 6 0x165c66f47598f4e461437a866f0e3a01bc036816982d20b7a3a3c74500e201b4230849b210905a616481690549140e281871d0b521d1c29691248e8f036438e875905561e9c3a388190b2a17aa3a3c74701b21c743ac82ab0f4e1f0c3c881e105be19a425ac6b51db212d469247c38eb21c742d4807100de01b48b48e788e8f036438e82ab0e961d6437e85530e8d1d6638e806f00da0b2493c81698b1605a2281c71d000e01c4037806d0e6a1dec28181e10f861d642d484d10a52153c3e382c904de49e23e3cffb0f4d1d6606c871d05561f3400387350ef6140c29c800703c21f0c0ec87590a9207543d3806f00da498c8b585890b021f1c1528597115d140e06c871d0ef60aac3e680070e6a33bc68f87c7230a165c37686f31db21b1413c857304ce1f2c2818d210a091f2e2ad87ca9a43001c3e3806f0a024abc16486649a3f001c2d4912524d21f0a677c7a701b21c743bd82ab0f9a001c39a807100da14e42d48ced04f23b642e9858b12fd33b6037806d04ce15bc8034cdf8aa2183a663c26924e11e5e05b854b04991e562a4911c8e3b01c4036846109361c7489987a68e3b01b4035816502461e54247879682d301c4036906281b31f9406c8bd702d23364396871d1ff2458470c831523721c9a0b4cbd701b21e9c663811502d10a6e0c581ae82d301bc03681690e5a41bc24d8cd705920b2c14d871499b301b4035816a998f03645eb806d00d6331c0b5872c998f41bc24d807100da45a421e806b02d601c40378023002e04a46638cb310ce1c9c28085f097af01b40358c0c8fcb01b4035816b181a1c5a06cc06f00da03645eb91b3237903663f280d90f4e001c91c85530f951f968bd80d98dd214bc06d8561019e099406c87e50f3903663d380d905b6033c1328ca985963772646c1f30aed1ece2cc860e8f5f15442b147a7a2761e9c038806d20de45a424d8c8d0f6617647d1881b0f5d323643390850f5d219e038806f10ce434a0c0c05d030131e65a58e4298bb16242c2858b220a14920b4c06b00da05a25b1c531067216f42e490548fcf14c475c85310b7a160427c46e5a332158a363c5911d223d02357c593020e112c72245078a0e1b1a356cd5d0972399228cc1610305040e7f18b64801b01ac02881c122e600340448209019a3bb43568e9f0a32040c1808d648d5b0704028800d04120224066917300d61ab428f4673878601141b682f91e5e19cc19146ad801a0704104813d0115032606481328c2f3aac865400d83820034105451f8b5611948b4858b09ad145e04a8091012e31e2200c2f90801135e7de8d64801b07040288f0d0019100603483f30d5d0c968b4921c82e311141f84137823a1142098c44500920c92084c04905f24052006c00d0382040e02881f309a24872054c041203500361c98051038207cc00680a9020633fc02880cd1e1204f4777410382063bbc0e0805122e601ac86e820b0a2e201a081c1c104120704081820a801b3bbc0068eed02063bbc02881c11d6a07cc1958f99054e059c09b8ea70abd02a60e080a9041103261f99286815300341c38e8906d601440e082830152337c7318e5702961f9c0f98621066a1a1c8ea8e5d08022d8c10540a98382082c1b584ff019202a431086870dc902a614180a9001a32a46ad80fb029604c2064c0a9070e355a054c00d070e0dac0c380c91dde0a0c054908f09fe042437386210c361a1c3158171255639620b8c4ff0dc904266718cd907ca4a1c86540a99dde04ac00680a91d6a3e6c0b340a998ba0dac1c380c91dde3bb427f828301da061c095800d00a23e4c27981091e1205140b38f11198603ec37386210d0e02a43728dd91c7a394c1f18cee821303bc12441038b5200341c3805116c6432428f86ad0a96161c26b900481933a241b583871cae003466f8be70c421a1c8ea8e5d00a202a60e081f3066a484a006cced001a042413981c100a239cc776400d80d607048f4810319da0a0c94d83871d120dac0288ecf1e120514945809b1dda13fc0068e571cba0fac0b8400d8152023c04d80511e1205147dc810319da0a0c94d838701da003471140a99dda13fc04c809b00a23c240a2810319da0a0c94d83871d120dac06481711cae02a41128c5c82e30d6c341861d21963c3c69040a9817e32347298d1f077205c4054400d830e0f94006861702023482767c051038201ac94e410380a207040358ecf010a040c94ec0cd25153b3e67f8feb1a1139ce38481f299db0e1c0e0806b19da3b3c739860ca5374a6c0b08d42a5373ad469d528ba1ba07ca864d0c91f2701447c950c996c60e1c864506580ae07ca200c401220d3a7e83285130066082a57ac09d1d3d2abe5578adf063a2bd28ccc3b50a7d3a768cc8e9c9ab34a2c6ac84ad1cd54a2e2578e6aa51338dc8f08dbc931f0a7c4c748eb91d623c423688e69e773cec10c47078e0e35327e6c0b70a96443a4f9d28b25123f344f9528b90b22184235885ca51311e423789d8a4e3166479b5227881e15aa910d26911e94846296916aa3f3134494a51ef894213025eec14f17b93cfe79f8ee6a3333b4c8b44ac1a07e2b02065c09309160fb406550ad81c642b22f1c3ef0bc5464e07b92209d1b10cc746844ca28f16241398ac0a207045c66550ff827245a2092c25504a2367208ec11d024a00d266ec18519b9) (ReplayFast.packedGroup 6 0x1bc3d983a39fda02ba167cecb108901be77386f30bda1bb436586b50f820b3c037843d07462b2c2468ac4874716542a98ee520fe42d42b18fb100960e8a037c63500de2b2c2498abc859f48d416792691215206615a8e309027154c92c47e58d6e1c523e0cee70de617b44518ace8f671f040b48a750aa61eca3e6ced90f97473481e4169859605a23e0c5950c1e154c51747bf8bba0bca3cec1d50f391eee563848f157d1e9e513847510d51cee84c873b177d1e962ea8a6a8f43342c624814d1a8d1e7618a90808f370f547fc479397ea301a3c2c78511a51e4608a90588f1b1254556478583ce23023bdc1cf00e11de64ee849513ad1dce07a80868edf275c24889da874712141d146af8a762f32003c0070d5d1d660038af48a3f001c28f44d7800e135a09bc007026d1b1e00386c68ea7001c722411d800e04723a5c00715811d1e003914685c7001c1714745800e28523a1c007189d1cee003878c8e6b001c5ff4733800e3e52397c00720f9044600381108e5b001c5554729800e43ea393c0071ce11c96003902a8e3b001c7a04717800e47d238ac00724cd1c3e00391508da3001c80546c1800e327a35bc0071fc1174e003876e83a3001c0e845b9800e2ada20ac007082915de00392468a7b001c6014503800e2dda21bc00721b90eae0038f7c851b001c7ee427d800e3f7a13bc0071f11037e00380de84bb001c73d4035800e00d20f8c007086d06d636586c080df43bc85a831503aa01ba0d8ce7d03e905a62cc85ea8293123c48240718a9602dc125406fa2b6403c3cb80f922e101b62478ac280d70e84829402781e6109a012cabf04ee2b42011cfaf05c9005e14881c8800f44ec013806f0bb601c40368d531012168c154906f08ca001c24d842f002e1cd43e5872f0e661d1482b87431f16132435b8702802f01bc0039143029206d40b481b1002e009c0378d450046450c094913b1aa60aa401285db00da01ac40290570e761e14409811703c22f8464b8151195d06d6837849b103505a60d88017004e01bc6a28023228604a4036806b02d2326460241b180de44ec837849b004e351438b880510361c9a012c02700de176c01240db84d2045479b406f81b601bc3ac874681b701bc3a540cf8bba0bd2037c0cf0f9a01bc06d8145019e0ad43f2406f8b5601ba06dc0db019e001c0a4c1490f75036e067802701b633640d882a70b3245ea0d8c02719b240f41538115000e1dec66a879281b7033c38b406f804e01bc036826f05a60a92012c017004a06d40f640cfa276009c2ee80cf0362036c13081f081b706c401380db054e1774038806f00da01ac0da825d1d1e15fc2bc857b0b2232d415282c905ce34ac92f853504fa39e4396427d80da01ac3e0425d804e06c412e823520b5097601385dd036207c616982f2836b005c012901922a5036e0d880270bba01bc0358017004a06d40f885cd0a92036c64641f1819e01bc0358017004a09840f68576836b01bc036857f0af20a8206dd1b301b601c4037806b047e157c7a9918f0a6906c60f8806d00d606c466c8c0d0e2906c60f887a503621e6c3d282b50ef243e40f092068363009c2ee80cf002e00942c885cd0a92151c130875301721e8411181830f861b443ce852d18fd02f60da80bd036107c60f8849b177e009a0f8c1f10dda1c049218ef5104907c6013828303e20ad487c81150bba3b6412e879104d209f491181e10ee642f440c425d804e07de2ee84c50b32102483b41f199b207c45eb906f093642143ac872683e333645eb872c82d301bc64c8cb68293123c3df40d9983234aa013d13b225a01ac06c802700da306460540d983ee009c0b480d9004a0974146814903e2330480e879505710a360368cfc84bb009c0a8815900da339a0fbc027019e01b4035825d1832302c67381511a7107c6013850300de07c40a88d73042636a20f8c06f00da33c41098cf4804f140c0b480db019e01bc0358027002e0094433872503ee0994146925f03aa07c411c854b0e520eac8638dff0a7a3742146c50302d21c5c38e852f019e0994433872500de01ac8d287290aa6431c6d68213187907de0b4871710ce1c7414682c903ee1c740b488670e4a036438b8503019e01c4037806d00d6005c012870f04ba07c40ee925f1abe16e42979179225d0a3638e816910ce1c9406c87170a061e9c067806f00da01ac00b8025115e1c3c12e81f103ba497c6af8d690b7214bc393912f102a0a3435a85d2915f1c740b488670e2e07de2c7807100da41bc8a185a308ca44ec2ec8e931cfe07da433d13b02d21c5c38e881f8a622022385c3e506ad148e2a492728a07148c003870b0e8a140c3a587cb8a5e1cd23acc07100da41bc8b4849b10cd1c760b482b901b1148e38e807100de148c06d855e8e3b1d14385c8b10eb21d0c26480cf04ca05a438587a700e201b4035871d18323e1433484090d6a40bc1cc47c7876e414a3acc503000e1d6439a85310e951d66281874b116201c4035839b066a0e7406780db101210a238ec7a700da01ac60c82e48a0703642d682b902d31c742d5871d0f4e01bc03685031db219a40b445038eb21f1c28180d90e3a0aac40f87a700de01b413382a5059244c23e3c0d90e3a0aac3ac879100da01ac7a347598a061c743d3806d00d61d643c28ced1dce1bb476c8f468f87)) (q (ReplayFast.packedGroup 6 0x1a4e2cc85b10dd639d437985ed0aa63bd4344cc990ac519862048fb48baf04b47658ada80c300e403045b396164994407455b8a7240fa08ecefd13f2047490744318aa643121c0c18301624164814869308a50bf691188f883af16642d786ed0d963b642b384931cb104b61c0812d03ae21d423e8475145e29247fc8ce71c320c54531871b14c1075e0968689070211ec23a847d025a075c5458abd161e0b2c5838cd7093612fc20d849115c1075e09685990866113c0a5c0db0ec504b6096814b03ae21bc247887083af04b40a581d7240a21b4248887083af04b40a58873086640f422681d710a9052e1c0847508fa04b40a582fd0f4e10c42ad8a47202228ca2adcee70dd639d437686cb0ab643848d386fd090a45da218c12d148a26e493488e685fb0e04096847d05fa3864902833b944a124451442fd870204b423e8ff9062a0bf45168fdb1472124452742fd8b2a41fa0ebc115062a2c420a5ca1b143a3fe42ca8315067241fc510412d8b320cec09681d70bae21ea096c38108ea11f40eb85990b621bd433787a505fa04b40eb80af086216642d886eb0cba1bb476c838108ea052c2a383350836284494c8eb31f4a0e620a5c14b1f5910c61c0812d03ae11d417e84310b660e0423a85990b621bd433786ed1db207d44fa90db02aa3b1a2d9cac1242e3eb2218c99103ea31244c042fd870211d40eb812d0b3225942d886ed1db239ec4e441d785fa075c2cc8381086216c437686f31db217b42d99205207a0454763885b24c221622d9d0470cc20454763885f0922216a17ec1d70b3216c437686b51db210cc81e844d022a0c5476385b283af166419d875a81ff011c2d886ed0d96132c812907f03ae1b8407f82fd1f6e3efa143c1f10b1638f411081f9050e0b02218c5990b621bb435a843110c211dc2198859089a0ce418a85b3a1de218a218c5990f9a16c20a5cec702963b22096c599025a0cee2d886eb1cea16ca096c33b10ae09a42cc838110f221ec6ee887d08623b9c09686ed11021b842658d1f10fd21e619d85990b621bcc2f68883134a21e42a990c51c3221da441cff923a621fa19dc38108ea166419d875b139237742d886f30d8a3bfc5438d1f234233a23adc33b070211f42cc875b0b621bcc36280211c3246846578a728eb716643ad433b870211d447a838108fa166447988d104d2386419d475b80de0cec134875b139d0cee2d8888306763fe2441c5b10dda132c83f86e1062a390a1c0c469070223bc51188751106257c73f8762910711a41c087631b5211a41c08883134a28f42488a52910711a41c088ef24d229821c0c46907021a260b488828bab088438a4381870216642d786f50cde17521c0c5990b5e1bb476c846911fa0e044b692230ec50e0623488fd0b3216bc37986890dda3b6454e8763223e3b1c8c08a8b022a07548ca8b45062a0ce453f838114e92a7647e85990b5e1bb476c8a9d0ec63a460f091809cff16d437a866f0de618fc17281d90432054c7a248f991f2124c47a4e7ba44623d268fc52d1a3d39e603b8c448ef310343bc47cd8f9a1bb21c0c077081a0e02739c6910d3e060a738cb4520722a6e093811f0e491eb60fd89d08d83456c360865486771eb43758e750dda1b2c676832906762a6c2bb9086917f22fc47d81dd1281256e249895a9ccb2b8424a8b0e930b10444c24e5d8aba38ca72cca8712ca460c4e447afa1c20edc3d74e5595c212445834b0d9372291490b89568acf159c2658b0d1ca70754722c3150a89390e217844c9c7b07c46ffc22122352bd62688af493470dac4d1425181da0942001c0e90005140e60c85029bd714b46f54cb78a5a32da60cc4d31831277e2d189de8e5b02643964173832205ca308c1570c21080e109820284a30f947ec4015812e00520dfc251037d1c5692987148a8b01c42a2900e9bbb377423a847110ed377643d847d14d502d600f80b500ba443a6ecc58d1d42112c8a04dd1948a124c52b4cd980620d9466c4da9a29229220dbc1b7236d2c2e9328b0a9acb1cec6aececb056927ae4f5849713ed355e46a849111b134e62e482469a5708f482f4d218bba40da236c9bd08da26e268fd03f19fb082465b433386660f7a677c1770069297e2cc859714bd31762bf8c5c958346ac56e84911605206e40d8ac115dd33a65448475110122b667488ac99db3b2c673c5a706c610cc135903c94b7296c2498a4899bf04ec3064cd988721ffa66acd8105e532de2d390ce996b04542274caf89a2169c2198ead1ff20cc43634beb83fa2faa64fc4d11809326624d8e54992f13144d48182946729042488a32991b11f4238889a989f0cc42e94c49892e12444c647518ea2466a60cc32f16cd2b2e5659122981b1c3c1794c0b806a1c947de4c0788762ffa602c33f16cd300e2498906963309bc843474b8a921d2a08dc11b16312ffe2d590c097eb16e46e04be1868a1c925bbc58916ed2f5e04590c309f92dde77084f695eb134c74e4acb801a0e6a456c8ad08da226a562c3290ba52b0624b8b0a956f059c0b5812101112ab62478aab892e2442513d1dd11b1285606880d309490d0602c8182823b10d40f8811d0682114a4edc5870e8a113a460cead06963fe2458c25d098922be09f851e90cf0b4c1784825854e1cea40dc49509262b723d9c2d701bd18d621c873280df) (ReplayFast.packedGroup 6 0x5f2577c1ef02952ba620491fe95cf075490a4abb86362aea565c031180d1aae26c86aa89c710d42714945a04e2d8a48fc0cd181906462968aca81970644065481b8bba325a409c49b1ab11d1e13887468e5b03c4396414b9fda3b9c37686b5161602c4409881b123e2ba40f090b50295247e77386f30bda1bb436585950dca125477386ed128a24ca40dcee70dd639d440d8aef15ee154c9278ae6903748d424a8b3290273fb4585881b1dce1bb435a881315d2078485a8ae1091e2bc2409cee70dda1ad424b891f0de617b42468812903702c440d4b0d89222472578caeb1efe244248fcb0f1efe247a574d23512311b9626586e520fd2a6e15e817e948717749398a3385a628cc82d4867854e219a377c6ef0ec51b962a986e4946f48d458a494583c207f46e7493993d2125450349138aaa43123c5c55518b107de5c58b9504262d4206dc76303c224e2058c0db0162459c0fb4723827e2512058c0db0e4602c47fc903d1d5a0cc408f802107011c8e7e58a2e85af1554307414ba3fa2bc209bc433026d02c60588e1902950a1e2c38a9b08a1052e14385490f16052a143c0db050e0b5c058814b0acf4264182c25d187d0a1e143862502950a1e3df814ba46a159a058c30501b616b405887231226152412d914f1e360a1c0a5491381621c8c0574883a46a408a391cc3f11062efa38ac43306622ffc32ec34506620e02058c0b1050e0c1406d87150cba1c8c7fc903d068a0cc408f83808e2b0a9c0918ae5217205b2058c30501b616b44898549049a1c5471380b10112052a489c0af0e2b1efc5df83498592126c66b430586920a1c0578591170e0c121a4c715172e0d223c5c5911d1d1c561a48305860a18968008c3e869311a42b3430581b6164431284d10e2a15241269295217602c4182833117e90c161a483051d511c5606d865d015d1aae138878a8cbb0b4c3df46258b5a14e470345af854e033a0a5c2d1054e189206dc5af01fe16b406d8d6502950a1e2a48591050d16be06d9235146d0a1e9398dfb16020cc41a285d30442091c7f2871481b7036c14389128a47247c2478926859f290c627428781fe1cec2d682b51d9607de91a86aa81b716642d68b0b04d22c340fb852301b616c4375865d050d036e2cc82cf01b6411a167c5990b621bb476c922321ee11ec23b82ce8a4707dc5868b0b04d216642d685af0dd6197457482878a4637ec1438b01a52a2a6c8ca42878a4637ec2c8833906620d142bb82871602139c6534b019bf640fc2e94ae995d243dc24a848d1305204e5808813160d2c3656d81f783ee03fa585d2350ec5193e327865895d3166485f9222957b152412646db8db642b254ec19d01bd1c762d3871c9533423c7a54a85a46a2a2a539c22305ce0b02531c41507bd296e04e8099019a42aa50dca1b0d3d2926015802d09b528ce11a87be80af015c69549139466244a51ec53b070a14a251bca49092e28f20dad0e1036a4682519c48d092a244250dd27b1e11009650d8024860f0c1c26d4499814a12643024a2fa37e123c574415182a205640a78bfc82a3303c0a88cea94530e3c2624a259c62350c0a78d089447154c7ac4a218a6631e250dca1b14422c5a4fcc9f91639288618c831d15f1286e18d831d15c521b6737886c843b22dc10e88b494233b7c7d582c293f30c7c57f496d82b2350a4b4cff9060223024afcb4b1c6d256e2ae895a90ff3b4c1b4887f08c5256e5698e3691f30d9462e48ef8b4e1cd429448eb898a1304441c0f907f2109a3d1c7a3127922062d38eb104d518d67968635006921be437888106fa0de4631488198a60dfc726487f81ba3ea243ccd5118a60534687487582ce1a42437ce511cc60dec632486d9566103c56641d383a61d64294480f901e307a42bcdb902a233da42ace2f1c3a0f0c642480f9b660dd46db47fb80ba0d32118c2311d6d12a62a984a88f9b03dc04647a5988e38bc1ba8e228f47246c1d0892e8f3f2d2c72e46e184160a8235dc63b04311a2640485d7886640f42d18ff9070a09aa1c0c72517e905a60918380825b419c39a8726823b276c8ec40ff81fe047409685d70b2a129c3cf87a31446051477386f30dea17b433785650ad60b942ac855702d1175e07f811d025a3b2c52d411d823a3b9c37986eb0bda39d42a986890fad11b620d912a82d303b423685ea823b03fc2eb8169023a06da236c1891e090476096811d015d05a607f812d02d21aec7658dd108da2c344ad92148d7705a407f812d1d96374458684cb12b646a20b4c5d701fe04b42d681691d963744236926911d505a676585b50dda1b2c35a8dd1099646a472990ee8297457c51b40ff82d203fc3b182690b3216c43768ed9029625b492288fc8d5743ac72a45679cca125c2b34693813a0264854414b82d2052a2b3c49315e1052e07f8599029603fc0968ecb1516125c53f414b8296416207fc7fb01fd0bf604e80990495075e6a48c1e81ff1a4c0968ecb01fe16642d886ed1db2075c24989cd05fa25a20ebc5990b621bb476c896505fa272207fc6930dc203fc90292550b32272413487911e6d03fe349812d1d961b842cc81450b621bb436580ff0f4a1aec2b340ff939209a42cc85b10dd6197435586ed1db227245438a851e6e460407f81d68f4f132c83f8e5321691e962498a988eb714b467e46e18bae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8462a58415066e1b02085c45102ea0b1408582110c9e2ce45328b4b1b9638fc1428d170342399c24e8b2c82d32d04364830702d2362c82c416995aa2bf420684510d92042c2ee9297217a0ad459f8169155e25d2228c657167e1644364854908a1195e0858a650b3a0b2450b8b410fda1c0435a8656916f123c59646c98d9202bc2ee8d888d932bf462780af0216359232bcf7f1275193629a8e36821716ac50b905b0c9a088413782d30216082c14e410b9276042c0f08b3f0c9a15242c884519d1e0c1e596848d1671042e228810b20b6193411082a7116e0c1c14044519276416c32682210216086c5a0826f1046196435c86c91efe467459f84c71816385c596849115f90c1e4118115022e2c6c21991d908a22f84183464d9682416c10d89b11276285c0ec82290c9a192432b86bf248a15cc8ce4d8b968204542ee854b1b1642f459f4d8b9276285c26581e1142e177449d8d8b1a4a299435e826922fd362e26e85350b9a44a45c54d899f4207d459f464f8f7e285c0be811502fe03c405090f30bba36244d880b91f422cfc0f3864f050136263df817f0bba08f412090bd12762cfc29a81e117163a3a6c3c0e91e0922ce439925b1165120e07484829ab721048788784961f2c3c0f74d59a21602325b3c2cb11c9044e2c385890225284e3928b668987122c0b944078222101c2614937926e44e24d6cf4d03d907c609381f0926f24dc50991eb12a124de49b8a1313591e8e0a587a291f300b447c86349a572a6c3df4d1f8b424922605c5911815342e110882103a21b0267ec267058133ae47587be99d309a41658ecc99af10cc2d1887f9ff2113c198887f04d5332e2958808998b155456a4ca783aa052a64ec1fb24ea488a64ad2b31a1932060f082290c9a195c35192450ae63492631c1d900ee305a609c1eb03d200d2408c2af0b4a0ae2225c0e900fd0c8e1e1836d0c0219dc34082f91e5e0c8c27f8810883b05147d2841d182603dc7098155198a1a7c22586e8982710740a28f09009e33140aa8e1288970e3464a8e1319023844706873f1c1d10760a28fa5083a3ee40c1441d98263b542d2858f028a3e9406680f501ee327465385bd0b9217640c1896b0d3e013c631841d072e112c752824d199606a447d8d8709723622665c5071b15329e0a28fa5192a3fe44b5c18302fe041490648fb917e23ec4e781d912d532767d2818302fe1a7c08283871ff24832609c1451f4a304c7f58c99055d285650a84609933176c1794c13828a304c76f817a992b0e4c8614c139826051c0a78cca982732740aa8d0a97e714ac9314bed9322467c4fa49439cda081c6ff478592861e1237cc4550df12aee55d8f8a97bf17747d0433388360cca22dc45b08aa3a925eec10720d51bde1f183b50ded1e865f68c950f42304c0aa8bf28f4332545ee8bde82a305443d04909a3260d52383c8f30e0e2422011c5550045325e04680f709893106031806918812616206898499230cfc91e45298dc614a2641c4071f1d31e604f809d18aa20a2355c2210d55318e19c828709e91c8e2c8858709a61c8a62ed03f006a07ac28147238b5616e4391803498b3152426a81e909f510b624d842c972b16ac5ca4c4f892e2c6a193c3271cc52c0619f8b0098930eb439745bf8b4a17642df4c458e2a3fe25f0cbe1050d303e2738286981b13d427b805f09ad301e2ae8b4b1c152ffe29a8d7497fb097c29d8d7497eb4484579494383c207744a145238a46123483d4ae995b61a7490f854b016e078457483da97b7132c2a991f6944f25d48ac8fb490831d8c0f08840928f289c8ee81dd128d21063b181e7119520b6418831f106520ae416882b03c221025cac27320690ebe18883ae970f1e3c20e4b37824e0604228478f824e1e3a573c31d13c52b162718f810ba52aee78c9164955f1374557831f157528f620891fe905b079c4164a0b8d6a4ad48e28fce873f49541cf48bf89ba22fa441c5530ec51df62d4903d06c6049c3a28525040e107238bcd490112014c1ef452781ee0f7a20ecac50e2d0d361a687fb0ef90e8e03080fe866f02cc19b439fa26e2a0a196c41d1db90186573806107463b9c37686b5213241647c08115023e0e7c18a832d21de00d43b1852703aa0884038439f95ce0e8c77386ed22b6403c1fa839f20b2045405b817f21321b2c0ba870f21be1e5c10d81d52042149c3b145d5879e3a3a1d1c0af0bba01842c981b115cd0c9e8858b3685d72e1c043406195ce0e8c2a580b702fe0bac2bd8061057a3f9486f406185d616042bd858715ce0e8c82c80b702fe041404d854b1fda16b426e832700e208840ba806116b2220c09084150d810c9e588875285d72b9c1d180b702fe026c2a585ad09ba0c9c15e90df00e218c417582e71fca2c445058e39176e443c51e8534864f2b9c1d19059016e05fc082809b0a963fb42d684dd02ea01845ac81211106298c20a83270baa1b02030c0b70a9641640bf810500c22d6689e8487221d282e79481111ed61952030c14520b202dc11282dd00c214ec505836b16b22e542a58df721be1e5c0e1901c972b31143788c8296b32d3c3788b5880c338c40a281611ab639046488c65031201825c3c0f71db90486090877c95cf2e1c573814a970f052c0ea8595168b3a0c2658762962300cc7254b0f848640b2578cf5d17b6) (ReplayFast.packedGroup 6 0x62c0c48dbb1b5e100c1d48743051a36d486b927e86af0fc439d80450bbe1a0c3018357014a36cc1d98663877a193e1d48db48bbf0fc4253810d0c5a16ce9568d2c86af0be41b78045094e04348eb83571b6e031c6968df9044a3de46cf45239da2038c7f7450388ba36ea255c67d03c60d5c0088f1e885303b408680391da217d42ff80a520da0ecc2ef43f187e2048220ac05d020a2adc09443f1821a0fc46db8db9082a12ac2148123110d10a61f88db7085236e2255c0d306f20dfc6d88c1f00ba022220acdbd06d636e41f88db7087a04340698433082a36cc8148ff90e3e307c6fa86a5090210a625c8d2c882b0e147fc43f19ff2105406983f107ea10a21f8c4ab06d610540698e471b6636e421e8db507e236ec1fc842887e30bfc08683f11a5912ae211841581a610546d983f70fa910567fc8db9021a0f441e48c771b6a12ac20a84bb82b63a1a255c3c91b6a34b46dc843d01a633dc2558dbd02460ddc38f8c1e89570bfc08683f123aa36ec34183f9094a18740ce84519f4e346220acc1f06ee0bfc1f591571da104360868d2c87cf0ecc1a343b9a01236ca086c14501a6105460f810d19ee051c37d8cb286bb0f0c33d410d821a32cc0aa8db8821b105460f808501a7148c0868dbb1a5a062c1ae8db709620f9c25d80e101a6104c34a86990bfe18b40d780a5028a010c01c8d61183e3ad46cf40d386ba36dc1e18db106ba36dc06983b30772441c6da4297820233da086c35d1b6e04346d8829708a2307c09785f30bf219f40f1862d201236cc22e8db919ee1a746d781931a5a12e46f74451852e04346d8835d1b6e0384077845118ee34b46d9845d1b7233dc25c864f0c0618b49564297852e34b42288db308ba36e40a78cf688a304346d880ef18ee01141ae8db70786402433f85ff0cc50a5e0868db106ba36dc60f82971b6636e439f8522852f117442b410d86ba36dc08683e907ca11446df410d9b7212ac0868c1f0a060564696410d8b6616142c580cd00a6043423283010aed04360778c7700a616cc2c2858b09760d746db80cd052e043422e87ff1b66056c6598041203636d418185768a0712ac2d9835d1b6e307c69686a719ee11746d98df50c5a3f240c285028d4f0d746db8d2d097212ec07086a70d3b16cc7d3850385763462255cd2d1b5e12ac0c4850318ee12ec1ae8db7007236e425c8657a51e17e43168dee8b67148c2d98d2c8c0b0f8c6da45b38c0a307c01c8db90b6612ec1ae8db7251e17d42ff869d1b621b0432b469d8c0a307c6dc803909764a3c2fa85ff0c9f0d746c98db68c0b03bc63b835d1b6e1a746d883c30c9e36cc6dc8d2d097216cc25d80e11b26180c302862d0d36104c0638fc9029e1b2622e8cf68d3b193c6d985b301a62e3c18083870df236f2327c0ef18ee36e42d9835d1b6e193c6d8869d0d830ecc1dc85de8d3b0d746db83e51a5a36e425d82510d2e1a5434085ff1f86198e0778c770caf0384052464f9a5a03bc63b835d1b6e0f0c88a82508bbf48046da45b386ba36dc6dd85b3095a36e22d9cdbb0a0631dc69684ab06ba36dc1f384bb01c2034c2d9869708260ecc1dc83c31b6a441c6d845b3807212ec2fb85b28b6f1a048e845b3a51e36e2291cc770a0703c46cf44bb86ba36dc6dc837f0957307c07a8d9e88db0df41bb8db108a336f444f8db2882b05646dc439f857a36721aec0f91b3d0cde5b285cc8667132c05b83db0812289a090c121065b0894057426d83b21bb437a864b1db209b411741b78b3e0b2c2aa87d882431d4456d81b7024216cc574852286230b7c33685ed0ad612ac899430f98b240fc2988d2e836f2b6c3a8839f056616cc18782c9059606dc13782c1243e086c95086cd0d461a747bf8522861f487c775866d05bd0c160f7825f1ae909b6922828104da19bc32082df05ca0c1410c430783b21b5436b86dd0c963b6431e866f045e4914140821905be0b94136830582a606247e2849306b90afe6cd920324bd0a8e2dc82a28567164473e90591ffe041409082bf00e2437c0f582b2857f0c1482c8fff020a026c2c8830718260cbc80782bf06210c1e82c8fff020a026c4108725060e4a52182d0591ffe041404d85910b0616142c08e17060a140c94a85b7066a1ccc29c4305a0b23ffc082809b182630642db8305024205d468585de860b160470b90591ffe0414090807121be0ace0f4816b9fea1b02090c121056613c480781e903d641647ff8105061e444c2a487f70242426482c8fff020a304c0f581e9056613c4807915b1e2a0fd427485910a920c14236832d17d20ccc38781990a3a05aa199c30920b23ffc86f874305de05742304305a01e3ffc8ad83f50a720c1486f82bf0c690c1612d8662824342642a48071160241647ff8105060a048439284fb060f0cbc1108034860b41647ff8105016e15245ac42b3a132306462e8285a0b204147ff4169860e285c0858aa3104605a41648b2d0596299413782c10922123c57e8b1b240a2cfc562822103e905a614289b102d22bf415988b716350ace0858aa305be19a4902843314162cfa142c16915fa152c05b8b2d091e2c6c4d2878915ca0ccc2998b3f168215745a583db144238dc25d8e8d05260aca0b4c4911659042e22886c90aba05a406880dd02ea193c59c8fff15fa10a4207810a82d305a44118305060d)) (q (ReplayFast.packedGroup 6 0x1146598259001236c413e8c770082039407380530536098603182f680a70114659827d18ee039402b8daf04b206246dc8dbb052e36d404b8053183e018c1bb860b1b6639dc364405386d609f463b8045196603940048db100ae36bc12c81891b760a5c6da809701a6014c043816708ba36cc03486090bfe09847ce427d801236c46dc8dbb01a62e3c13e836b0642307c1848db707f226a41e8828c8643034c1bf83771b6e36cc1e883ce84fb015c6d78259031236e414b8db5012e0114659827d183e018c01d80e905ef3bc4947427d801236c402b8daf04b236e46dd804501a62e3c0078db300d209f46db83f913520f441c8828da1aa3a4c212427d83120a5c6da8097021a3eea007c38708ba21d2004c0571b5e09640c48db9052e36d404b80451966043418a8445010a307c007800900d236cc1288c77043e09f41da8db708a60e2c3dc427d852e36d417d80451966012408683210cf2185408c4251877a3f12007c2971b6a025c6dc80571b5e062412c8085183e0114659800f043e31dc07283bd16fe182210fc36b1a91003e14b8db5012e36e402b8daf031209640428c1f001e031e07680e51b6e31dc026cc231b79003e14b8db5012e062412c8085183e0bec0228cb3088a0124086860b0c12184c33b864506420ecc1de8c77009a42e41128fbf1b3e003c844821f1b390216031837d01d23bc40424057808a36ec02b8d9f212e09f202bcdb91b760a5c6da8045196604340698db701ce03b425c8c7701320a346df8251183e00ec052837f251e36c42f985fb00b2190c34d8d9f018e02e48448057044a36746b081bb043d09460738c771b7236dc6dd82971b6a0114659835d1b660bdc6d883b504a20de217bcdbd07260bda1bcc3b5238d0bde07382f686bb034c04c81a30806037a184cdb9008a0dac1b98691062e36ca17bcd4918ed06560ca86210d0e3f5a14bc3b918ee0a5c6dd8d2d07fe44246d883bf1b6e36e41ae83b31d460de40228cb3088a012417b8309064236cc128c6770d2e09421aec3b918ee36e41df8db7052e36ec69684b907fe44246d88379008a32cc222810d1dae0ea417b928d1b650a5e1df8db71b7204342568d2d031603b40d7862b0d1a0f246d8829706b90f2607684ad021a062c0d7862b0d1a0de41ae43bf87723bdc63b43b9808a48a21aec4ad008a32cc086844309010d5e0228cb3007604341fa83f71b6a41d46d940e79b7a0d5c07380d308cd0d5e1308c1f021a10543784261844a034c1308d9e81cf36dc6d880e706f236e2073cdb71b6204340228cb31b7200466c986010c26039c2228fbf00220d7218bc45d02cd0c0e1b98db8852f0dac18180d3052e0c5c62b8db6862f10241b58045062e105214bc36b01a60f2478d8414847b33dc0c2c04519662f9c30c85ff077e30020b9cbe719ed05be8ef87f31f7d056e08681a10b6633da052c12f1ece1bda042c03f251d01166dc83f1008a31dc0ad810d014a36c40428db71a5a05e468c8185094e03b40d7862b0c5e1a6c3408379077205bc1d48413076a36d20b7c3e30c9d056e08680a5010a36dc0228c771a5a05e468c818507e2129c07681af0c5e1a6c1d98db907ae09447598db2810b02946d8804518ee34b40bc8d19030a0fc4253810d010a307c01f80e9035e18ac2fb807b06fa36e2042c04518ee05e468c805507e2034c04283f70716021c0ad8cf7084e04042538b8f07960f4c6da8e931b76122c1f68172810b011463b805507e2034c5c78db3010a106c1e980871d26056c2304085814a36c417c8db900d2011463b81791a32024c02a83f101a62e3c05c8d9f1af608f48448e931ac236746dd804b0376477c33f85e1010a0a5a052c04518ee34b40bc8d19030a0fc406980a507a20f3c0b7829b9d12307a0b7cdb3094e043407481af0c5617dc0b78d611a0e0ddc6dc416f9a82367a052c04518ee34b40bc8d19030a0fc4253810d1b6e03b40d7862b0c5e17dc34d80a502de307c4078d07018e358402b8d9e82df36dc0528db307ca34b41f884a7021a03b40698db906e612aa052c0d3014a417460f40a5808a31dc69681791a3206141f884a7021a36dc07681af0c5e1a6c31585f701a602946838d610dfe447406380571bce0e147f840c787660f343028412814b0d5c6db404587e2129c0228db1018e307c69680a51b6e0d5c071810d1da210a42fc8dbb0c5a0a6a052c16f1a3234b40638c1f008a36c41f88db90136038c253810d01a602941e78db306ee3b442fc862d035e47240c48dbb1b5e09f46cf43cf8706420a052c03901c62e3c1d983cf014a3a4c3018dbb0c5a47220b7c0a102de05fa20acdb7183e0d5e1bf8db8818f34b41ab8db707e201146d880c701a636e405084a7021a12fc0bf84151b660dcc1f284ab88a2021467b4451830e4ab42558626882b01741c3845d082a048c043435787e201146d880c701a6129c086839109763a1c67b81231a5a4ab4315861b082a1142022c045018f039469640459b72034c1ab8cf7008a140c68c83f1094e04341be8ed10bf218b466e8d2c808b0d5c67b80c71b660dbc02283b307860ef46db8d791b690116022810d01a6148c281c085183d031e696835719ee01141f884a7021a031c1d980a50c0618b40d7818b0a05031e696809b008a0fc4253810d01a6198c05285fd0c0619c431681af018e) (ReplayFast.packedGroup 6 0x19427e84f7070e43fc39240658a9236146f340519f4a0134784804f0305013607a8de68063204c3568e6a801b4264028832b06720cd40328031001a32dc00a8437182602141b5808307220e1c0e2804d001a28bc03d800d2512058440d812080f701ec3328349221901368468b4b001a01340b08e36809b2d2c0b4804d1b8a4804054c4bf02410216042805106720e44052cc3f02410216006805100ca0cac0188c13070e32dc00a807b1fa2443203dc25f0562379a028c00d196e42642ae80650062003465b8051002a1c94509874b1c3201ec0908ee900a23d6c1c590b90106003420c80850a320b8a042c7e501fe0ac4944816880f7164402880310e4a13d470c839706be1724028803508b612f409040658062014478480cd0e4a019427a8e190b9203dc262812080cb00c40288f09019a1c943a58339090e0194034c81b015d019600a82b91d6a379a018c591002a003465b803100ca01a41c3805100b21574158928880d301441c3805901fe05a2032c591006213cc19c805680b300a401788ae809b013472d8ce50152324a02bce8f024101366e48e690a02395a022d1e11c6d00c60268139006200bc0148137001a011465b921d22d20e2c2ae8145001238dc7188e2f1a12387412b8a2307d2111466481051a8634740768f0280a71554792404d9f4a38648164045887600c4014802f001a014400a804d06c201142d5813f0b721cbc15281a300a6020c06f405385a60ae2022c015008a04e415a40458876014c231849b009a0d840188029005e003465b8051002a329415882b5243a04dc0b080450e1e301c7038057144617c202bcdf3088a330a029c02f0b024872026c02f00a20e5c07b8f0902720c92024c4fd09ee0cf47c680cd0e49011606a819d022600d200ac5a316c6202409040099a5a00540738c770092002403181d68013002400a8db7096203b414b8db507da062c04b810d1e0a00540738c77009a36c402c804901322e3c0228cf700ae01a40328dbf00a6367a034c0151b6e36cc18182971b6a0bfc34080150e1636da032c3011f66169c28a84590aee163202bc015001236dc25880ed0316043431581ae808b00540048db7096203b40c5810d01a6367c022861b0c563d8a022c04517ce32ca029c01501ce31dc0268db100b2034c5c7825904a636bc6ce908904660f547f28262809b012400a80e718ee00246db84b1052e36d408680a503ad012600480151b6e12c407682971b6a0fb40228cb306d601346d8804905f60ed420986970cee470c6dc404d809a36cc1b58015001236dc258818b008a32cc1c38db9001e307a026c36b002a00246db818b052e36d408682ff1b721c2c341862d1f91007e1e990d5209d00566dc801f1b620a5c6da80450012025c1f6818b002a021460f8dbd1846060a00ac0bf003e005460f804d183e36c40228cb3021a36e40b6844506fa114c442404d808a32cc00f8db100920024086836b00f617e43528db9095e41a200ac2971b6a007c6d882fb00120114659810d002a0dac1c58db302e236e200ac04d19ee0114659801501fa34640cc8068802b367c74a8d61018a02fc00f8db10012062c14b8db5021a014c6ce8253037636fc00a90790c5a129c0d74053809a33dc6cf801f1b6200240228cb3021a02740298dbf04b236bc0cf86e31b6605bc6dc4053852e36d400483ed022241e40cc84a709863462026c2971b6a007c6d88045196600245f3804d183e061463b8d49008a32cc07d82971b6a0fb4086836b071606546d9404d8c3a17e430d862b017e0114659801f1b620124004818b021a034c039807b21b20dac1fb842b094e01340d9401f8012062c0228cb3021a015c67b8be70c3618ac00f80bf00a5007e004805719ee011465980fb003e0dac14b8db507da062c04b810d1e0203a46cf8f21183d015e7448c1f00ae346404d819900ca36e2034c09b01a6037c1fd8dbf04b2094c1cf8dae80cb03a4069835701bd015e60f80e9008a32cc14b8db50012062c086848b2396188c3138053835a013616e8ff51b3d007e6dc80090316011465984af0536003e01d865680130a5c6da8045196636ec6dc800907d60fbc6d98dbf003e003c60f803b251e17cc0f1845d02e5003e6dd82971b6a00241f58db307c636dc022838b001e36c422e8045196636e422282971b6a043467b816701f61a441288c76803f36e402280d306d611b460f8dbd17f6117400f8167010d003e18b8e86801336e46dd80091b7e003c2368c1f009a36dc073830918ed01360048dbf1b72003c2368c1f009a3a246d8404d801236fc6dc800f08da307c6dd82971b6a0dbc6d9821f18ee117411e400f801236fc02b8daf031236e46dd82971b6a025c0228cb301a6003c60f803b01d24a3c13085f50bf204942ff862d1b3e1d64029815b033a31dc25c8d19046636dc30889a91b61003e0048dbf00ae36bc6dd80d3171e031c032804d024a367c3ac800f237636f2007c045196636ec0048dbf01a6015c6d780c700ca01340928759033a346407e81a119ee06246dc810d1b6e039c25c8efb18ee11446d8800f1b6501966dd80691b660194364404d80ae36bc6dc8189052e36d404b86090bfe181c313805318ee04347e4804d1b6d014e0c48045196604340738f9d035a08946cf82dd1ef1002602b8daf031236e414b8db5012e))) (q (q (ReplayFast.packedGroup 6 0x19e2a9854b06650156602833f1dfa0a1a00fc0f3003d0146348896a8093154c78b4047920e11bc481401384be07bc0248d670572097c0f7804900a200140098bfd17fe011c2ca9080808f485c02384cd1a95011e0a28d6705620a0c6ba8b83168a15b427086bd0d6a190436a85650ad6153c0238c1704320e34040815f0e62476c28f4051809207bc12f8055000a004c024921503de0014009804900a2465c12f894d1ace2ff41588f5124660d8c09e81f90a9e45a438840558572359a028d2151175012e76581208093001400992351081011e27f83e901d6405c0978d6d0be6144c78588991abd004e0f7825f0026348c002801311f63cfc172401380a214ec024800503de097c00982b91ace00fc23a815917da30bc1c98ff8807f213c43181d91071004e028853b06d614d427f8049000a07bc12f80470096019c1588055182e00fc94785f30bea19f4785867500f233c414a815d0526357c6558d6904aa081400981311ad60e3c1c28d710dbe35b203cc36b01064a3a01fc03f007635ac655838f070a05746b88d6d000633c202ac8fb00aa076c46481e511b901561b5806709fe01540b28295052601e4074928f040617d42fc8cb11b4219d4316818900f6369c1c783891b4604246d2407b828a3f2203cc14517ca307461881b90312095410286330c6e19d431680791f9230da03cc36b071e0e2461981091869015603c80e101da039407481ab186e2f4c2838055083602e203cc36b00ce057427f807900f602145fc8c3d186a143c8658c1d0c3e18840dc85e70d0e3334102408589fe4a3c10185f303c6021428790cb1a0102168658cf480f713fc2868513187a080c6d6407986d6019c0ae814509fe01e45fc818701920d8c61a407982ba05141b584ff251e080c2f981e300f2021403d85131ec233d2042c3f32196405c67c407ba51e17cc0f1807a80f3078c1b5815d070a01e403dcf6119f501e633e84ff23a1019e27f81ef1ace30bc01e80e9251e080c2f980090cfa143c2898de923a23782025c1ef0506166415885b11ace05b461786f30dea23ec08a8063007a03a494785ed0cde331c2fb82df0f06062430792910ad5011e028853b06d614d427f81ef04be0e4c1ca838d00960ac414180468097359c6ef8de31bc2012c3398f2f05f231ec33f8fc12171011e028853b072601240f7825f02c2057c0238cf1193633e4222845317d9011e12f80510a760e340b08395072614d427f804903de01e437386210d0e011c6b58d711e5e35b2023c6e70c323be407d81450092011c0334079997632f465f86171e5d0146024800503de097c6ba8de705720ac4141807b00a2021467f808f02c201e4661408f83de379c0428cff030e35d40ed8283028a30ec0b280e902462fb42388c6d1a9d021614a815f24bd01e60ed814501f61b9c30c8ef900cf110c08c40518506379c0f78d75119223740f28051187605840af8cc319fe1b9c0c3861b0c5616540334051850605146f380e900a201e467f80838be6078c7b0407b84be34ea033d2ab20ed01461418295052636ac7008dec8093097c02482b91bc90126002804911f605142da86f50cde0b940b181890de617b431f86ed0c9632b42b284b707d20964028904b010a019c3c08dd30e81014607687670ed23c12024c1ef04be35ca002c25f03de24dc5fe8bff0092014412f8d671ae60ac4141836b09fe01ec4a888cd12de1dd43b884b50c7619a436a8219042a0b9416f85650ad603a412a81890aae4a441308f23000901ee12f8d6705620a0c15c814506d613fc03d88ff13aa4acc041863b0daa3c2c10c856b0be603ac0978e3b1aa901ee253814500f61d24471874d2566325433486d505ca0b7c2b585590aae0624042c0ed1e09020e9598c810c7606f410a407b894e051404192b3190218ec10c809500c601ea041cecb0d1627ea03dd2b3192a320431d86690daa094c10c82e505be15ac075818907d23c12028c1ef126e097c6b382b91d962c5c2478b2a8093097c0f789371ace0ae45fe8bf50241011603d8051001a379c02285ab00921644041801d006640fc75282a31eea11647f980f90739020e0228051172a32dc024808303d61c8c3a54083935a012203dc051009201145ca85ab235a0a843a582711359011602880090506003404d809d011e026404f8c85188e37547148d1d01c6093c022807b1a1238dc0c681010bc501967798e5e808b04f40068051196e0194004809d1baa093c6238099190a038c04d8d1d013e38a4033801500f6011463c8c5508ba1cac7188e3508f6032a03dc0d700a232dc2b04065813e035c04e881d0ac23152028c049001a0dac0e0805109fe0d8c3ad82831882019404d809d0132027c6428c471baa38a47118d1d01c648bc1f586830d02187409a8d09053238540c7923080cb164402884d1009207043ad88070b4e0d8c21b819080a33bb4024d2a70162005470c8448801b005400692a70162012404e809900a215241254051813202748498c7f0eed0126006805100ca0e1c19c804902be45a427b85c9244a0482024c05100ca0cf41c3800d002a16447c680f5056a0ae402c80490b9248941798f2714290196028801500ca0ae400692a7224e42e428c805080cb003470c84f900a201940af916907160292032c00d1c324a9c89390b912d5014600680510102) (ReplayFast.packedGroup 6 0x1aa0d9c55300d613440d6c06d0357431c0f080c48347129c057419fa46a223a0c6c4a70241038e2ec80e30b423e8c8f2852b13bd038e0718911122e067c4a289150992155448c818d093612143308a18831b176455d923b12f20c54204835308a606341cc419f8e7217640cf89de81c7124439e85d90b4610cc0d18fa301c6277a0d1cff9062a40f408a84910e7a355c495819f1252413449686cd0dae1eba0cfc5a3034501ae0d5819f018e20e441e84cb0aa606b4418849500d647dc41b883b100a011a0d6c19f035a17642c780c7036220e20d6c837091a20d20cfc83f018e20e40cf883b232e1c6c01f8315035a113441a843509223f3441841ad907e031c41c91850dda1b2c35a9197007e1c6c2cb882d0f4e20f20cfc83f018a031c41c883d0746132c90a81d5007e1654773907f0dda0c54365819f0a8a20b20cfc70d0b261134229894303e1031e0cf870d035610cc7fc8ead066206b441f85a3018e20220d6cff9066248144188e19008e40f438680b109d63b9c37980070bda169c489883a835720cc2478834833f067c09041a38866038c0d0c9451ff2063c66b419f906e481424a883080d720f42a88ff9062a01ac41a419d8442099469c405980360162068c5dd01a106662688bf2832b0bb4458419189b2074a0c7c3390e2906360278a1a830f0f74531418582c2427a068c0d1123d05ce1698a430c4a1efa0b8c2ad0e7505be2ee81450b263fe494084c50e763ea42ea82b50b462024344911d227e13b44b4416d89a216442a4903f01721c7431a826f11f1056e2958e0482a306c47d0806c808f054402382c9029e168c2c7873704de2414160815b1ff210cc22781271d42073c2e9415191ca011c0a88b6711e505460a88907091a24120a8cc3f177e10242ce849b0cd6242a0a4c5db19d5011e0b78047009620ba023c16f120e053c39b804702a2240c76a88f3035204743834047808e05240b7890711a62394134814f0b4610cc231812b02da3b120a8c16f1805011e02381a302de053c2c782db120a176c4e1848f12063fe493986c309da277a023c14502de053c0a890c30d3e107422980471a8d05460a8814502de053c2d188d308ae1174135844f1206011c881416f829e354c0b788f3055223942ce8c3f081212a4485416f82de20bc76581498292240a0b7c2dd029e354c0a282af101224240b78151051e0b04482814f0e6e17642d1858f0982115c24781cf0922240c562890082df0b740a78d53028a0abc482814f0e6e0b641aa81d1092224020b6c49d1209056e2478902829f243491a890a826b3dec67791e280af0cec03692050a8e015c07f8a31223a048202bc5470b22015a098c5db1f4101b60988a7100da28b43e08ed515a101b6141806f15a204c45388135159201b461f85db0b1e3a3c13a89de80db01b455c4135894e04c4538828300de2b442ed858f13861e32098c131145a202c5674131826204d42ec85a50b1e09bc3e2806d157215d44ed84330b1904c60988ad0826b2b242468ac2826316542d886eb1cea09bc09882c90fda2b3a098c2c11586086c9208ace8247083c6048c2502aa053c5f18f5d17ed04663b18123023204c476a8a0c826304c40978a06826304640918131178a283409a80ae826302bc2a4812302621fdc50641319412165c0984119815e046450391e70566279a08cc12300c2283426e8d45023227740ad89e70ef2108c18d816d068e27cc724416d8246176c4ef415b824604de2ed858f138504660918061141a176c4de8fa311b628240da811902da279a091c137140e1d8c0ad8122826f1d8c91a8a0d002a04dc5048763246a2834295855302b6279c3bc84231c0639a47b8855e82db3f6c090415b939a056c4de816390161d8a0adc7630aa602bc2a589cd026e28243bf92350aca3fec50686d50592163c365826f0582086c110926d233a281c263852b181904de09b8a0d027203fa09bc121139a04e44de8c430e061ac409b89dd128a281c3c588da826f1c142f681371226281c90289e68273155436c85650daa09bc3b186cb210d04de26485550e021c0c38286b50d6217b48b28ce106da158a09acee70de617b426885910efe0acc4f387630862277429688070e9504c616b8a08825f3b9c37686b50dde0482091c9e70aa6048a092c433170d048e26585650daa1b2c29f8119874227f2089ce3725123c92086cf711fcd0426348808d2186149a080c1d91e76491207ec07701f7078410c84b50c7503de0f092b30d7503b618d81e117863a42073d16501ab1ad436a9048819b30fc7478d7b0f7d032e15c86e0819340e4058406980d2114a062c0cb019a035443085d90192218c53380c48193035443080c9019903562d180cd08661c4c06a885b081e031443180e310ca166c501849d10bd038e2c9852b1a3e13442de8ebd0bb60d141988727055d03560668fdb240a216443184110189034e61f8bbf081210b200ac5310029033642e848f10bd032e585886881931c4c2d184331ff220247568331018f139c36340c59ff20c544ba8762817f118424f850d19a102e67b784f680cb0a0c7178c471c6232146ea800906fe0192052c59b0fb1027e26984fa813b0b5417940998b563dda047c59122e902168d391f312f5020e49f88cf117a079c476403f905600fa03dc9371b0501e62e6857f0581)) (q (ReplayFast.packedGroup 6 0xab47398af10166426476a8cd90fee03cc0cd80cd0ffe10cc1a681511386074417440cd8b1e176c84c836713861adc20f8c3e816710ec88c85110c8d006e2ed85a30b7a14ac069824f212207bc76a9099055a163c1798f691eea006c059801d02023fe4094818317aa0334789911b03b504062d18cd91f4616f4295858f069a10cc29e40f3a14e1e6c0bf40b38b4633647b4858f0b7a006c0a18fa31ce614ac5628223006a0d3405982c103de099c24f849b1d4605440d883d9081222cc03b8793020224fc92d89aa803700bc00d843b2232220431a851102fa3b7c8b440d38bb6168c2de858f2132048c069802f0036191c28591190c69034e2ed85a30b7a14ac7d180d301e602bc2ed8fa30b4616f429580d301e6108c0919091055a42644ef83471ce6052485180ad0f4202e417483670d6d0526173818320d60352079d09105ce176c4ef82ad0b1e2efc61f84a1161e429c21382bd0fee03cc122854c81a7176c06941238bb642441568af101a70bcc84885db0b4616f42958fa313be0b9c0a481208157007c0698ed521220ab42ed85a30b7a14dc66b80ab145d034e05580d281b3125c51d40d39daa424415685db0b4616f42eb8a2e815702ac2ed85a30b7a04c429b40ab8bb6168c2de9091055a3b542eb876b0241021684880851daa0ab42ed85a30b7a02ac2eb89f70f0e124c08c8bbf187e128c12e40ab8b4616f429b8cd71f4227aa042c5db0b4616f42958fa321220ab4062808500da01dc0558e7301b2034c61f8c610822046206cd091055a031476a847308f227d408c816f2079034e84882ad1ce6031403680770b1e147461c40ab8b4616f42958fa300da03144ef89e9068e27d42068473063231448c98e48810b176c2d185bd0a563e8c84882ad0b1e034c4ef80ab010a2efc61f84a1161e109c07c80f31932173406a854c810b168c2de852b1f46277c1a3842313e61de404292a31c9102ae2ed85a30b7a14ac7d180d313be0d1c84882ad018a275c055807708e60c747398c5081a7176c2c781b08157277c4f140858b4616f42958fa307660c6c4ef8423068e392200fc0d309fe424415685db1daa168c2de853719ae048c0428131003e44f413581ad1da63ea4231401f803e424476a84ff0b460ab42ed85bd043e14da042c1f101a6048c04284ff034a42442ed85a30b7a14dc7d0843b0b16161c76a82ad19ae163c10780ab0d3e2f746ec8129214600740578a73177e34ac06c8c2908aa404c05c40ab9daa176c84884ff0b4616f429b8fa1055a335c090801f977e128461f911d0306109c055801e835b176c06e8f6906d233520d2c43b21220ab42ed8ed508b2050c7b48cd4824713fc2ed85a30b7a42f429b40859daa13fc84882ad0bb6168c2de853719ae06940918849108607ec042884d08220a7c7d088470846371c2058d2f0419021684882ad177e126c04288528247069476a84ff21220ab42ed85a30b7a14dc66b8077035a255c0fd8123131e2efc24d80851329048e76a9091055a176c2d185bd0a6e335c7d08981081a048c211820f1b8d048e2ed85a30b7a42441568ed51212048c0a441ad80ee3b5484882ad0bb6168c2de853719ae11cc08b8fa1035a2efc61f84a1121205244758af1084e03cc816820f01b106b621189850359069676a84ff21220ab42ed85a30b7a14dc66b897312a6069432c86c50ead069684882ad0172045c76a8953226a07540d28205015d034e0f890d10a6242440698ed5055a175c12885db0b1e095c130895d04c6196436291a11355098e76a853121220ab42eb825112ba447c4c84261a19a255c24b81b112a9095e42190cd109d094684882ad1daa076464e82510502095c616887284af0454102812084a332740ec86590d7234144398a45022e15540f140d595360912069ced521220ab486885d70a6207c406a85550b3e034c090424f8bb6163c73e40d59daa03545228ed50bb6163c24b8e7d1471035626480d51a4908f624a811883e307c43b1421f99ae0482102d091055a3b5461f817d23263b7c3d041f18aa213fc2ae81f11daa08146e681fb0b36034c45181190da639d47c5849d1375081684882ad1daa08145df8c3f093610242cd866a840b1544062811908de133c2b286d70da61ac473a8ce123423e2c1a99209137107c676a820e83cb340c83541e3887e15920edc44d0241075e40891e483a7154c06941bb84de29cc6b141b5a4d21d8a0d9c43304d506b6630869f19b506ae85a8762834319a436a86b2833f166c8184199822a355205cc88d033221ac2a9806b017221142b286d51db2488c06241998aa601ac05c8845033e159436a86b50c963b64365926f00da06644458bc510ee03140ec9245060e08bc2b98f868333159436e866f0daa1b2c0cf925d04363b54137887702db0b7c087c2c9058102e605c810f0a921fdc0cf410f818a067c035806d1efe1af432d8ed51d2221aa05cc06b017201b42a981aa817302e40cf852b0a921c6488e81a1024102e603588770172222c26785510aca1b5435a8ed90d96150410d80c51efe3fec03682c90a922f5c08781d519fa09e2087c54911c20afa05cc06b10ee02e42a781ad0e3205b205cc19f0b42163c38c8553036614847b281b500da152481f81991cc202e40ea80c5060200d420b810f10d609bc88b87c91e2237a20dac5530356) (ReplayFast.packedGroup 6 0x1b2c00740bb9dce0002005d1630241000600586490d7e0004069400b8002002c8258774801700044008001091e00b43f840018002002a049c11719d1002e00580ae804f024404a864b0455003e2a187b08017032c09040018b1e02ec00580c30126025c04a84a70bb2000473e911d01de08ec07c8d1b02f232e469980271bb613141b58155001e06bc615862b0722184c9548dd681df163c2ec8e7d020a145c2ec80ee820b024404b80f9223a08d463e40f98b1e176473e80ef875a35e425e40278bb20d548f7802680030d5488e80f901de10842ec84a70982439c085810502f20004027839507223a642de81610b06444a000c36b075a000406180970122323c637865717b1042e0c189a9249a1f9c2a640f98bb240dc077c0ef0e9e4472077c5d9223a202407c8fa11a6e13b41a88ff901de125c24887e281f31764048809501f20ecc24b89df0fd21d7c3de831b045903e62ec810b13be03e2085c5d90b1e06c404b8091012a1da468a881681f3024404a87db0fa21d743db831d045903be04880950eba1f7c115903b24b9034e04a80970a86209a04dc02d0241021e90b812e80df16b400940659566124456340358602473a016c433089e10cc226811f019600d459b8ecb005600c40328441013610cc22683151d962cdc043811f005a138c19883010ffe16142d38a1101a614cc23084a107f201ba032c02100ca0c043ff8585058636043fa40d58b3a12a2043c08701de05fa065cff91d9640f401884330b4609ac180811f006a2cdc04dd09900c900d676580310866164c04d8edf207a049c08f817901aa168c7fc84650602032c01a87530b92052206ac0d5013640f4093811f0e6a00c41d8809b024e169c7658cd90aed03567fc80d7207a049c76580311dbe00ac2c980d5021614cc51280b90ee603e43ee83011d1619541a540f988c21b3c67980f907f24354749410b9d9600c476f809b00562bd42ad82ce81ab40f406b81791d9600c476f809b0056035457a8abd03d20b3a06ac55d1dbe14cc51280d505de03fc4af40d585920af406a824903aa3cd407f821c81af3b2c01882b480df1b3c036806f198a21b474b810a81971e2401590bd13bd00ae0188ecb19ce00ac01880d7019601847fc83391d962d2c2ae82b50c99032e08980ca824b3d7c126411381ae00ac0188d6481af035c0158ecb00620adc7fc8fdb087a129c1b580ff0f3e2d2c2ae847f0d4219f49098e2b23aa38941c28e3681af00c407f802b1fb62bca065c02b1ff20ce47ed80310866050c49c80cb092a297c52b8269196a3cda065ca39196a331a015cff91d9600c4219801b0b4640f41358385055e170a014c02b0052032a032c0350aee49aa018c5930b5600c42198ea5011e47040f940319d96023c13785ab0866164c092803114921632018c1131ff20ca4219878f207a047c2d58593006a072c21981130f1e3fe4194903d023e00d409280d71fb603c413785ab0b2604b4872838506c20e0c1c383a9039e0ae47bb8f530ac200c439680648063091c69f803118aa24ca096c0d701e209bc2d58d9502263f6c7fc84330f1e0ca481e811f006a049406b808f01e209bc2d58593028211740e782c702f2091429a8f9904ee4402092c1131ff20ca4219878f207a047c137860d08be05040928035040e04c2092ca5b01af164c2d5811304de10cc06b808f1b82292409281cf20b5035e08984330c1a04fc137859301ae492c09640d7822610cc306814108be035c2b384a4822740f4047826f0b5610cc2c98dc10226072c09b84db1d423fe2089c113026f05bc2a5808f086609bc2c990671181044e047816f0b5603c42a581910a6604dc34f925f096615740894137811e09bc0b785ab01e2152c0c88593075e14cc34f819b02960ae408687a5026d066e2ae816916964a246e28d9b0f460ae20c8c593086616ac137808f02de152c18591cf089905be0b78ff905fa09bc2d5843308ca43b41808ed30e8a37020b7c2fd011e09bc2d584330b2604fc7fc805d1d420d2c3bd80348293073c12540f181e2023e2a48ff904de10cc6e0808f09d60bf40c740f184de10cc2c985ab1ff2492c81e8ea10292006c91b8a5b0ba6073c03891cf01e217242de838508ca3d7416040f18b2610cc2d5903d246e3fe4925826f1d42006c52d85d3039e1734123824b01e206720a4c26f0b56164c7fc8ea11b8240f4219924b023e006c77180cb213217240e381cf039a0a8c12591ad02f205047f44143878e2cd209bc53312b5032e84c8034805f04fc139802f0b56032a098c5a706c600740c8900d11dd048e7ab82f48213169c66c41018646400a079c1c120c9034e35b82c28167207c2a38108810b3e944b5401b803602145568ed50bb6424415680b3019b2c3448740b38b4616f42eb89df0a56335a042c0850bb64244156801b00d63b542c781310166033481e816f138503362ed8ed50b1e239c490892304d248b473e88c2816704c484885db0b4616f4156806b1daa163c21e80b3177e30fc3b58205161e014424d84a30812011c7d48e7d08e6349c041848f0b3a19ac4a38b28816710f409040858036021446a823d21223b542ed85a30b7a0ab4035820502de02ae46c848f11ad021600d8ed5119e1d8c09b859d03a5007e27785368037007c04280ab01a6006c2c790910b46176c2de852b1f46)))) (q (q (q (ReplayFast.packedGroup 6 0x16442c78535004e163c2ae8b4b17a1034e2c98120817311c45e640658372084c0ff830c804f15745e880270aaa15745e8859100ca154c59e406584622e2c91a80da804f164c2ae8bd1144616442aa85530ec62cf490b859520ee26bc204849715f601c43ce915a800b009c00280652239015e2ec8e80804f009c090800501e202ba023c4b50341009e013804714de123453640478172015c16580050242046413480cb12ee0dc402340b980ae0b2c1884057813628ac4a9805702f626da036c0e902a604b2032c0650b9200142c7815080cb1dbc032806d0a8e009c05c8a69092229b205cc06500da151c2e490bd12e2011c002806500da172485e802703b2097c05791b100ae4ac40688d3709de15745698d7680cb019401380d312c6079c53a8553245a42d4133856f0d4602e2069c06501a625f42a980de81a7325406980650ab2155c0fa81e700ca137401387b502f64acc02381ef04be19a407b82e505be35cc0ac81890001037e3c290c681a701943c284dd03de011c013825f096a1b542b583c5076e0f046398d6f194235aa068c1d70b8901962a58ab10aa6343435a8f7f008d009e00d8005800a01940368ee70dda1ad4365802703561d8c2ca90ef134e276406987a71ab5009e002802700cb00140329235156101960029205246a1702013c06d24d2053a002c065000a2b1c247802d157d0016068802700090346563848f240a2afa05cc6cd0e06462c9504027804e2b342468ac6804f27840138a3101a20b242ce80df01722b5c3f687011db23b1c88f8115207a2afa068c0d101bf3b2c3dd40d1a52e0ad4013c5dd004e1f3c82d82d322fa219c56b87bf02ee05cc2a98bd5030604a400e81bb01a242f429d8235080e2f4474740d181a2037a03dc1ef00f5066e81e8c8c832316b440c417ba56606820b3c53123c900be01781eb016204843ca81ac805f00bc5bd819b0e4a131c13786cb02ee0b1c10d819102f500be5bd819b0e4a134c26a81670b5a1b44017419b84de2dec2c8819b016207a426b419b833606b657184911611066e1378b7b0b220c3c26b416789a216a413785490b22059c0f591f9242237641a0416784de059c2688b7b0b2218d20bdcae3163a42c4584414982ce13441378b7b0b22052426b41798f5205e40bd8a89031605f454681ad0336164426880b1029207a413786348337066c54341ad8316066c1598a86833727240be9221151905f60bd8a8902fa066c090419d8b7631920cdc19b150e1764535858f031639f45458bdb14ed066e0bd8a890a5606720c5c1ad03162a1c4b2817b151205e447a825f03ba27240f783052566359c297863b0556066c53541ad83162a1c4b28d111519062e0c58a851519062e0bd818b15110696268852b0b5206948208f330a4106961378ca282f715540bd419d82f216948f241918f2a04820bdca8b02f209bc3e9417982f629ac0c88a8902f22a342c7819d150e132409085d90aaa47dc53b8e7d12ca30b447a419d83222a2450e819d03f623d20cec19d14ee0644544817b14d6244c36b86b10cbe28742cf840d1406126c2aa85050a1215cc1a98ffd051506760c88a890566259450e88f5193a27220bcc19102f22a220c8c19101fe2a320c8c1910241066e3b2887a8323163c0c58a870bb223d4545817b14d6132c2a991f714ee39f459889648317332c090417b81fe2a3400a8a8702f60e8c546417b82f62a240bec805024105ee5438a1d1392433447a41798f862a2a0b7c7ad1369059e0f486aa829307ac70b80b082870d8c2be828924a2340c80f41378f2209ea098cd2115dd04be11289ad0386416a000c0011b0d04b60008f0482270004200410b8002252a082c553127903e62a989b281df006c29a40ed8e1e320c8c340d3a54a0c6c57340c39dc6006c1574091965249a4496408d964e201458f4089882206a47c2404f9fea381a026cb83044e2e62008c04d012202240278f91006e02346a480111c62321471a81451a86059c0c584af027637e41d58fd281230224027808d01220c5c71140919f223c6c044804f199238746c18e31088a0dbc229804713b207640f08973224e01b2008c089009e35240bd8089009e332478d8e1d0032352464280c31c460044717809107ea38d471483bd01a618046008d4281a71a048ef8e3080233c6c70e8089009e332404681451a9232141b680111c61030e1f08e1d190a0ff4202840307ee38a471b8e351c5e215417d8d930bfa19c41d28c55057a173c70a40bb984e316c2808c68813b08e4610409793e2247400a800a812b2474005cb03001649a4584400b960607840058095148209a4090880522962c1204ac1e11daa2a0c07d8121100a458c5828897102a077c0a98f830d79002e5818ab5012a290407d80770016225a04ac121156a163c58185d901da06c456c409187f22a72013c2d502ea02740be817f1d86393c162400f801e22d46cc81f5001e22d403388b8801f003c44a88ab091e4814450400f892222aa000c001001e0b7407f80971dce1bb4325904b0eda009c01887ee801f000400785b10b2a0002013c48f0ff9003e376864b0122025411586ed0d96003c01390250eda1ff4247802d0fdd009e04b80bb0b22009c69e80c31d1e2032061c48d0ff9009e01386ec8177205c04bc001012e02545e58ee6801f025c04a80bb0dda) (ReplayFast.packedGroup 6 0x171c00b8395098a034a00bc0030b260214001815f176d00260018d490006009c28c80030b260142001c0170012000c2c8858f00e213fc026803f168e2e645c687eb177a3c2c2f9803b06d614ec5d4403b800616442c9830d00fa01fc5c1803700760514681812916bd00fe02685cb0006164400b803f03de092458880710012163c2c98ba5168e2e645c68b9b0fd62ea429d805b173e02dc871405b89fe000c2c7836317420f9479790170d0a05142f382b5050606f2026c0090006164402681ef038608dc112901900be016c5d28b4716aa2e7c5af83c306f6426c0ab8ba6809b000c5d480031706005c5c681b9168e00f400487eb174a163c01f807109fe164429d836b061a17cc7858201178e14346e18ba0807f000c5a38b8304262e3200bc0030b22163c00b85351751005e27f80090006172c5d48ba5168e144c28780eb17422eac1ba803f009a2d54035824703922e6c00b8295173a2da412c8193022617a40328b9e80d7000c00484ff168e2ea42898ba10a1e2eac5d2804d16aa00fc5c18dfd0b22163c009893702960ecc0048003174a2d1c5d08375000a13fc1cc903317463db417f867f0d1e48d41d2404d80062ea45d280eb007e2e0c01e83750b22171c2c785cb01420934009893702960ecc035804d02460722035c0a70b6e180201fc0030b22163c01f917301e607bc5cf803716aa08940804065a0662e8a01fc05f22e5002601f800900062e0a004c003168e00240018ba100ca01e41c7806a80f301c400480650172000c1cd8b9f007a0dac27f800305f201e41098b8d0a1e2eac1f983590d0e17ec0604079807a0dac27f800301b617cc33e8f0b06b201e41f98b8d0a1e2eaa06dc36b000603069478b728173000c5d3407983724442032c0090b22163c3578003168e001400183771741002603880090b22163c554405d8aa62c72004cb51179a0d8c2e385cb000a0024032805d05120cda038c0030bde2ea2035c003175100fe01f806b000601c41c48ba880e301ac1cd806b0b22163c2be853500e204ac3064071804e000c03c807116d101e60018b5f00060a245d340718b22164c0ae81e480d72d4c0028b5100122f32032c5910b260e0c7aa403f80be000c2c885930b9607bc5889019069e0f44092402780062e6a00cc925063e246a004c37d1781000e03c80190006002401f857900e201ac09f8141027a0a0c16e802709fe16442bd858f0b26172c2be80b921ea320c29d836b01b6019414480c116de2d740ac90a3090e003c0c3814a818300f40608b71172205640c491b4818306e41098203018203a431c8b7880cb2df45c98bb9171203a412a806481b71644852870f03dd02e603c80270b22163c93b4079801200fc2bc806b027a009c2bd85c70b1e164c760852508ba13041688bcc8033002401f857900d604f4013857b0b8e163c2c980191d8201e42924019801201ac09e80270b8e163c2c9801906c601e622e8f0709820b445a74019801215fc01f857900e20a740358141004e16442bd858f0afa43d4641853b00f203d4949801924f901e601f8027001201ac09f8141027a164c5a782891686121c85980db073101c600482d3000501ae01f80090006009c2bc857f05420b9c93c403f804e15f401f851312fe002414c80030b8e0a54178403f801207e4141800305ba163c5db82e7054e0a545dd8b8116da062401f800f00d604cc773861b0de618ac31f8f1d042d00fe2e385cb029a051c5a88feb066d002601f8591001207bc00180270b1e164c03c893715de01845f680711a42048203cc079170901c62c8858f000a14ec05c403f8b2200240f780030b1e164c15a8b85126e00fc0308bed08ea2ed2004c003004e164c12d800900e202142be860d02be3fda038c0090006096c84c859300e20374394812080e30024038800304b6426401385c70b1e15f43878cdf056a003c5a482f116ea3fcc0a68b6a801301c4001825b2132009c2c8858f0a762edc15a80df0e1e04ec941842b179221b407083650012172c38b40e1800a15ec2bc80e10a49037e00280270af615e407640718006426401385910af615e42c78071000a14ec06f870f01db0d9c2928b4d1e6203867e3894881bf164c941812080e3000c01385c70b1e15f41b1807119be0ad46c082f080e3000c12d8061213216442c785930e5201c415a88ad176901c6001825b01c2052c84c80df039201c2070c0270b2215ec2bf858f250a3bbc388854f021e1bf206fc003004e15ec2bc857d19be03b203cc5910b1e15f45c5853b0c1a05748a64009800a16442c9886f0ff60592001c079000600247b885cb0d263b6c013857d24fa3fd47a4863101be35f48c3407980063dc4013858f0b2215ec2e385cb00f207242af871080133b6c2c782b10b2207bc5c288fb01060b6c1658bac80070a0c01385910b1e004c7fa82651e923e6411280e10012000c0028b5317022f244a48bb70a360ae4148829517a205145dd8b6d07d20964085400389fe163c2c9857d06d60d8c92882b91f2e2d5c5ba8bb317620f94390800306b62ebc5b5867f027e17fc2438f9d16c100262c78591050613fc2c9857d01be0dac1b1925105723e5c00482032142050c5da40df8b1e164400982250b26001429d8bb717922d6c5a882b906f6268c0a28bc103ee0f9c36d40db8af615e40888528804f)) (q (ReplayFast.packedGroup 6 0x10401f89ff04de002c0258ccb1401015e0118041007e27fc13782dd0016013419f89e5047a458c068852b00962802026c023007e27fc0268a01001614ac09085d9217a06942df404d808209bc025c5510fa501060118762807f008c02585650daa1ad40208763015e019c877802d007e2792020c003004601044dd800b009615943698e750daa1b2c2ec81b113ca1d8c2658b1923ee01fc500404b8046220a020c02302c500fe18f89f08047002c01f80570096008a01fc00b004600fc8b1804a807f002c01f88e900820d542048047809a43a2020c03f11d207840238a4c807f008c7658121007e015c005403f808201b400580910241008e02d84a70242008c03c808d00b5008e01f80410046016c005806d0a56327c24a8a34807f016c0bd803e8047016c01f817b00f2016c2538023011a0482011c0790082016c0d4802314a1016e005805b008201bc0368a4d0123176469b8a51012a1b4c73a8fd51f1501be048800b012e026c2ec806f0f95026e0db8b20812f00fc13482cb06e2016c04b880b1645025e00585d91a6e24a2048c12100b6024204ad04914a1024600585d900820b74838405b80b600fc0f384dd044a0b7404881ef04be0abc6b34091801600fc0f384dd044a01e416e85a523ca07bc12f92b31ae619a4172815906aa464c60b405b807e079c8d88a4d04de249c640804d043619a40b6403f807e026c02d406d8082293a02dc0af007f01b401f899b00f20b7402d899d128e07bc462825f03be199c07d8d73022a451202dc06d007e266c0058079100a001407e88c4807f01b403c80910082025c001800500161764016809508e639f401f805a812f01e4048804100162014049802d012e045c55581e103be28ba049c0b70a96387c20d83a68123002c16e907280db002c03685d9217a002c03685d900f21374020895901222634037911e8123002c2ec89451a6e335a036c07909ba010404d8959133201b4046c1fd19d101e603c884b115202340f381f51122125c5538896811b22a4020880b10e101fe402800480f322a4112807911220acc03388a480f3212c1d9802d1122125c44b406d92b2263442580931331010616e800b0b4a0104036916300f2059c002807f1096097c4628077011a26342398497187202cc4c1408d80161d842ec8d37031e3fe203fc06d00f21e54005407980da01044cd8079005a2b0203cc00b0bb200ea036c04100da026c005807900fb0054002407993320b7403c8089109501e64cc800b05563b2c374825f053e3792036c0410136266a020c0410659017e00a800a8083002c8b185d9094e169402f8167000a01b42958079008224ac82486d50da61b2c73a826f1f42421c55680e3160d01060ec8077043218ec320863f1db21b74336828124c2069c08b804080f3031c45381d90aaa41240f186d5022a192c915406d9012002a02fc00b22c6129c11285a505ba229412f806d000a02348f2892903de155402f81d91ae605540f1406d8016458c45285d9044a0dac64b892903de318a005c00b00f23b9c37686f30dea3b6431f85ed0cde01fc03e82b3016207542ca80a5152a1d8c3fc8aeb125a0b949138f4f05be0a049198219031209542ab806c80fb01e403e80790b2a024477386f30bda1bb436580b901821b944f240c181221d8a05cc0790b2a024403f8ee70dda1b2c35a87a70ec5024603c80a5012101fe03f80b880833b64325822f0502010424c40b980f248d403c800b01fe3b9c37a866f0dda192c54a899f05be08a4137906080ff02e403c92351c36267a02dc911092e2472005c00b00f248d4496400b80f201fc2ca800b000a016c91a876303c209fc840811506364164575400b80f201fc005805b9dce1bb435a84dd128e42d402d81aa801701e403f80611dce1bb436584dd16f6416c8be821b044205dc0ba92a104221d8c5758497005a002a052c553246601e203fc0b900fe01e477386ed1db2029405780a7246a151c496899f0162488c0978a5281732c2c03c40a58a920294053c0031d1d029603c82b3014a48d457540a580f2125491a8b22810b12544f2407f80f201f691a8b2880f301e4224807d005a268203ec07f14aa021403c8449140a01f45958aed230642dc32c81690d7202946738004814b0c6c7e7407f800601e42248af300fa01fc7478a430a9901fe03e807f0025021603c8ecb089101f603e807f80f200b4224407d80f2200c5978553010a01f40508a97014a01fc0b440a185a6028203ec085165e29542ce87ed0e023b6403e89a0810b02bc03c82c9010a02842248d5d252d028605792970bba1efc137905b22fa4a7c5398bd502ee05cc52e4085859201e48f8844904de0b045f78b2f0aa602143e98168810b16a4592829c80ff32bc2244079800601e459582b30a8e02bc7478a97165e154c4d083b30aca2814183892e80fb3aec502407980fa1b5403c80b703e901e603f80790b920f6c597407f8812344c597407d940a01344974079800606c47d08b2a80e31034002406f8ca639d47ea8d7e80d70c74002406589ba01ba02fc5310046023202dc99f242e2ca2026c1e1096900fe0f085708077000c73e4027850e134c26a83450269005e03381f4801323fc47882cb0b3a23fc08287d88007000c2c98085002e002400185790afa231c001802702c2040a00bc0090006) (ReplayFast.packedGroup 6 0x1bb4365828305ba009401984cb0b2a154c77292a10fda3ec40cb81bf0bca12240054033804a06d44654025804a3b9c37692b31105009677386eb1cea1bcc2f6915d0936158c2048065208a021a00ccb9700661efc01c8025003600640679099187e0fe4210803680730094019801b00321efc0679099208a108420c80378f660ad2019c02521321cec5df84a30329009600d8019004a00dc05690990bba0ad401987bf23de1eca019c033004900de06780338482029a012c02d003600fc00c85dd0006052c1a3817f1ce6003c29d802510f201f476f40198bba05c47658019172e00fc01980250022052c2d7823f009d00ce5cb80191d9600fc1a385dd02e20514253822505ba14ec6a880bd014e18a42ff80330306322c07280a3008600e46c8818518a500ce1208df280332e5c0198c3f0812348420c84211d9605c400c803702962c447a69099014e02743f2401983aa052c02c893103c2006201bc05923fe27e2019c5dd1a42209461f836b1d960514253822505ba01fc05e862b0d0217dc03780730de2120c22580a7172e00dc01e804d14520d3c0198b11041231d41209256809b0dac0a282dd00ea03bc1c484ff010236340268c86810348bc6bc8d8f009a3222037c145094e0b7403f80bd0c561a045df873b104a30fc2108d2106d61774040806f00ea2e5c077838909fe312c91783ad189902061b585dd1d123a14514838318b6317c91784ff041e157405d407f8e7630fc21085dd094e0b7403f80811d1228a460a408180de304203fc5dd06d6051411286f1014e01fc63582411a6901fe112836b028a1bc45148c71048234ea03ac2251aa2314c3788483191600f40268d9080df05147dc808102be3a6c6698d0f1aa22f9c7a180bc80b3002c0378a9f23da17742478b171ff2131402c807480df002c03782dd002501f62ee8a33009d01be016806e80f31244005407589222be2037c48f162d01b62a4826f03d2088491f905b153101a6086801b0a75017e0b0869e80b70ba41cc80048007000c58740598006175202bc0030a2101460018806809f000c2e6404d8006090a025c003215e07b429c81c50e65008e0168ecb000a008c3b180c508fa11a2011c02301fe0754025811500d1012e79c82808047004405880230192324477e8c0e80470044090800301fe02c42a38e8e802303fc00880228083123c00540238016123c0308a36802300440118061000a010423e819b10e60454663404180462fac030923514c1004676580410096008c2d680050a7600440308ee70dda192c2ca81ef028a01343cc895d0106291447691af0c1e306c694847100ea094c2ab8343092604b2026c003198e04540c181211d1e0f4c61f404b80822bba024c48d0015010602080610b5a01240a5804b056a2224045802d000a0d1c2118eae80973b2c0208120809301040248a4b0241012602080610b5a222429d8190808300fc0118ee70dda3b640249235022a01840208a608093000c01f85dd0306090c0a54041994e44d201fc5dd0075008e77386eb1cea008c08c8bbf09361f5c3b14023800a11dc20880490ec500466a485ad0022146415a400b8096013c02082af004642540054023807e0014025802300160134549804f10fa014454784790822155402b88f71ce639e202bc5bb064e274a026c03f000a008c025804f10fa014454784790016013469b8d1f0b92486404588f700ee0672028c00b009e012c0209072809f012c011800b009a010450f804f151e17648b783551a6e126c204859d14062a4a027c04b0046002c765849302f90136001803f000a012c0118a9100160134206841114f22a3c2ec81b0809b012c0118a91001600fc002804f02fa0c74026404f8096008c00580cb1ff240f44e58967062a0662025c01b00150106005801b00960104090404b809601060118041007e272c3d58ff9005a40f418a8967022a35546228a908097002c2ec802311ee00fc002804b10fa01dc0208a9302fa11cc2aa8c970aba319a025c0030046002c8b18a8f0556010454985a5007e0014208804b1d9604f40be846b033e1554716849b017e38ca025c6e900150106011800b00822a4429590510006002c011804b02fa0104548803f000a23dc268852b1396169443e8077022e01445f8810720d6121c0ad404b8046002c0208a910a56169464f91e514f5010601f802313961eac002800b00822a3c8b1887d11ee078479e811d02f9010601188f7007e008c4e5800503c228f454a403f8006008c005801b0f56017c548803f11ee0104549852f100a0d8c3be9051151e272c02c817d10fa045c0f0846f19c641ac6cb40418016008c00d805f152200fc47b8c2d12ce03c4020403f807e012c005801b0046017c54880671529012e005801b0046017c548804b151e29e4207803f019605f418f804d92ea2a52025c00b0036008c01f80cb02fa017c548880501262a4c53c831f01cd01067cf8093024100fe005801b0046017c5488967007e2a4c61688f6807f201467681208047012c0028023001600fc4ff804113760b74165804d1d9627c48988a01199614ac08c841108d6013c731404d80820b740059073004600fc4ff8119009a27c47fc833f0109013601191a28097008c01f805f13fd010601f8023001627fc03e80230082046402b804d23f6022406240418046))) (q (q (ReplayFast.packedGroup 6 0x1dac0004055a2de0002028c2ab0001013e2dd8000809b1764000404b801a05e2022c00d138d00f60068a7c807300344e84035801a2342019c00d139d00c600688fc805f14ac000402d8a5e0002015c00d136900a6006825e804f14c40004025801a2502009c0050026048200ac01500010086023801d0daa4acc46189230aa6019c004890e803b344c491401b831a004408c401390120002008c3550001003e0008d53000d003600d80008013132c00485631f6a1b541dd875480130f043e34007800a0482000c011000200140058547001d00160038011005a02bc00380011ff213b40068ecb00120ad4002400d801233b4003802b1c3214d400380091d96004a003d03d000e168c004800d1d9606cc7fc80350012168c76581b3001a001c00d843309c6492c00e82af01861ba42e48537213a15dc02b401d80123b2c2ec80c2801b3b2c2d1801b001206cc7fc8385055e1ba2003c0071d9625142d18009086621fa003cecb0b46002469b852b09a204242e4903d21fa13d427b8029000d00267fc800d004200244a2852b15960072010c009001a16ac01884330b7a17245bb908b1ff2492c0148709031d007684c865c801b00340938009001a0d14229400da07a047c0068009006210cc00e8efd1ce2012c02a401d80123fe4198838100fa01d2006ce190013004400d8021006202bc81e80111ff216ac2ec91e523b21d145148536800300240208000801300440228081004e476402280af014e0024027888300a200948c84009808a007405780a7001a076400440278b12009a00ec04500ee0044022808100160074248806100ca46c4037826f004e476200ed2050021006633786510039004e15a807a8023011405780190022004a012c04f0596014200ec2e104510066053805a8027002c2488065001a0164248801d03ce123c5538072802317240228018801b00f4022807900da097c01c80330026151c01284d1001a00442bb826f00ba00bc15882bb19510046022803d0072013416482df0cda17b40088564809b011401e825f0072013401782b1195101361608045007a2fbc04c400d9dd20032012c045007a00e403f9131036e0b24012802e807b011403185dd003201e4036402584de0b0484780988003002c022803d004a048405381790922013418380010ac902060108077814e02ba031c045015d01760c08f2b09f5016e0098045805a002c248848f003a011402c801700e5003e248800e808b002c1598491091e00b4039400f891e01ca002c5c5001e00147438c4712da38c2002ce2f0b8a003c71884bf144a001422e8e22800b0dcc002404380ee001201fc473000900de1bf8004804711ac002401d808600b400e807900c50076021803f158a007416481f50032296402c85c9067e388200ec03f00862b1400e8fdb0046011490d8409006e01644a7833f0a8e3afc1758eb300b500de0118045006e0b7c33492b30ec5010e005848f00850006000805c80b3000402c40098002002203dc00100f5003e000800e80ff00040b4407d80022f3a03ac0010fc101ce0008ae280df000451f406d8002262a032c00113dd018e0008afe80c30004540405180022752027c0011389013600089fa808b0004552404380022c7201fc001105100f60008996807300044b74037800226ca019c0010eed00be0008960804b00044924023804a00dc0114025805a008e00081a31676008c5ef807915fd008e00081a316761774053854d003300040fa8fa100b1004600080f8801b151c197809e80030004008800d004a008a006c019004600042d680af01ae0032011c01100460062012c149015d00660008120801b00340008011015e01b41058d30801b000407f80110072023c0904001802200cc0128039001a001400c80ff1dce1bb42539235000211c4016802e800303fc05881d51dce1bcc2f68763000229fc48981491541000677386f50cde1bcc31f8595195a0b942f582cd22da48cc10c83e90686054c000400d8072004400c80ff004a02c42d6854900321a4c0f581e9001a13c4274805118260c4c21c8c48801b01143a3800d0572046c60540398022009405881d5007200f4919854f1bd63b9c37985ed0ad63f2c91a86ed0c96482c57d403d8072009400880b103aa00cc91a85951e9e3f2c0fc8cb7135d00e60128011016207540198039246a001477386f30bda49844c44039800a3b9c37985ed0c7e1bb43259235043215ac3b1837f1e8a08bc08a9228804b3b9c3768ed9002200cc1d992050566002c01292350ec6488c247826d1b5202840c5402580220acc902800b246a123c4ca400180c60002008c011001648d4012848f0079004601c80a10072004401f8019026100fe012923500922cca01ec02d162900e62d68013161600e477386ed1db200fc142803c807f416401c403d8a96045405a828103aa3d2c3cb822102d500e6012800b246a124457b4033804a00cc91a89348067002c248848f246a24649028922804738640114025806600b40124033808200cc03c923515c100de00c812080670e8c012803100663b9c3768ed90d6a009401b831509be15cc09b4037804a00cc90a81d51dce1bcc2f680370f2e00942a5823313da0f7a01bc54b0242029c7a540339dce1bb435a81ab03aa1b2c3b1802509963914877402580ca018477386eb1cea) (ReplayFast.packedGroup 5 0x2c4a00bc0051489003e002804100950036660800f00e900260188009002e003400a802b141d003600281210026003401780230036014406280431106009a00dc017002600340178024801b0024006802d0036102401987cc8037001400d402d800a04840088009001a102401680c5006701444df82cb01aa1d8a016c0130046013c03a8029007601a2013c02700b23c1c63340279c12356461c40178092005c08c4023800a00cc0288013005a00bc013803513ee00940118118806b005c0034033800a00b4009802f004e03144f9803f002e27da016c005002600244fa803300a2031401f802d0272283a019c009137e058c0064025801a01ec02f921a802f166c2aa90490da6015473a90428013010444180050ec6005c00489e2801b0034012802b805a004a012c035007200ac012800d002a30b4019400d800a00ac01b8033006a004c01780390052012c82486d70da618f473a8f8b0936011410b800d00a2031401f8077232602a2022c037006600d4009802f0072412436b863d008a1ac4109897b0ec5011601a80370066004c0178219042a010c0068051018900de0028035009601ac015805d09ca1ad436a86bd0c8213740f780291ae6086401b856a805700d41128045002600bc01c859b0aaa1d8c26785650daa1b5c36985ed0d961ac473a919d231233846a685d100560d4c0cb849b037e439421786a8808b0014019804b0ec601140358cce808b1d8c01980050096004c027802d0aa600e42b286d50d6a15a401d80448063001405580198026013c0298fa1000a006401880570082248202bc00500824552029c041000a0332018c013009e00c40298041217a01ca029c2b3000a010403389208063004c016802700a6015c0184067800a019c4914057800a015c09040318082001448789210012248a00cc019006246c400c80310596167403e88dd231a1d8a03ec0190062004c01781b711bd00c601a8005003204848c080110cb210242f68d13006100660208018803b00741408443088e35cc7b98df0803b001409086590bda017c2b54019800a048403e8013009e012c47388c304de006436e8a67003901f60028013009e01f401d807f0082243a03fc005092e24844918553001101f6002805b024100f624b803c80f72704165803880cb0014090806501b200140908065148d01de01a8075808630e2039c005121e2484038802080bf1024008400f80be003a028c051001d01be002804a809b0014026404f809e003a036c011000d0136026812080034474000400d801a05ba032cccb0001018e0068ff480c32424000405d801a22fa02dc79500010166006920280af)) (q (ReplayFast.packedGroup 3 0x2005c003002600bc01a800b001a003c1598892801f00d40018013005e002c24b8026801b00d40048019004e004c014885103b20072005c003001200640218007002600bc01a800b00c20034014802303b2305c00f8000801b000c009802f006a0acc03c802c8017002400c8117007e002c014800c8017001c02d80038082001c0108013001200640078055093644cc00b8051004a018402180510022002c03184910006305c0188033006d00860048019008e10240364005800a008201bc00517d9000e0268005000500ce026803a8063001456e402d800a2b7a013c00511390096002889a804700144c9401b800a) (ReplayFast.packedGroup 2 0x200ac01a80070082000c00d800900be0012001c015000300040018013005e00d4005803d00dd002e001800700b6002c165800c801700040058051000600d4032400d8006004c017803500020024005805100320b7c90d866900e23b6451d9223130d000600180070a8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28058 : (runProg 6 (evenMask 217) (s28058,get4 s28058 0) p28058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h87 h90 h93 h107 h108 h109 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28058 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4643 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R (R Z5392 u90 90) u109 109),Z940,Z940⟩,⟨(R u71 Z2019 71),Z6757,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3375,(R (R Z7723 u24 24) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z182,Z4833,Z182,Z182⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5606,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2264 u43 43),(R Z6992 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3645⟩,⟨⟨(R u1 Z398 1),(R Z5127 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),(R Z5761 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z7247 u24 24),Z2632,Z2632⟩,Z3882⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z5258,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R Z1844 u52 52),(R (R Z6342 u52 52) u80 80),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2955 121),(R (R Z7527 u28 28) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4289 u90 90)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4703,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1054 93),Z5437,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2074,Z6810,Z2074,Z2074⟩,⟨Z3430,(R (R Z7750 u28 28) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z247,Z4866,Z247,Z247⟩,⟨Z1391,(R Z5643 u117 117),Z1391,Z1391⟩,⟨(R u107 Z2432 107),(R Z7075 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3725⟩,⟨⟨(R u78 Z477 78),(R Z5151 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1734,(R Z5818 u109 109),Z1734,Z1734⟩,⟨Z2661,(R (R Z7393 u52 52) u108 108),Z2661,Z2661⟩,Z4022⟩,⟨⟨(R u71 Z749 71),(R Z5290 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1879,(R Z6506 u24 24),Z1879,Z1879⟩,⟨(R u121 Z3046 121),(R Z7579 u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4768 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,(R Z5465 u109 109),Z1118,Z1118⟩,⟨(R u46 Z2147 46),(R Z6841 u28 28),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3515,(R (R Z7792 u52 52) u108 108),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z306 7),(R Z5061 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5680 u109 109),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z7124 u24 24) u108 108),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3786⟩,⟨⟨(R u107 Z538 107),(R Z5195 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1756,(R Z5864 u117 117),Z1756,Z1756⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z7449 u28 28) u80 80) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4165 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5322 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u46 Z1935 46),(R Z6622 u52 52),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z3120 u108 108),Z7613,(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4488⟩⟩,⟨⟨⟨Z88,(R Z4792 u90 90),Z88,Z88⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5495 u117 117),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6874 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3579,(R Z7843 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z334,(R (R (R Z5084 u84 84) u90 90) u117 117),Z334,Z334⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5713 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7167 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3835⟩,⟨⟨Z586,Z5220,Z586,Z586⟩,⟨(R u107 Z1796 107),(R Z6130 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7491 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R Z4224 u109 109)⟩,⟨⟨Z879,(R Z5361 u90 90),Z879,Z879⟩,⟨Z1977,Z6734,Z1977,Z1977⟩,⟨Z3319,(R (R Z7690 u24 24) u28 28),Z3319,Z3319⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4655,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5398 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2030,(R Z6780 u80 80),Z2030,Z2030⟩,⟨Z3384,(R (R Z7729 u24 24) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z190 u84 84),Z4843,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1364 u28 28),Z5612,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2306,Z7010,Z2306,Z2306⟩,Z3656⟩,⟨⟨(R u65 Z422 65),(R Z5133 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1698 65),(R Z5766 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2638 u52 52),(R (R Z7255 u28 28) u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3895⟩,⟨⟨(R u7 Z713 7),(R Z5264 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1850,(R Z6386 u108 108),Z1850,Z1850⟩,⟨(R u121 Z2962 121),(R Z7535 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4297 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4716 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5446 u109 109),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R Z2080 u120 120),(R Z6818 u24 24),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3470,(R (R Z7757 u28 28) u52 52),Z3470,Z3470⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4879 u109 109) u117 117),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1427,(R Z5655 u109 109),Z1427,Z1427⟩,⟨(R u46 Z2455 46),(R (R Z7080 u52 52) u80 80),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3749⟩,⟨⟨(R Z490 u90 90),(R (R Z5166 u84 84) u109 109),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1740,(R (R Z5824 u109 109) u117 117),Z1740,Z1740⟩,⟨Z2665,(R (R Z7409 u52 52) u80 80),Z2665,Z2665⟩,(R Z4034 u117 117)⟩,⟨⟨Z777,Z5296,Z777,Z777⟩,⟨(R Z1919 u109 109),(R (R Z6526 u24 24) u52 52),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z3059 121),(R (R Z7584 u24 24) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4432⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),(R Z5469 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2160 u58 58),(R Z6852 u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3527,(R Z7808 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z316 7),(R Z5067 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1553,Z5687,Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R (R Z7135 u28 28) u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3801⟩,⟨⟨Z548,(R Z5201 u90 90),Z548,Z548⟩,⟨Z1760,(R Z5990 u28 28),Z1760,Z1760⟩,⟨(R u126 Z2816 126),(R Z7461 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4181 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5342 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,(R Z6682 u52 52),Z1951,Z1951⟩,⟨(R u126 Z3201 126),(R Z7625 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4495⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4797 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1239 57),Z5587,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2241 107),(R Z6883 u52 52),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3615,(R Z7848 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5094 u84 84) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1639,(R Z5727 u109 109),Z1639,Z1639⟩,⟨Z2590,(R (R Z7192 u28 28) u80 80),Z2590,Z2590⟩,Z3854⟩,⟨⟨(R Z596 u108 108),Z5240,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1814,(R Z6190 u24 24),Z1814,Z1814⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R Z7513 u24 24),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩,Z4231⟩,⟨⟨Z897,(R Z5367 u90 90),Z897,Z897⟩,⟨(R u7 Z1987 7),Z6741,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3328,(R (R Z7696 u24 24) u28 28),Z3328,Z3328⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4666,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u87 87),(R (R Z5404 u90 90) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u56 Z2047 56),(R Z6785 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3413,(R Z7736 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4851 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1372,(R Z5626 u109 109),Z1372,Z1372⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z7032 u52 52) u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3665⟩,⟨⟨(R u65 Z431 65),(R (R Z5140 u84 84) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1704 65),Z5772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,Z7273,Z2647,Z2647⟩,Z3984⟩,⟨⟨(R u7 Z720 7),Z5271,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1857,Z6414,Z1857,Z1857⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7544 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4757 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,Z5452,Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z6830 u24 24),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3498,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z290 78),Z4887,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5659 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2463,(R Z7096 u24 24),Z2463,Z2463⟩,Z3763⟩,⟨⟨(R Z517 u43 43),(R Z5172 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1746,Z5838,Z1746,Z1746⟩,⟨Z2706,(R (R Z7419 u80 80) u108 108),Z2706,Z2706⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R Z781 u14 14),Z5305,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6542 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7589 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4779,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R Z5483 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2187 u110 110),(R Z6859 u108 108),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3534,(R (R Z7813 u52 52) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5075 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1574 u29 29),Z5696,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2535 121),(R Z7148 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3823⟩,⟨⟨Z555,(R Z5206 u90 90),Z555,Z555⟩,⟨Z1764,(R Z6022 u52 52),Z1764,Z1764⟩,⟨(R u56 Z2826 56),(R (R Z7466 u52 52) u80 80),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4192 u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5347 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1963,(R Z6710 u52 52),Z1963,Z1963⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7641 u24 24) u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4515⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4805 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),Z5592,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,(R (R Z6944 u52 52) u80 80),Z2256,Z2256⟩,Z3620⟩,⟨⟨(R u71 Z363 71),(R Z5100 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5734 u117 117),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2602,(R Z7204 u24 24),Z2602,Z2602⟩,Z3861⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z5247,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1822,(R Z6298 u80 80),Z1822,Z1822⟩,⟨(R u57 Z2945 57),(R Z7517 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4245⟩,⟨⟨(R Z913 u84 84),(R (R Z5374 u90 90) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1995 7),(R Z6746 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3341,(R (R Z7708 u24 24) u108 108),Z3341,Z3341⟩,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R (R Z5413 u90 90) u117 117),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z2061,(R Z6802 u108 108),Z2061,Z2061⟩,⟨Z3424,(R Z7743 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4861,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1384,Z5632,Z1384,Z1384⟩,⟨(R u46 (R Z2370 u14 14) 46),Z7040,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,Z3692⟩,⟨⟨(R Z462 u14 14),(R (R Z5144 u84 84) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1723,(R Z5779 u117 117),Z1723,Z1723⟩,⟨Z2655,(R Z7322 u28 28),Z2655,Z2655⟩,Z4004⟩,⟨⟨(R u71 Z742 71),(R Z5285 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1866 u108 108),(R Z6450 u24 24),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z3022 57),(R Z7563 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4345⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4762 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1109,Z5458,Z1109,Z1109⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6835 u24 24) u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3505,Z7769,Z3505,Z3505⟩⟩,⟨⟨Z296,(R Z4899 u117 117),Z296,Z296⟩,⟨(R (R Z1446 u84 84) u90 90),Z5666,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2472,Z7112,Z2472,Z2472⟩,Z3780⟩,⟨⟨(R u107 Z523 107),(R (R Z5183 u84 84) u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1752,Z5845,Z1752,Z1752⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R (R Z7440 u24 24) u80 80) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4148 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5317 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,(R Z6586 u108 108),Z1928,Z1928⟩,⟨Z3106,(R (R Z7593 u28 28) u108 108),Z3106,Z3106⟩,Z4473⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4787 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),Z5489,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2230 107),(R Z6865 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3568,(R (R Z7828 u52 52) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 Z1591 93),(R Z5709 u109 109),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2548 121),(R Z7156 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3829⟩,⟨⟨Z564,(R Z5214 u109 109),Z564,Z564⟩,⟨Z1788,(R Z6086 u108 108),Z1788,Z1788⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z7481 u52 52) u80 80),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,Z4206⟩,⟨⟨Z875,(R Z5353 u90 90),Z875,Z875⟩,⟨(R Z1972 u110 110),Z6725,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3302 126),(R Z7671 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4528⟩⟩,⟨⟨⟨Z162,Z4827,Z162,Z162⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5600 u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2260,Z6976,Z2260,Z2260⟩,Z3637⟩,⟨⟨(R u71 Z370 71),(R Z5120 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1663 1),Z5741,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R Z7240 u24 24),Z2610,Z2610⟩,Z3868⟩,⟨⟨(R u78 Z683 78),Z5252,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1829,(R Z6322 u80 80),Z1829,Z1829⟩,⟨(R u121 Z2949 121),(R Z7522 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4254 u90 90)⟩,⟨⟨Z917,(R (R Z5378 u90 90) u117 117),Z917,Z917⟩,⟨(R u71 Z2012 71),(R Z6753 u24 24),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3355,(R Z7715 u24 24),Z3355,Z3355⟩,(R (R Z4633 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4644 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R (R (R Z5393 u90 90) u109 109) u117 117),Z941,Z941⟩,⟨(R u71 Z2021 71),Z6759,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3376,(R (R Z7725 u24 24) u52 52),Z3376,Z3376⟩⟩,⟨⟨Z185,(R Z4834 u117 117),Z185,Z185⟩,⟨Z1341,(R Z5609 u109 109),Z1341,Z1341⟩,⟨(R u46 Z2296 46),(R (R Z6997 u28 28) u108 108),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3647⟩,⟨⟨(R u65 Z415 65),(R Z5128 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1692 65),(R Z5762 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),(R Z7250 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3883⟩,⟨⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R Z5260 u109 109),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨Z1845,(R Z6358 u24 24),Z1845,Z1845⟩,⟨(R u121 Z2956 121),(R (R Z7529 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4704,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5439 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2077 u120 120),Z6811,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3441,(R (R Z7752 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨(R Z268 u14 14),(R Z4876 u109 109),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1392,Z5645,Z1392,Z1392⟩,⟨(R u107 Z2434 107),(R Z7077 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3727⟩,⟨⟨(R u78 Z479 78),(R (R Z5153 u84 84) u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1735,(R (R Z5819 u109 109) u117 117),Z1735,Z1735⟩,⟨Z2662,(R (R Z7400 u24 24) u80 80),Z2662,Z2662⟩,Z4024⟩,⟨⟨(R u71 Z751 71),Z5292,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,(R Z6510 u24 24),Z1893,Z1893⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7580 u24 24),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4769,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1121,Z5466,Z1121,Z1121⟩,⟨(R u46 Z2149 46),(R Z6843 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3517,(R Z7796 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z308 7),(R Z5063 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5681 u109 109),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z7126 u24 24) u52 52),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3787⟩,⟨⟨Z540,(R Z5196 u90 90),Z540,Z540⟩,⟨Z1757,Z5958,Z1757,Z1757⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R (R Z7451 u28 28) u52 52) u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5323 u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R Z6638 u108 108),Z1937,Z1937⟩,⟨(R Z3121 u108 108),(R Z7614 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4490⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4793 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5499 u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6876 u52 52),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3609,(R (R Z7844 u52 52) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5086 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z5715,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7168 u52 52) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3837⟩,⟨⟨(R Z593 u80 80),Z5235,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u107 Z1799 107),Z6138,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7497 u108 108),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,Z4226⟩,⟨⟨Z880,(R Z5363 u90 90),Z880,Z880⟩,⟨(R u7 Z1981 7),Z6735,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3322,(R (R Z7692 u24 24) u28 28),Z3322,Z3322⟩,(R Z4559 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4658 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5399 u90 90) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2041,(R (R Z6782 u24 24) u80 80),Z2041,Z2041⟩,⟨Z3385,(R (R Z7732 u24 24) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z191 u84 84),Z4844,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1365 u28 28),(R Z5613 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,(R Z7014 u52 52),Z2310,Z2310⟩,Z3658⟩,⟨⟨(R u65 Z424 65),(R (R Z5134 u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1700 65),Z5768,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,(R Z7261 u108 108),Z2642,Z2642⟩,(R Z3978 u84 84)⟩,⟨⟨(R u7 Z714 7),Z5266,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1851,(R Z6394 u52 52),Z1851,Z1851⟩,⟨(R u121 Z2963 121),(R Z7537 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4298 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4751 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5447,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R Z2081 u120 120),Z6823,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3471,(R Z7758 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z284 78),(R Z4881 u109 109),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1430,Z5656,Z1430,Z1430⟩,⟨(R u46 Z2456 46),(R Z7084 u24 24),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3752⟩,⟨⟨Z493,(R (R Z5167 u84 84) u109 109),Z493,Z493⟩,⟨Z1741,(R Z5826 u109 109),Z1741,Z1741⟩,⟨Z2694,(R (R Z7412 u24 24) u80 80),Z2694,Z2694⟩,(R Z4036 u117 117)⟩,⟨⟨Z778,(R Z5299 u117 117),Z778,Z778⟩,⟨(R Z1920 u117 117),(R Z6530 u24 24),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7586 u24 24) u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4440 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4776 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u94 94),Z5471,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2171,Z6856,Z2171,Z2171⟩,⟨Z3528,Z7809,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5069 u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u63 Z1560 63),(R Z5689 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2512 57),(R Z7141 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3803⟩,⟨⟨Z550,(R Z5202 u90 90),Z550,Z550⟩,⟨Z1761,Z5998,Z1761,Z1761⟩,⟨(R u126 Z2818 126),(R Z7463 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z5344 u90 90) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,(R Z6690 u108 108),Z1954,Z1954⟩,⟨(R u126 Z3204 126),Z7626,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4801,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1244 57),Z5588,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2253,(R Z6938 u80 80),Z2253,Z2253⟩,⟨Z3616,(R (R Z7849 u52 52) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z341 7),(R Z5095 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1641,(R (R Z5728 u109 109) u117 117),Z1641,Z1641⟩,⟨Z2596,(R Z7193 u80 80),Z2596,Z2596⟩,Z3858⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5241,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1818,(R Z6194 u28 28),Z1818,Z1818⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R Z7514 u24 24),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,Z4235⟩,⟨⟨Z909,(R Z5368 u90 90),Z909,Z909⟩,⟨(R u7 Z1990 7),Z6743,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3333,(R (R Z7701 u24 24) u108 108),Z3333,Z3333⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4674,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,(R Z5406 u90 90),Z973,Z973⟩,⟨Z2052,(R (R Z6789 u80 80) u108 108),Z2052,Z2052⟩,⟨Z3415,(R (R Z7737 u28 28) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1373,(R Z5627 u109 109),Z1373,Z1373⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7036 u52 52),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3671⟩,⟨⟨Z436,(R Z5141 u84 84),Z436,Z436⟩,⟨Z1706,Z5774,Z1706,Z1706⟩,⟨Z2649,(R Z7274 u108 108),Z2649,Z2649⟩,(R Z3988 u90 90)⟩,⟨⟨(R u7 Z722 7),Z5272,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1860,(R Z6434 u108 108),Z1860,Z1860⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7548 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4758 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z5454,Z1105,Z1105⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6831 u24 24),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3500,(R (R Z7765 u28 28) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z291 78),(R Z4890 u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1443 u90 90),Z5661,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u46 Z2465 46),(R Z7097 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3775⟩,⟨⟨(R Z518 u43 43),(R (R Z5174 u84 84) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1749,(R Z5839 u117 117),Z1749,Z1749⟩,⟨(R Z2713 u120 120),(R Z7428 u80 80),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4130 u84 84)⟩,⟨⟨Z783,(R Z5308 u117 117),Z783,Z783⟩,⟨Z1924,(R Z6550 u28 28),Z1924,Z1924⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7590 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4780 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R (R Z5484 u109 109) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6861 u52 52),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3563,(R Z7821 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5076 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1580 93),(R Z5698 u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2541 121),(R Z7150 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3826⟩,⟨⟨Z557,Z5210,Z557,Z557⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7469 u80 80),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z4194⟩,⟨⟨Z859,(R (R Z5348 u90 90) u117 117),Z859,Z859⟩,⟨Z1966,(R Z6720 u24 24),Z1966,Z1966⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7648 u28 28) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4522 u109 109)⟩⟩,⟨⟨⟨Z141,Z4807,Z141,Z141⟩,⟨(R u121 Z1277 121),Z5593,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2257,(R Z6948 u24 24),Z2257,Z2257⟩,Z3632⟩,⟨⟨(R u71 Z364 71),(R Z5115 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5736,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2605,(R Z7211 u108 108),Z2605,Z2605⟩,Z3862⟩,⟨⟨(R Z621 u14 14),Z5248,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1823,(R (R Z6306 u24 24) u80 80),Z1823,Z1823⟩,⟨(R u57 Z2946 57),(R (R Z7518 u24 24) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4246⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5375 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z6749 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3351,(R (R Z7710 u24 24) u52 52),Z3351,Z3351⟩,(R Z4622 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4695 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5431,Z1023,Z1023⟩,⟨Z2067,(R Z6804 u52 52),Z2067,Z2067⟩,⟨Z3425,(R (R Z7744 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4862,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1388,Z5638,Z1388,Z1388⟩,⟨Z2401,(R Z7042 u24 24),Z2401,Z2401⟩,Z3696⟩,⟨⟨(R u78 Z467 78),(R Z5146 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1724,Z5781,Z1724,Z1724⟩,⟨Z2658,Z7337,Z2658,Z2658⟩,Z4006⟩,⟨⟨(R u71 Z745 71),(R Z5286 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1868 u108 108),(R (R Z6494 u24 24) u28 28),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7566 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4763 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1112,Z5459,Z1112,Z1112⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6837 u24 24) u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3509,Z7777,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z5057 u84 84) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u93 Z1485 93),Z5667,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2488,(R Z7120 u24 24),Z2488,Z2488⟩,Z3782⟩,⟨⟨(R u107 Z526 107),(R Z5185 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1753,(R Z5848 u117 117),Z1753,Z1753⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R (R Z7442 u24 24) u52 52) u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5319 u90 90) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u46 Z1929 46),(R Z6594 u52 52),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3115,(R Z7594 u28 28),Z3115,Z3115⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4788 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1222,(R Z5490 u117 117),Z1222,Z1222⟩,⟨(R u107 Z2232 107),(R Z6867 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3570,(R Z7832 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5081 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5710,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2556 u117 117),(R Z7163 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3830⟩,⟨⟨Z574,Z5215,Z574,Z574⟩,⟨(R Z1790 u43 43),(R Z6094 u52 52),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u63 Z2836 63),(R (R (R Z7484 u52 52) u80 80) u108 108),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4208⟩,⟨⟨Z876,(R (R Z5355 u90 90) u109 109),Z876,Z876⟩,⟨(R Z1974 u110 110),(R Z6727 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3303 126),(R Z7674 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4531⟩⟩,⟨⟨⟨Z163,Z4828,Z163,Z163⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5601,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2261,(R (R Z6982 u24 24) u28 28),Z2261,Z2261⟩,Z3641⟩,⟨⟨(R u1 Z389 1),(R Z5121 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1666 1),(R Z5743 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R Z7241 u24 24),Z2611,Z2611⟩,Z3875⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z5253,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1831,(R Z6330 u80 80),Z1831,Z1831⟩,⟨(R u121 Z2951 121),(R Z7523 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4266 u90 90)⟩,⟨⟨Z926,(R Z5380 u90 90),Z926,Z926⟩,⟨(R u71 Z2013 71),(R Z6754 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3359,(R (R Z7716 u24 24) u52 52),Z3359,Z3359⟩,(R (R Z4634 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4650,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R (R Z5395 u90 90) u109 109),Z943,Z943⟩,⟨(R u71 Z2022 71),(R Z6760 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3380,(R (R Z7727 u24 24) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z188 u84 84),Z4839,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1358,Z5610,Z1358,Z1358⟩,⟨(R u46 Z2297 46),(R (R Z6999 u28 28) u52 52),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3649⟩,⟨⟨(R u65 Z418 65),(R (R Z5130 u84 84) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),(R Z5763 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),(R Z7252 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3884⟩,⟨⟨(R u7 Z707 7),Z5261,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1847,(R Z6362 u28 28),Z1847,Z1847⟩,⟨(R u121 Z2957 121),Z7532,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4714 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z5443,Z1076,Z1076⟩,⟨Z2078,(R Z6814 u108 108),Z2078,Z2078⟩,⟨Z3443,(R Z7753 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z269 u14 14),(R Z4877 u109 109),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1393,(R Z5648 u117 117),Z1393,Z1393⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z7078 u80 80) u108 108),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3729⟩,⟨⟨Z481,(R Z5155 u84 84),Z481,Z481⟩,⟨Z1736,(R Z5821 u109 109),Z1736,Z1736⟩,⟨Z2663,(R Z7404 u80 80),Z2663,Z2663⟩,Z4026⟩,⟨⟨Z764,Z5293,Z764,Z764⟩,⟨Z1894,(R Z6514 u24 24),Z1894,Z1894⟩,⟨(R u121 Z3048 121),(R Z7581 u24 24),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4772,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1123 u94 94),Z5467,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2151,(R (R Z6844 u28 28) u108 108),Z2151,Z2151⟩,⟨Z3519,Z7798,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z5065 u84 84) u109 109),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5683 u109 109) u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z7128 u28 28),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,Z3789⟩,⟨⟨Z546,(R Z5198 u90 90),Z546,Z546⟩,⟨Z1758,(R Z5970 u80 80),Z1758,Z1758⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7454 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5325 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u46 Z1939 46),(R Z6646 u52 52),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z3123 u108 108),(R Z7621 u52 52),(R Z3123 u108 108),(R Z3123 u108 108)⟩,Z4492⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4794 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5501,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z6879 u52 52) u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3610,(R Z7846 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z336 7),(R Z5090 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5725 u109 109),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7172 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3839⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z5237,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u107 Z1805 107),(R Z6162 u52 52),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z7508 u108 108),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,Z4228⟩,⟨⟨Z881,(R (R Z5365 u90 90) u109 109),Z881,Z881⟩,⟨(R u7 Z1984 7),(R Z6737 u24 24),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3323,(R (R (R Z7693 u24 24) u28 28) u108 108),Z3323,Z3323⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4659 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u84 84),(R Z5401 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u56 Z2042 56),(R (R Z6783 u28 28) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3386,(R Z7733 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z192 u84 84),(R Z4845 u117 117),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1368,Z5615,Z1368,Z1368⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7020 u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3661⟩,⟨⟨(R u65 Z427 65),(R Z5136 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1701 65),Z5769,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,(R Z7268 u108 108),Z2645,Z2645⟩,(R Z3980 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5269 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1854,(R Z6406 u24 24),Z1854,Z1854⟩,⟨(R (R u121 Z2964 121) u125 125),Z7539,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4752 u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5448,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2082 u120 120),(R Z6825 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3472,(R (R Z7759 u28 28) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z287 78),Z4883,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1439,Z5657,Z1439,Z1439⟩,⟨Z2459,Z7090,Z2459,Z2459⟩,Z3754⟩,⟨⟨Z514,(R (R (R Z5168 u84 84) u109 109) u117 117),Z514,Z514⟩,⟨Z1743,(R Z5830 u109 109),Z1743,Z1743⟩,⟨Z2695,(R (R Z7413 u28 28) u80 80),Z2695,Z2695⟩,Z4042⟩,⟨⟨(R Z779 u14 14),Z5301,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6534 u28 28),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3071,(R Z7587 u24 24),Z3071,Z3071⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4777,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R Z5481 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6857,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3530,(R Z7810 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z318 71),(R Z5071 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u63 Z1562 63),Z5691,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2516 57),Z7145,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3805⟩,⟨⟨Z551,(R Z5203 u90 90),Z551,Z551⟩,⟨Z1762,Z6002,Z1762,Z1762⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7464 u80 80) u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4183 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5345 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,(R (R Z6694 u52 52) u108 108),Z1957,Z1957⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7629 u108 108),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,Z4506⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4802,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1245 57),(R Z5590 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2254,(R Z6939 u80 80),Z2254,Z2254⟩,⟨Z3617,(R (R Z7851 u52 52) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z343 7),(R Z5096 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1650,(R Z5730 u109 109),Z1650,Z1650⟩,⟨Z2598,(R Z7195 u80 80),Z2598,Z2598⟩,Z3859⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5243 u117 117),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1819,(R Z6226 u52 52),Z1819,Z1819⟩,⟨(R u57 Z2939 57),(R Z7515 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5369 u90 90) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z6744 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3335,(R (R Z7703 u24 24) u52 52),Z3335,Z3335⟩,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R Z5408 u90 90) u117 117),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z2057,(R (R Z6791 u52 52) u80 80),Z2057,Z2057⟩,⟨Z3417,(R (R Z7739 u28 28) u52 52),Z3417,Z3417⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4857,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1375,(R (R Z5628 u109 109) u117 117),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7038 u80 80),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3690⟩,⟨⟨Z440,(R Z5142 u84 84),Z440,Z440⟩,⟨Z1712,(R Z5775 u117 117),Z1712,Z1712⟩,⟨Z2651,(R Z7283 u108 108),Z2651,Z2651⟩,Z3990⟩,⟨⟨(R u7 Z723 7),(R Z5273 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1863,(R Z6442 u52 52),Z1863,Z1863⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7553 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4760 u84 84) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1106,(R Z5456 u109 109),Z1106,Z1106⟩,⟨(R u121 Z2117 121),(R Z6832 u24 24),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3501,(R (R Z7766 u28 28) u52 52),Z3501,Z3501⟩⟩,⟨⟨Z292,Z4892,Z292,Z292⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5664 u109 109),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u46 Z2467 46),Z7102,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3776⟩,⟨⟨(R Z519 u43 43),(R (R Z5179 u84 84) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1750,Z5841,Z1750,Z1750⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7436 u24 24) u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4142 u84 84)⟩,⟨⟨(R Z784 u14 14),(R Z5314 u90 90),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1925,(R (R Z6554 u28 28) u108 108),Z1925,Z1925⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7591 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4469⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4784 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R Z5486 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2226 107),Z6862,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3564,(R Z7823 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5077 u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u93 Z1582 93),Z5700,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2542 121),Z7153,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3827⟩,⟨⟨Z559,Z5211,Z559,Z559⟩,⟨Z1771,(R Z6058 u24 24),Z1771,Z1771⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z7470 u80 80) u108 108),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z4196⟩,⟨⟨Z864,(R Z5350 u90 90),Z864,Z864⟩,⟨Z1969,(R Z6721 u28 28),Z1969,Z1969⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7650 u28 28) u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨Z160,(R Z4809 u117 117),Z160,Z160⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5594 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2258,(R Z6957 u52 52),Z2258,Z2258⟩,Z3633⟩,⟨⟨(R u71 Z366 71),(R Z5117 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5738,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2607,(R Z7216 u24 24),Z2607,Z2607⟩,Z3864⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z5250 u109 109),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1825,(R (R Z6310 u28 28) u80 80),Z1825,Z1825⟩,⟨(R u57 Z2947 57),(R (R Z7520 u24 24) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4247⟩,⟨⟨(R Z915 u90 90),(R Z5376 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2007 71),Z6750,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3352,(R Z7713 u24 24),Z3352,Z3352⟩,(R Z4624 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4696 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1044 u29 29),Z5433,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2069,(R Z6807 u24 24),Z2069,Z2069⟩,⟨Z3427,(R (R Z7746 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4863,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1389,(R Z5639 u117 117),Z1389,Z1389⟩,⟨(R u63 Z2404 63),Z7044,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3712⟩,⟨⟨Z470,(R (R Z5149 u84 84) u109 109),Z470,Z470⟩,⟨Z1726,(R Z5784 u117 117),Z1726,Z1726⟩,⟨Z2659,(R (R Z7360 u28 28) u52 52),Z2659,Z2659⟩,Z4010⟩,⟨⟨(R u71 Z746 71),(R Z5287 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1869 u108 108),(R Z6498 u24 24),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7568 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4764 u84 84) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R Z5460 u117 117),Z1114,Z1114⟩,⟨Z2136,(R Z6838 u24 24),Z2136,Z2136⟩,⟨Z3510,(R Z7780 u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z304 7),(R Z5058 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1487 93),(R Z5668 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7121 u24 24),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3783⟩,⟨⟨(R u107 Z529 107),(R (R Z5188 u84 84) u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1754,(R Z5853 u117 117),Z1754,Z1754⟩,⟨Z2735,(R (R Z7446 u28 28) u80 80),Z2735,Z2735⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨(R u1 Z823 1),(R Z5320 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,Z6602,Z1931,Z1931⟩,⟨(R Z3118 u108 108),(R (R Z7595 u28 28) u52 52),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4475⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4789 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5492,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u107 Z2233 107),(R Z6870 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3572,(R Z7835 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5082 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1606,Z5711,Z1606,Z1606⟩,⟨Z2560,Z7164,Z2560,Z2560⟩,Z3832⟩,⟨⟨Z575,Z5216,Z575,Z575⟩,⟨(R Z1791 u43 43),Z6114,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z7486 u52 52) u80 80),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,Z4211⟩,⟨⟨Z877,(R Z5356 u90 90),Z877,Z877⟩,⟨(R Z1975 u110 110),Z6731,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3306 126),(R (R Z7688 u24 24) u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4535⟩⟩,⟨⟨⟨Z164,(R Z4830 u109 109),Z164,Z164⟩,⟨(R (R Z1312 u28 28) u58 58),Z5603,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2262,(R Z6986 u24 24),Z2262,Z2262⟩,Z3642⟩,⟨⟨(R u1 Z392 1),(R (R Z5123 u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1668 1),Z5745,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2612,(R (R Z7244 u24 24) u108 108),Z2612,Z2612⟩,Z3880⟩,⟨⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R Z5254 u117 117),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨Z1833,(R (R Z6334 u80 80) u108 108),Z1833,Z1833⟩,⟨(R u121 Z2952 121),(R Z7524 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4282 u90 90) u109 109)⟩,⟨⟨Z928,(R (R Z5390 u90 90) u109 109),Z928,Z928⟩,⟨(R u71 Z2016 71),Z6755,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3372,(R Z7717 u24 24),Z3372,Z3372⟩,(R (R Z4635 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4652,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,(R Z5397 u90 90),Z958,Z958⟩,⟨(R u71 Z2023 71),(R Z6779 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3382,(R (R (R Z7728 u24 24) u52 52) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z189,Z4842,Z189,Z189⟩,⟨(R Z1363 u28 28),Z5611,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2300 46),Z7009,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3651⟩,⟨⟨(R u65 Z421 65),(R Z5131 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1695 65),(R (R Z5764 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2637 u52 52),(R (R Z7253 u28 28) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3886⟩,⟨⟨(R u7 Z710 7),Z5263,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1848,Z6382,Z1848,Z1848⟩,⟨(R u121 Z2961 121),Z7534,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4715 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,Z5444,Z1082,Z1082⟩,⟨(R Z2079 u120 120),(R Z6816 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3469,(R (R Z7755 u28 28) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z270,(R Z4878 u109 109),Z270,Z270⟩,⟨Z1426,Z5653,Z1426,Z1426⟩,⟨Z2454,(R Z7079 u80 80),Z2454,Z2454⟩,Z3732⟩,⟨⟨(R u78 Z484 78),(R (R Z5165 u84 84) u109 109),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1739,(R Z5823 u109 109),Z1739,Z1739⟩,⟨Z2664,(R (R Z7407 u80 80) u108 108),Z2664,Z2664⟩,Z4030⟩,⟨⟨Z775,(R Z5294 u117 117),Z775,Z775⟩,⟨Z1898,(R (R Z6518 u24 24) u108 108),Z1898,Z1898⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7583 u24 24),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1124 u94 94),Z5468,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u46 Z2154 46),(R (R Z6846 u28 28) u52 52),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3522,(R Z7799 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z315 7),(R Z5066 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5685 u109 109),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2507,(R Z7130 u28 28),Z2507,Z2507⟩,Z3792⟩,⟨⟨Z547,(R (R Z5200 u90 90) u109 109),Z547,Z547⟩,⟨Z1759,(R Z5986 u24 24),Z1759,Z1759⟩,⟨(R u126 Z2815 126),(R (R Z7457 u80 80) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z5341 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1947 u54 54),Z6678,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u126 Z3200 126),(R Z7623 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4795 u90 90) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1235,(R Z5504 u117 117),Z1235,Z1235⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6880 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3613,Z7847,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z338 7),(R Z5092 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1637,(R Z5726 u109 109),Z1637,Z1637⟩,⟨Z2589,(R (R Z7191 u24 24) u80 80),Z2589,Z2589⟩,Z3841⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5239 u109 109),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u107 Z1808 107),Z6178,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R Z7512 u24 24) u28 28),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,Z4229⟩,⟨⟨Z882,(R Z5366 u90 90),Z882,Z882⟩,⟨(R u7 Z1986 7),Z6740,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3326,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3326,Z3326⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4660 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5403 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u56 Z2044 56),(R Z6784 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3390,(R Z7734 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z194,Z4847,Z194,Z194⟩,⟨Z1370,(R Z5625 u109 109),Z1370,Z1370⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z7023 u108 108),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3663⟩,⟨⟨(R u65 Z430 65),(R Z5138 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1703 65),(R Z5770 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z7270 u52 52),Z2646,Z2646⟩,Z3982⟩,⟨⟨(R u7 Z719 7),Z5270,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1856,(R Z6410 u28 28),Z1856,Z1856⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7540,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4756 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5450 u117 117),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2083,(R (R Z6829 u24 24) u28 28),Z2083,Z2083⟩,⟨Z3475,(R (R Z7761 u28 28) u52 52),Z3475,Z3475⟩⟩,⟨⟨(R u78 Z288 78),(R Z4885 u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5658,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2461,(R Z7091 u108 108),Z2461,Z2461⟩,Z3756⟩,⟨⟨(R Z515 u43 43),(R (R Z5170 u84 84) u109 109),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1744,(R (R Z5833 u109 109) u117 117),Z1744,Z1744⟩,⟨Z2700,(R Z7416 u80 80),Z2700,Z2700⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R Z780 u14 14),(R Z5303 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6538 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7588 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4778,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R Z5482 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6858,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3531,(R Z7812 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5073 u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u63 Z1563 63),(R Z5694 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2518 57),Z7147,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3806⟩,⟨⟨Z553,(R (R Z5204 u90 90) u117 117),Z553,Z553⟩,⟨Z1763,(R Z6014 u108 108),Z1763,Z1763⟩,⟨Z2825,(R Z7465 u80 80),Z2825,Z2825⟩,(R Z4191 u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5346 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1962,(R Z6702 u52 52),Z1962,Z1962⟩,⟨(R u63 Z3231 63),(R Z7632 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4508⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4803,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5591,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2255,(R Z6940 u80 80),Z2255,Z2255⟩,Z3619⟩,⟨⟨(R u71 Z361 71),(R (R Z5098 u84 84) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5732,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2599,(R (R Z7198 u80 80) u108 108),Z2599,Z2599⟩,Z3860⟩,⟨⟨Z599,Z5245,Z599,Z599⟩,⟨Z1820,(R Z6294 u80 80),Z1820,Z1820⟩,⟨(R u57 Z2941 57),(R Z7516 u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4240 u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5371 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6745,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3339,(R Z7705 u24 24),Z3339,Z3339⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4679 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z5410 u90 90),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨Z2058,(R Z6795 u24 24),Z2058,Z2058⟩,⟨Z3422,(R Z7741 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4860 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1379,(R Z5630 u109 109),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7039,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3691⟩,⟨⟨Z456,(R Z5143 u84 84),Z456,Z456⟩,⟨Z1713,Z5777,Z1713,Z1713⟩,⟨Z2652,Z7286,Z2652,Z2652⟩,Z4002⟩,⟨⟨(R u7 Z725 7),Z5275,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1865 u108 108),Z6446,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z3020 57),(R (R Z7562 u52 52) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4338 u109 109)⟩⟩,⟨⟨⟨Z35,(R Z4761 u84 84),Z35,Z35⟩,⟨Z1108,Z5457,Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z6834 u24 24),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3503,(R (R Z7768 u28 28) u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z293 78),Z4896,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1445 u84 84),Z5665,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u46 Z2469 46),(R Z7103 u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3778⟩,⟨⟨Z522,(R Z5181 u84 84),Z522,Z522⟩,⟨Z1751,(R Z5843 u117 117),Z1751,Z1751⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7437 u24 24) u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4144 u84 84)⟩,⟨⟨Z811,(R Z5315 u90 90),Z811,Z811⟩,⟨(R u46 Z1926 46),(R (R Z6562 u28 28) u52 52),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3102,(R Z7592 u28 28),Z3102,Z3102⟩,Z4471⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4786 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),Z5488,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2228 107),Z6864,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3566,(R Z7825 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5078 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1585,(R Z5703 u117 117),Z1585,Z1585⟩,⟨(R u121 Z2547 121),(R Z7154 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3828⟩,⟨⟨Z561,Z5212,Z561,Z561⟩,⟨(R Z1787 u43 43),(R Z6062 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z7472 u52 52) u80 80),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z4205⟩,⟨⟨Z873,(R Z5352 u90 90),Z873,Z873⟩,⟨(R Z1971 u110 110),Z6723,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7661,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,Z4526⟩⟩,⟨⟨⟨Z161,Z4826,Z161,Z161⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5598,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2259,(R Z6961 u28 28),Z2259,Z2259⟩,Z3635⟩,⟨⟨(R u71 Z367 71),(R (R Z5119 u84 84) u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1659,(R Z5739 u117 117),Z1659,Z1659⟩,⟨Z2608,(R Z7217 u28 28),Z2608,Z2608⟩,Z3866⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z5251,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1827,(R Z6318 u80 80),Z1827,Z1827⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7521 u24 24),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4248⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5377 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),Z6751,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3353,(R (R Z7714 u24 24) u108 108),Z3353,Z3353⟩,(R Z4631 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4702,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R Z5435 u109 109),Z1046,Z1046⟩,⟨Z2071,(R Z6808 u28 28),Z2071,Z2071⟩,⟨Z3428,(R Z7749 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4864 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1390,Z5641,Z1390,Z1390⟩,⟨(R Z2423 u43 43),(R Z7049 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3715⟩,⟨⟨(R u78 Z473 78),(R Z5150 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1729,(R Z5817 u109 109),Z1729,Z1729⟩,⟨Z2660,(R Z7381 u52 52),Z2660,Z2660⟩,(R Z4018 u109 109)⟩,⟨⟨(R u71 Z748 71),(R (R Z5288 u109 109) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,(R Z6502 u24 24),Z1871,Z1871⟩,⟨(R u57 Z3033 57),(R (R Z7578 u24 24) u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4353 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4766 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1115,Z5462,Z1115,Z1115⟩,⟨(R u46 Z2141 46),(R Z6840 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3512,Z7790,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z305 7),(R Z5060 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u93 Z1490 93),Z5670,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z7123 u24 24),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,Z3784⟩,⟨⟨(R u107 Z535 107),(R Z5193 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1755,Z5855,Z1755,Z1755⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7448 u28 28) u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u1 Z828 1),(R Z5321 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u46 Z1933 46),(R Z6614 u108 108),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3119,(R Z7596 u28 28),Z3119,Z3119⟩,(R Z4482 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4791 u90 90) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5494,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6872 u52 52),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3575,(R Z7842 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5083 u84 84) u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5712,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7165 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3833⟩,⟨⟨Z580,(R Z5218 u117 117),Z580,Z580⟩,⟨(R u107 Z1793 107),(R Z6126 u24 24),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z7490 u24 24),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,Z4215⟩,⟨⟨Z878,(R (R Z5359 u90 90) u117 117),Z878,Z878⟩,⟨(R Z1976 u110 110),(R Z6733 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7689 u24 24) u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨Z166,Z4832,Z166,Z166⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5604 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2263 u43 43),(R (R Z6990 u24 24) u52 52),(R Z2263 u43 43),(R Z2263 u43 43)⟩,Z3644⟩,⟨⟨(R u1 Z396 1),(R Z5125 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1672 1),(R Z5748 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R (R Z7246 u24 24) u52 52),Z2613,Z2613⟩,Z3881⟩,⟨⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),Z5256,(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨Z1836,(R Z6338 u80 80),Z1836,Z1836⟩,⟨(R u121 Z2953 121),(R Z7526 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4288 u90 90)⟩,⟨⟨Z938,(R (R Z5391 u90 90) u109 109),Z938,Z938⟩,⟨(R u71 Z2018 71),Z6756,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3373,(R (R Z7721 u24 24) u52 52),Z3373,Z3373⟩,(R Z4642 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28058 ok28058)
