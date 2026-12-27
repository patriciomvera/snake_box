import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s37584 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 7010528450110397169700) (lf 155653)) (node (lf 7046832137) (lf 100067101294636) (lf 7046832137) (lf 7046832137)) (node (lf 113813212455107) (lf 136353133035596) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143526567) (lf 747682203089190920) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017453136398098442) (lf 837764098019508268) (lf 8191246172719034187814) (lf 81000834017453136398098442)) (node (lf 1532083) (lf 1026915280154820652) (lf 1532083) (lf 1532083)) (node (lf 123709085573325) (lf 137998105485324) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040902862) (lf 107764488110088) (lf 16040902862) (lf 16040902862))) (node (node (lf 84023517546408279781031942) (lf 112159246467148) (lf 972888582535184458) (lf 84023517546408279781031942)) (node (lf 4362592315) (lf 1116994970222854202) (lf 4362592315) (lf 4362592315)) (node (lf 66526963769417) (lf 138001058578458) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711431637323710524) (lf 7969876222341210996748) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14966579355) (lf 837755298369716252) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 868416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025179345) (lf 138001998348358) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195179) (lf 8191102050933888303130) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3391851) (lf 8191210142822503530532) (lf 1597575)) (node (lf 1417261) (lf 94563771875372) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 123159530176596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500755017) (lf 936836688792256520) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695889) (lf 900819990092513334) (lf 7969849217236121141290) (lf 1695889)) (node (lf 11437512784544503578646) (lf 837769593363054646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102157552558725185994768402) (lf 137999715434504) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056419) (lf 909834881834975240) (lf 2056419) (lf 2056419))) (node (node (lf 50031738724379) (lf 1106006) (lf 8560172060188781084734) (lf 50031738724379)) (node (lf 1441187619047702560) (lf 102261695660090) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 51133398212635) (lf 1130514567882424352) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018081) (lf 7969732112650693017622) (lf 17249018081) (lf 17249018081))) (node (node (lf 123705863938193) (lf 10469507100) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035941177416278150) (lf 116561655005256) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9445746396616225063072) (lf 1130534361507938372) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3350935) (lf 8191102054232423186464) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 7305676356389798494246) (lf 11074117765)) (node (lf 130304007577765) (lf 918828888023990316) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 15033172054) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355080077512) (lf 1071946878649925640) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5436088337) (lf 102263910383674) (lf 8560145030894435418160) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 109963377180726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916741) (lf 1130491476795719692) (lf 14295916741) (lf 14295916741)) (node (lf 974935) (lf 999917870841004040) (lf 974935) (lf 974935))) (node (node (lf 51129505521691) (lf 15436177510) (lf 7969903274725300846660) (lf 51129505521691)) (node (lf 14161600707) (lf 954875276826345536) (lf 14161600707) (lf 14161600707)) (node (lf 6241820749) (lf 1130500274633703462) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 891813891356016662) (lf 3178765) (lf 3178765))) (node (node (lf 12013854883) (lf 8265096193911231774748) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 125357748158536) (lf 57730333745221) (lf 57730333745221)) (node (lf 107598678076773038304280644) (lf 1130531064717836382) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490121) (lf 972878685319921696) (lf 3490121) (lf 3490121)))) (node (node (node (lf 598025) (lf 3473791) (lf 936849888703545382) (lf 598025)) (node (lf 7449600047) (lf 1026915279752052780) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 136347495776346) (lf 14966989007) (lf 14966989007)) (node (lf 7315742765) (lf 882798990016725000) (lf 7315742765) (lf 7315742765))) (node (node (lf 10403111059) (lf 136347495432203) (lf 909831590682116158) (lf 10403111059)) (node (lf 11584834534455804051482) (lf 8486529194683838267446) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287348821) (lf 1130494776001740822) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456441) (lf 8560027917512914272268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214846491) (lf 8486276978811053899804) (lf 8560262136579375169606) (lf 2214846491)) (node (lf 125907571876035) (lf 125351037157440) (lf 125907571876035) (lf 125907571876035)) (node (lf 15034212558) (lf 1130531061228175402) (lf 15034212558) (lf 15034212558)) (node (lf 3490073) (lf 8191246163922941165590) (lf 3490073) (lf 3490073))) (node (node (lf 88859811120685952352403462) (lf 8486511165991677591580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906181) (lf 1117004865827684428) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 1071933684510195720) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 8560199065293870940192) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 828759099465662500) (lf 286739)) (node (lf 58827831894059) (lf 7822257251347178405932) (lf 58827831894059) (lf 58827831894059)) (node (lf 112163810721930) (lf 1035944469373567060) (lf 112163810721930) (lf 112163810721930)) (node (lf 131407143297191) (lf 882790193923571720) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835717) (lf 954857688062918700) (lf 8560226090190170095654) (lf 112711552835717)) (node (lf 12282388643) (lf 11543593004) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556881) (lf 138000118751274) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 118759604551688) (lf 958547) (lf 958547))) (node (node (lf 100066162565254) (lf 1117004867103031372) (lf 999913478834339920) (lf 100066162565254)) (node (lf 4228341815) (lf 918836584605384762) (lf 4228341815) (lf 4228341815)) (node (lf 103972048137830297584173128) (lf 1130514567479771162) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2105581) (lf 6125012669280108625942) (lf 2105581) (lf 2105581))) (node (node (lf 8191210140627843104918) (lf 837755299711893532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687883331) (lf 918844280918343752) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025113761) (lf 138004280049768) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 1044936278955327514) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3285391) (lf 7674728330355460833316) (lf 1335443)) (node (lf 59926672416811) (lf 1035922479140831276) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871749) (lf 9150611997831264501844) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121032805) (lf 747687700647411720) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695879) (lf 100064886997046) (lf 8560181056392919564330) (lf 1695879)) (node (lf 101717107957911) (lf 918834384642506806) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 16845832200) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 909835981346619400) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897477251082) (lf 9329000538) (lf 8781541996272953114686) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 125356808634426) (lf 4765294659) (lf 4765294659)) (node (lf 12765570287955625001034) (lf 1130534359092019232) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195139) (lf 7969741119849947774998) (lf 3195139) (lf 3195139))) (node (node (lf 123156108132496) (lf 900805693153017884) (lf 123156108132496) (lf 123156108132496)) (node (lf 48933166964805) (lf 1026930672914841672) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181492323) (lf 1130525565549002822) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 7231916398394055458848) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 828759099599880230) (lf 13221798021)) (node (lf 1062946280693907596) (lf 112161729380396) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465227) (lf 1117019159478976598) (lf 5436465227) (lf 5436465227)) (node (lf 59930564976683) (lf 855775192826560520) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14026940557) (lf 109960223064128) (lf 7969876242132420296752) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 8412670160794827784246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804037) (lf 792710508083281932) (lf 14832804037) (lf 14832804037)) (node (lf 16712130791) (lf 1071984262045827080) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280076) (lf 16644104312) (lf 8560226106682844512324) (lf 85837127663781805736280076)) (node (lf 8338874188302428700867) (lf 13690830912) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305045) (lf 1130512369261789222) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 1071957876451164182) (lf 3293453) (lf 3293453))) (node (node (lf 8338730055520019054755) (lf 85767947468828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 1117002666804592712) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474425541) (lf 675616911396012040) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260747) (lf 7969849211738563002400) (lf 3260747) (lf 3260747)))) (node (node (node (lf 352267) (lf 819740903148535836) (lf 1071957877524906022) (lf 352267)) (node (lf 4362477613) (lf 1116987273641639980) (lf 4362477613) (lf 4362477613)) (node (lf 16040714443) (lf 126458870415456) (lf 16040714443) (lf 16040714443)) (node (lf 15906676941) (lf 1071950177184858120) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161240211) (lf 954873081225707592) (lf 1044939579503476798) (lf 14161240211)) (node (lf 1126004372998078634) (lf 12214681654) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332287348809) (lf 1130507970141470742) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956054201) (lf 8560036924712169029644) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2080595991) (lf 6863008536317934354460) (lf 8781695123058330501190) (lf 2080595991)) (node (lf 117111747322053) (lf 123151745499200) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966964382) (lf 1130507971886301232) (lf 14966964382) (lf 14966964382)) (node (lf 3277083) (lf 8191327228716233981974) (lf 3277083) (lf 3277083))) (node (node (lf 1035927981061849222) (lf 8486529180390187106332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044953874296258756) (lf 13690945612) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 56631493189671) (lf 747680004065902600) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 8560262115688654241824) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 7969786163542802956324) (lf 1106053)) (node (lf 90068884532267570048622602) (lf 8412553061706957799468) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 51132727140427) (lf 1008922871206723668) (lf 51132727140427) (lf 51132727140427)) (node (lf 8781695141208057757862) (lf 738678302235164680) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046280383705464964) (lf 1008900883859898412) (lf 8781623047872106397734) (lf 7527046280383705464964)) (node (lf 1515699) (lf 7379535399074901999670) (lf 1515699) (lf 1515699)) (node (lf 941365585509941392) (lf 138002266234954) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974899) (lf 882809985133166600) (lf 974899) (lf 974899))) (node (node (lf 5972877321) (lf 1026937272333533268) (lf 1044953873154637912) (lf 5972877321)) (node (lf 12819316918) (lf 9150503897146556252218) (lf 12819316918) (lf 12819316918)) (node (lf 136904298930377) (lf 1130493677161185312) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986864223) (lf 6493974572352735019030) (lf 7986864223) (lf 7986864223))) (node (node (lf 4362346525) (lf 918820090991345692) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 112163608428616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709622460577) (lf 1130517868430622782) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424567) (lf 7010501426313609642016) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3391859) (lf 8560226089090658467876) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 7527172396562072010796) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 1117009263874359380) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608659657) (lf 855774093314916360) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1140957193) (lf 1116992772475125814) (lf 891813893100847152) (lf 1140957193)) (node (lf 101717107859607) (lf 1008906378532094006) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262711230546) (lf 138002265882632) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 958565) (lf 1044943972181000200) (lf 958565) (lf 958565))) (node (node (lf 6862900449933387776138) (lf 1035951068658057312) (lf 8781623061066245931070) (lf 6862900449933387776138)) (node (lf 5570617411) (lf 136351925076026) (lf 5570617411) (lf 5570617411)) (node (lf 1810525) (lf 138001058660388) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 828759098526138390) (lf 3293443) (lf 3293443))) (node (node (lf 2886000675) (lf 900805694495195164) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874311) (lf 1008916274136957000) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369789635) (lf 1130525565817438282) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 7969786161343779700768) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3441021) (lf 7674638259462424887334) (lf 319495)) (node (lf 3288719399) (lf 8265096202707324796972) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 15033172058) (lf 5302214727) (lf 5302214727)) (node (lf 58830516477995) (lf 936839987327189000) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1204243) (lf 9328836672) (lf 7969903263730184568880) (lf 1204243)) (node (lf 34638710399019) (lf 1008906378532274230) (lf 34638710399019) (lf 34638710399019)) (node (lf 48934106488855) (lf 1130512367516958732) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 7969669056758351577100) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 121506840682651) (lf 774704902110019612) (lf 7969903275824812474438) (lf 121506840682651)) (node (lf 55531042054213) (lf 1008922871206674496) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832803997) (lf 1130534359494672422) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 8191210135125922136086) (lf 3244303) (lf 3244303))) (node (node (lf 125905692565667) (lf 85769021210652) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614661) (lf 8412670172889455689804) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307766132901) (lf 792710503452475400) (lf 130307766132901) (lf 130307766132901)) (node (lf 3539277) (lf 7674728328156437577760) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1400971) (lf 918820090991050763) (lf 8560145025396877279270) (lf 1400971)) (node (lf 1450156) (lf 94565114265644) (lf 1450156) (lf 1450156)) (node (lf 8781650092566125297862) (lf 126459138850916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 891809487940616200) (lf 1957999) (lf 1957999))) (node (node (lf 1286277) (lf 1026930675263766600) (lf 972885284000301124) (lf 1286277)) (node (lf 4362575931) (lf 954865381221597242) (lf 4362575931) (lf 4362575931)) (node (lf 5973401673) (lf 1130517865746268182) (lf 5973401673) (lf 5973401673)) (node (lf 1153058410315055288) (lf 7010555458514021908492) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6375596055) (lf 819740900128636956) (lf 8560262142076933308496) (lf 6375596055)) (node (lf 125907571875973) (lf 136347495645248) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332690018337) (lf 1130514568956166192) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522845) (lf 8781650060673777647638) (lf 3522845) (lf 3522845))) (node (node (lf 2617548809) (lf 10469851164) (lf 2617548809) (lf 2617548809)) (node (lf 50032947060803) (lf 123158993305676) (lf 50032947060803) (lf 50032947060803)) (node (lf 108203214782563847118798886) (lf 882787994900283400) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178841) (lf 828753601907441700) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 891813892295540772) (lf 1597573)) (node (lf 94569476931722) (lf 9150422824656682041388) (lf 94569476931722) (lf 94569476931722)) (node (lf 42336231399437) (lf 14227816532) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 855771894291628040) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044590002182) (lf 1116987274916986924) (lf 7010555475006696325162) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 837769592289312822) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 137998104625160) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 999903577189629960) (lf 2056439) (lf 2056439))) (node (node (lf 1261056276323024904) (lf 9060434006) (lf 1071984267011932264) (lf 1261056276323024904)) (node (lf 35738356260913) (lf 1008908577555529786) (lf 35738356260913) (lf 35738356260913)) (node (lf 136354476007624) (lf 138001058627616) (lf 136354476007624) (lf 136354476007624)) (node (lf 210014640652382) (lf 8560009908611962896406) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6509830161) (lf 1008892084880932892) (lf 6509830161) (lf 6509830161)) (node (lf 127007486173379) (lf 8265096218100487585864) (lf 127007486173379) (lf 127007486173379)) (node (lf 8302034753247350751392) (lf 1130534361105285182) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440955) (lf 8560027928508030550048) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 8560289139485441769508) (lf 2483134469)) (node (lf 130304007577771) (lf 900814490588217388) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 7114276950) (lf 130305886822541) (lf 130305886822541)) (node (lf 136355080093924) (lf 936838887815544840) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2214731785) (lf 102263910252602) (lf 1044936280431722544) (lf 2214731785)) (node (lf 105015642742935) (lf 12214337590) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510599237843) (lf 138004279394312) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147495) (lf 972891874627551240) (lf 8121147495) (lf 8121147495))) (node (node (lf 837756402512576650) (lf 15301927012) (lf 7674737355146901635140) (lf 837756402512576650)) (node (lf 13624713411) (lf 109957203165248) (lf 13624713411) (lf 13624713411)) (node (lf 6241869853) (lf 1130517866685792292) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 8191147084731138834454) (lf 3449251) (lf 3449251))) (node (node (lf 11476967587) (lf 918820093004709916) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 1008916274808094792) (lf 57729259986953) (lf 57729259986953)) (node (lf 1035953273856082082) (lf 1130534362313244752) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211591) (lf 855785095008075808) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 3359103) (lf 855785095410728998) (lf 1630343)) (node (lf 4228243499) (lf 116559775957036) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 15301640282) (lf 7449731143) (lf 7449731143)) (node (lf 13355938164155175485482) (lf 1071947978161569800) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1237139) (lf 9329000512) (lf 8781623053369664536624) (lf 1237139)) (node (lf 34638576115739) (lf 1035927976699183158) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511432038939215151174) (lf 1130534357749841932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956300009) (lf 7969714092754625363980) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14832378013) (lf 774704903586414620) (lf 8191291226307494019142) (lf 14832378013)) (node (lf 97926681079912863791333380) (lf 14227767360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338139) (lf 1130512369530224682) (lf 6510338139) (lf 6510338139)) (node (lf 3227927) (lf 7969876227838769135638) (lf 3227927) (lf 3227927))) (node (node (lf 125905692565637) (lf 85769021243420) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035271) (lf 112156226535500) (lf 128107132035271) (lf 128107132035271)) (node (lf 1062977070778040484) (lf 891789696731021320) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3342673) (lf 7453376406470775062560) (lf 3342673) (lf 3342673)))) (node (node (node (lf 42334217805837) (lf 10470088732) (lf 7969876236634862157862) (lf 42334217805837)) (node (lf 11879678096) (lf 8486511174787770613804) (lf 11879678096) (lf 11879678096)) (node (lf 12396576851988690042896) (lf 15435907174) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7449927759) (lf 999895880608120840) (lf 7449927759) (lf 7449927759))) (node (node (lf 116558702723204) (lf 13422911560) (lf 972886383511928902) (lf 116558702723204)) (node (lf 4362575901) (lf 1026922976333267002) (lf 4362575901) (lf 4362575901)) (node (lf 6510288981) (lf 1130493676758532122) (lf 6510288981) (lf 6510288981)) (node (lf 958573) (lf 891813890684928012) (lf 958573) (lf 958573))) (node (node (lf 12819112095) (lf 837755296893321244) (lf 8781695132953935151192) (lf 12819112095)) (node (lf 8412670172896167502018) (lf 15033172032) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517664) (lf 1130531061630828592) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260711) (lf 828753601236353050) (lf 3260711) (lf 3260711))) (node (node (lf 7046750217) (lf 819749694476828716) (lf 7046750217) (lf 7046750217)) (node (lf 99739700883462732043010058) (lf 9150611993433217990732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777063) (lf 999881586956746760) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 7969741127546529169444) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 7969759141945038684196) (lf 286725)) (node (lf 1333122667527831560) (lf 9150404810258172526636) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 927853687049044106) (lf 116554273046612) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 127008828350631) (lf 792718200033984520) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293082253) (lf 94567328645164) (lf 8781541983078813581350) (lf 95118293082253)) (node (lf 1466531) (lf 125355869110316) (lf 1466531) (lf 1466531)) (node (lf 123709085573321) (lf 137998776573974) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958094) (lf 108863999754248) (lf 1958094) (lf 1958094))) (node (node (lf 819742003734659206) (lf 1026932874287022156) (lf 999910180299456586) (lf 819742003734659206)) (node (lf 35738356211759) (lf 900822186095870010) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288969) (lf 1130507970409906202) (lf 6510288969) (lf 6510288969)) (node (lf 2105595) (lf 8560172032700990390284) (lf 2105595) (lf 2105595))) (node (node (lf 12819095703) (lf 837755298638151708) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167501956) (lf 136347495776320) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 141302345490649) (lf 138002266783818) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309867) (lf 7969786158045244817434) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3441003) (lf 8560145024297365651492) (lf 1204363)) (node (lf 26941055131685) (lf 94564040310828) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 9150593983432754987092) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121032807) (lf 972865486348091400) (lf 8121032807) (lf 8121032807))) (node (node (lf 1302667) (lf 954863185621057590) (lf 8781505956480817807402) (lf 1302667)) (node (lf 11437512780695877238806) (lf 102266795671606) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295916739) (lf 137999849668616) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 936856480001851400) (lf 2056403) (lf 2056403))) (node (node (lf 50031738740763) (lf 136348502523990) (lf 7969885257028256448574) (lf 50031738740763)) (node (lf 1441187619047604256) (lf 12482986042) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 52232909905995) (lf 1130517866417356832) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249009888) (lf 6494001593950499291158) (lf 17249009888) (lf 17249009888))) (node (node (lf 88521290514576) (lf 1116978477548437532) (lf 88521290514576) (lf 88521290514576)) (node (lf 1035941177349128326) (lf 9150539933640156676168) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859683) (lf 1130514570432561222) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 8560036935707285307424) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 7453250308979743342630) (lf 13221601413)) (node (lf 130303739076749) (lf 8265060173910305767468) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1117015860944044118) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030211084387) (lf 765703198936973320) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 5436219409) (lf 12483354682) (lf 8781505959779352690736) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 112162400469046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510599237829) (lf 1130493675819008012) (lf 121510599237829) (lf 121510599237829)) (node (lf 974903) (lf 1044953867785797640) (lf 974903) (lf 974903))) (node (node (lf 51129237069837) (lf 1106026) (lf 8560199085085080240196) (lf 51129237069837)) (node (lf 15235342531) (lf 112155958018112) (lf 15235342531) (lf 15235342531)) (node (lf 6241820701) (lf 138001058676774) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 972878684648833046) (lf 3195149) (lf 3195149))) (node (node (lf 15235080355) (lf 8412670146501176623132) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 9150611991234194735176) (lf 48933166948361) (lf 48933166948361)) (node (lf 107598678076773038304280612) (lf 1071978764957499486) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162443) (lf 999900283084193824) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 3506559) (lf 972878685722574886) (lf 1138699)) (node (lf 1450033) (lf 1035922479141011500) (lf 1450033) (lf 1450033)) (node (lf 16040730831) (lf 16643981402) (lf 16040730831) (lf 16040730831)) (node (lf 7315693645) (lf 891806189405683720) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 136348770959424) (lf 936853188446388286) (lf 12013723795)) (node (lf 11584834534455803985946) (lf 125356540198966) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 48934106603593) (lf 1130496975025029142) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775325369) (lf 6494001588452941152268) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214846487) (lf 774704904928591900) (lf 8781623065464292442182) (lf 2214846487)) (node (lf 117111747289283) (lf 7114244160) (lf 117111747289283) (lf 117111747289283)) (node (lf 15034212510) (lf 1130534359763107882) (lf 15034212510) (lf 15034212510)) (node (lf 3522841) (lf 8560181045397803286550) (lf 3522841) (lf 3522841))) (node (node (lf 127005875298467) (lf 1008892085552283676) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107668971721) (lf 1008918473160212556) (lf 128107668971721) (lf 128107668971721)) (node (lf 61029942616135) (lf 693636807732150280) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473749) (lf 7969930276531855818784) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 7010555471708161441828) (lf 548883)) (node (lf 58827831861283) (lf 837764094462738476) (lf 58827831861283) (lf 58827831861283)) (node (lf 113263322349706) (lf 116555346788436) (lf 113263322349706) (lf 113263322349706)) (node (lf 135805189808295) (lf 891797393312530440) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552966797) (lf 954857688331354156) (lf 8781587019075087368230) (lf 112711552966797)) (node (lf 12282388627) (lf 1116987273641803820) (lf 12282388627) (lf 12282388627)) (node (lf 123709085524113) (lf 138000521404464) (lf 123709085524113) (lf 123709085524113)) (node (lf 958515) (lf 122058139484168) (lf 958515) (lf 958515))) (node (node (lf 819742003734659206) (lf 116557292945492) (lf 1044949475108126800) (lf 819742003734659206)) (node (lf 96111964126363120197550110) (lf 8486421110491804434490) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622493385) (lf 1130517866014703642) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105565) (lf 7010456384819777716246) (lf 2105565) (lf 2105565))) (node (node (lf 1318945) (lf 102265050841116) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 918844281186779208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890961617) (lf 1130511271360757822) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309873) (lf 8191210137324945391642) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3309935) (lf 7674737337554715590692) (lf 1597587)) (node (lf 24741897609229) (lf 94565114052652) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 126458065109076) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047258185) (lf 765702099425329160) (lf 7047258185) (lf 7047258185))) (node (node (lf 1695903) (lf 1008906381149601846) (lf 8781541985277836836906) (lf 1695903)) (node (lf 105015777091751) (lf 954863182198341686) (lf 105015777091751) (lf 105015777091751)) (node (lf 51132995625029) (lf 138001460477960) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 936857579513495560) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 1106010) (lf 7969903271426765963326) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 1035930175990972474) (lf 5033730115) (lf 5033730115)) (node (lf 12765570287955625000986) (lf 1130494776941264932) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3219847) (lf 8191102048734865047574) (lf 3219847) (lf 3219847))) (node (node (lf 123156108116112) (lf 900805693421453340) (lf 123156108116112) (lf 123156108116112)) (node (lf 57729259987013) (lf 109958277021768) (lf 57729259987013) (lf 57729259987013)) (node (lf 6913024067) (lf 1130534361642156102) (lf 6913024067) (lf 6913024067)) (node (lf 3522881) (lf 7305703374689027883040) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3375485) (lf 7010555472807673069606) (lf 1105927)) (node (lf 1062944631225090188) (lf 9150503889449974857772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465223) (lf 868438) (lf 5436465223) (lf 5436465223)) (node (lf 61030076801099) (lf 882796790993436680) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11879587985) (lf 116553870213127) (lf 7674737344151785357360) (lf 11879587985)) (node (lf 16711622839) (lf 8486457137089800208438) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573217476) (lf 1130500272888872972) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16712130743) (lf 6051207673089068548108) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164998020038606860) (lf 16644137080) (lf 8191327254005001420868) (lf 10478164998020038606860)) (node (lf 1613893) (lf 1117004865827602496) (lf 1613893) (lf 1613893)) (node (lf 15101305037) (lf 1130514568285077542) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 7305766419586253045782) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 1008892084881113116) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 136352864600136) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474425509) (lf 738667307118723080) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293515) (lf 8191210140623480274976) (lf 3293515) (lf 3293515)))) (node (node (node (lf 614411) (lf 900805696441352220) (lf 7305766428382346068006) (lf 614411)) (node (lf 4362477585) (lf 1008900880974168108) (lf 4362477585) (lf 4362477585)) (node (lf 14966972615) (lf 15033253984) (lf 14966972615) (lf 14966972615)) (node (lf 15906676909) (lf 101166881308680) (lf 15906676909) (lf 15906676909))) (node (node (lf 1286291) (lf 109960223178824) (lf 1071961177267748926) (lf 1286291)) (node (lf 1126004372998078618) (lf 136351656640566) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66526963769431) (lf 1130511268676403222) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 7453250294686092181516) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228112411) (lf 819740898383806492) (lf 8781623067663315697738) (lf 4228112411)) (node (lf 125907840344261) (lf 125351037190208) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 1130511270421233712) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 8560262110191096102934) (lf 3293467) (lf 3293467))) (node (node (lf 126456052375686) (lf 125354795368476) (lf 126456052375686) (lf 126456052375686)) (node (lf 1044953874766045382) (lf 1117004865827717196) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 65428391780423) (lf 792716001010696200) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408215) (lf 8560289137286418513952) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 8560081973902582349860) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 8486340038001930223660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162635) (lf 1026937269984641108) (lf 59928820162635) (lf 59928820162635)) (node (lf 9076843046387410583718) (lf 747685501624123400) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046286980976582794) (lf 94567328989228) (lf 8560289140584953397286) (lf 7527046286980976582794)) (node (lf 1466533) (lf 7527109351664846848054) (lf 1466533) (lf 1466533)) (node (lf 1008921229322190992) (lf 138002668888144) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811091) (lf 891817184522125320) (lf 811091) (lf 811091))) (node (node (lf 5972959241) (lf 1035944471588290644) (lf 1071975470918910040) (lf 5972959241)) (node (lf 12819316894) (lf 8412670162993851039802) (lf 12819316894) (lf 12819316894)) (node (lf 123159866671304) (lf 1130494776672829472) (lf 123159866671304) (lf 123159866671304)) (node (lf 7986864191) (lf 828750302432985110) (lf 7986864191) (lf 7986864191))) (node (node (lf 6509830173) (lf 954848888547180572) (lf 6509830173) (lf 6509830173)) (node (lf 113812943986883) (lf 9150503904843137646664) (lf 113812943986883) (lf 113812943986883)) (node (lf 141302345441441) (lf 1130522266477199422) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522871) (lf 7453223284083444187168) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3424627) (lf 8191327236412815376420) (lf 872488965)) (node (lf 90673421238059478307602444) (lf 7822320301741961707564) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 136353669906516) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915977) (lf 882795691481792520) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731789) (lf 102263910039610) (lf 936849889374634032) (lf 2214731789)) (node (lf 135802102669479) (lf 1026920777310011446) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308436063486623812) (lf 138002668584968) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958549) (lf 1071965570347876360) (lf 958549) (lf 958549))) (node (node (lf 711654513434574986) (lf 15033491552) (lf 8560289153779092930622) (lf 711654513434574986)) (node (lf 5570650179) (lf 918844280247222336) (lf 5570650179) (lf 5570650179)) (node (lf 6510321755) (lf 1130507971080994852) (lf 6510321755) (lf 6510321755)) (node (lf 3318163) (lf 7010555464011580047382) (lf 3318163) (lf 3318163))) (node (node (lf 3422904355) (lf 109961632350236) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453641) (lf 109958277054536) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789603) (lf 1130534361910591562) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 8191147090228696973344) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3473789) (lf 7969786164642314584102) (lf 581639)) (node (lf 4228259887) (lf 8412670155297269645356) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1117015860944044122) (lf 6375989323) (lf 6375989323)) (node (lf 13355938164705535475786) (lf 972868784883023880) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1812127763) (lf 9328869440) (lf 7969930285327948841008) (lf 1812127763)) (node (lf 34638710399003) (lf 100062672371766) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232641470535) (lf 1130514566540247052) (lf 52232641470535) (lf 52232641470535)) (node (lf 1693419988264583272) (lf 6125012663782550487052) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537361549) (lf 7379472334386467536924) (lf 8560199086184591867974) (lf 10537361549)) (node (lf 55531042086981) (lf 1026937269984591936) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832738461) (lf 1130500274902138922) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 8560145016600784257046) (lf 3260687) (lf 3260687))) (node (node (lf 15369281699) (lf 10469687324) (lf 15369281699) (lf 15369281699)) (node (lf 119310502125765) (lf 954875278302806092) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474179749) (lf 101164465094664) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178833) (lf 7969876233336327274528) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1663115) (lf 85770967367708) (lf 8781505954281794551846) (lf 1663115)) (node (lf 11879678096) (lf 11543461932) (lf 11879678096) (lf 11879678096)) (node (lf 1712209) (lf 15301689444) (lf 1712209) (lf 1712209)) (node (lf 7449960551) (lf 909823886718533640) (lf 7449960551) (lf 7449960551))) (node (node (lf 14295474309) (lf 1035937874518523976) (lf 1044942878038360132) (lf 14295474309)) (node (lf 4094124077) (lf 102260353269818) (lf 4094124077) (lf 4094124077)) (node (lf 8120901719) (lf 1130525562327777302) (lf 8120901719) (lf 8120901719)) (node (lf 1121531562716496056) (lf 7969786150348663422988) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375858207) (lf 8412535038512355262492) (lf 8781623070961850581072) (lf 6375858207)) (node (lf 125908377247941) (lf 1026943867054456896) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332689952801) (lf 1130517867491098672) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 6051252716781923729434) (lf 3178785) (lf 3178785))) (node (node (lf 7046750245) (lf 1116978477548781596) (lf 7046750245) (lf 7046750245)) (node (lf 58829979623499) (lf 9150593979034708475980) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608643271) (lf 891795194289242120) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359067) (lf 7305658340891777351716) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3408231) (lf 936849888569327652) (lf 1138823)) (node (lf 102266125508746) (lf 900814488306450476) (lf 102266125508746) (lf 102266125508746)) (node (lf 44535388872717) (lf 1117009263874228308) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 882793492458504200) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187979) (lf 837769595577647158) (lf 7969786166841337839658) (lf 1187979)) (node (lf 34638307581975) (lf 8264979114614571089974) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 137998775795720) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 1044939574134423560) (lf 2023651) (lf 2023651))) (node (node (lf 153937533730824) (lf 123154362794070) (lf 7305793463174249873470) (lf 153937533730824)) (node (lf 35738356260897) (lf 12482953274) (lf 35738356260897) (lf 35738356260897)) (node (lf 1117015867454554312) (lf 1130507970812559392) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 210014640652350) (lf 6125057705276382412822) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6510092321) (lf 1026906483658850332) (lf 6510092321) (lf 6510092321)) (node (lf 927851487757353094) (lf 8412670170690432434248) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9445746397716005191840) (lf 1130512371275055172) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244351) (lf 6494001599448057430048) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 8781695104366632828964) (lf 4630618117)) (node (lf 95119232770189) (lf 109962706092076) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 737366) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108541542600) (lf 972867685371379720) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288473609) (lf 1026922978950807610) (lf 1071957878195994672) (lf 3288473609)) (node (lf 135802505322663) (lf 1116992771199598646) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 138004682096648) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 999913472794427400) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 15301959780) (lf 7969885260326791331908) (lf 1286173)) (node (lf 14161584323) (lf 1008916274136809536) (lf 14161584323) (lf 14161584323)) (node (lf 6510321749) (lf 1130525563267301412) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 8781442895090918227990) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 112160655638556) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 123158724870216) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 999917872384557144) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 882806692772347936) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73733) (lf 3383707) (lf 882806693175001126) (lf 73733)) (node (lf 7449468971) (lf 9150539918246993887276) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 126450951569498) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 792726996127137800) (lf 1941613) (lf 1941613))) (node (node (lf 1269907) (lf 1105984) (lf 8781695110963702595632) (lf 1269907)) (node (lf 34638576050203) (lf 100062672404534) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151126) (lf 1130488178931875862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956299993) (lf 8560009903114404757516) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14832345229) (lf 774704903854850076) (lf 8560226107782356140102) (lf 14832345229)) (node (lf 97926681115941660810297348) (lf 1117009263874179136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338135) (lf 1130514568553513002) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 8191237156723686408214) (lf 3277079) (lf 3277079))) (node (node (lf 15369281669) (lf 10469720092) (lf 15369281669) (lf 15369281669)) (node (lf 128107668906183) (lf 1008918473160179788) (lf 128107668906183) (lf 128107668906183)) (node (lf 1044961022799544484) (lf 936825693675814920) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3342675) (lf 7674737335355692335136) (lf 3342675) (lf 3342675)))) (node (node (node (lf 80999653353768227677749252) (lf 10469212171) (lf 7453376409769309945894) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1008900881645305900) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292496) (lf 136354877866086) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13503516619794991923246) (lf 1044931877552914440) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 1117002667811340360) (lf 999907981276201030) (lf 1237015)) (node (lf 4094009373) (lf 1035930175722225722) (lf 4094009373) (lf 4094009373)) (node (lf 66526426865737) (lf 1130494776270176282) (lf 66526426865737) (lf 66526426865737)) (node (lf 893021) (lf 972878683977744396) (lf 893021) (lf 893021))) (node (node (lf 14966595743) (lf 7379535384781250838556) (lf 8781695136252470034526) (lf 14966595743)) (node (lf 7822338331541218279556) (lf 15301640256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600452128) (lf 1130534360165761072) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457321) (lf 7010510430214329516058) (lf 3457321) (lf 3457321))) (node (node (lf 3288637449) (lf 7527091331768779194412) (lf 3288637449) (lf 3288637449)) (node (lf 99740291179273090748661770) (lf 126457528238156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805324288199) (lf 1044917583901540360) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 8191102056431446442020) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 8560054952304818077732) (lf 548869)) (node (lf 1400875) (lf 837764092986343468) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1008922871206690900) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 135805726941383) (lf 101165404733448) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552868493) (lf 900814492534374444) (lf 8781559997477323096102) (lf 112711552868493)) (node (lf 1466515) (lf 9150611975841031946284) (lf 1466515) (lf 1466515)) (node (lf 123709085556937) (lf 137999716098084) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040902862) (lf 111063023042568) (lf 16040902862) (lf 16040902862))) (node (node (lf 86871553228934) (lf 13691314252) (lf 1044946176573243466) (lf 86871553228934)) (node (lf 35738356211743) (lf 8486403096093294919738) (lf 35738356211743) (lf 35738356211743)) (node (lf 8120967257) (lf 1130511268944838682) (lf 8120967257) (lf 8120967257)) (node (lf 2056429) (lf 7969885229540465754124) (lf 2056429) (lf 2056429))) (node (node (lf 14966579351) (lf 8264979100320919928860) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 16643981376) (lf 1630279) (lf 1630279)) (node (lf 123710025179297) (lf 138002669437008) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391789) (lf 855785094605422618) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3457387) (lf 8781505953182282924068) (lf 1335435)) (node (lf 33538393350187) (lf 1008900880973955116) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306155323595) (lf 1026937270387376212) (lf 130306155323595) (lf 130306155323595)) (node (lf 7047274569) (lf 999887084514967560) (lf 7047274569) (lf 7047274569))) (node (node (lf 1695883) (lf 100064618528822) (lf 7969876238833885413418) (lf 1695883)) (node (lf 11437512784544503480342) (lf 9150422830154240180278) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14295916691) (lf 138000118136840) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 972885277557686280) (lf 2056371) (lf 2056371))) (node (node (lf 85231410240267290920763402) (lf 123154631229530) (lf 8191246185913173721150) (lf 85231410240267290920763402)) (node (lf 1441187618913386528) (lf 8412724206189379584058) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 52232909840411) (lf 999887086058979360) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 828753600967917590) (lf 3162371) (lf 3162371))) (node (node (lf 1008894837821505680) (lf 7527172387765978988572) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1646665) (lf 109957203279944) (lf 1646665) (lf 1646665)) (node (lf 6913040483) (lf 1130517868967493702) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 6494019613846566944800) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1351813) (lf 3539321) (lf 8191120071929467584550) (lf 1351813)) (node (lf 792728653582860428) (lf 8412634126500250615852) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898083468) (lf 15301640278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030211084363) (lf 792724797103849480) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10805715085) (lf 12483387450) (lf 7305793455477668479024) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 954863182601158710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832836821) (lf 1130494775330652172) (lf 14832836821) (lf 14832836821)) (node (lf 7986798679) (lf 1071975465952673800) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129505521677) (lf 1138794) (lf 7969930296323065118788) (lf 51129505521677)) (node (lf 14161633475) (lf 112156226453568) (lf 14161633475) (lf 14161633475)) (node (lf 6241755165) (lf 1130507971215212582) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 999900282413105174) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 954848890023739420) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 126457259802696) (lf 57729259970569) (lf 57729259970569)) (node (lf 107598678076771388835266596) (lf 1130534363252768862) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195211) (lf 1044936279357980704) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 3539327) (lf 999900283486847014) (lf 106507)) (node (lf 3288719405) (lf 94565114232876) (lf 3288719405) (lf 3288719405)) (node (lf 13893198023) (lf 125359358771296) (lf 13893198023) (lf 13893198023)) (node (lf 7315693613) (lf 972870983906312200) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 918844284206678088) (lf 972881985465417790) (lf 14161207443)) (node (lf 105015911211163) (lf 1035927976967716918) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 1130500273559961622) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185305) (lf 828753600296828940) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4228128799) (lf 94568469331996) (lf 8560289158177139441734) (lf 4228128799)) (node (lf 125907840311491) (lf 704576) (lf 125907840311491) (lf 125907840311491)) (node (lf 123160269275294) (lf 138001058758704) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162395) (lf 8781541974282720559126) (lf 3162395) (lf 3162395))) (node (node (lf 100066766635142) (lf 123155772080156) (lf 100066766635142) (lf 100066766635142)) (node (lf 972891882211819716) (lf 1026932871938129996) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 61029942616103) (lf 720658405899026440) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490133) (lf 8191291205416773091360) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3539297) (lf 7305703376888051138596) (lf 548899)) (node (lf 90067113590792198824411146) (lf 837764094731173932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 14227783764) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394310) (lf 972862187813158920) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6346382602072256233604) (lf 94567060389932) (lf 8191327237512327004198) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 136350985551916) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322191048) (lf 138001460928574) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974947) (lf 127555697704968) (lf 974947) (lf 974947))) (node (node (lf 2214780937) (lf 116557292978260) (lf 1071971072872398928) (lf 2214780937)) (node (lf 105015911309471) (lf 918836585679126586) (lf 105015911309471) (lf 105015911309471)) (node (lf 136904298930389) (lf 1130525562596212762) (lf 136904298930389) (lf 136904298930389)) (node (lf 1941725) (lf 8191048005539336503318) (lf 1941725) (lf 1941725))) (node (node (lf 4362346527) (lf 9150422815860589019164) (lf 4362346527) (lf 4362346527)) (node (lf 98531217785703672605851654) (lf 8265060189303468556360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890896033) (lf 1130512370872401982) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359031) (lf 6125057710773940551712) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3482023) (lf 7969885242734605287460) (lf 1597603)) (node (lf 26941055082509) (lf 11543248940) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 9150621005030519259220) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121032777) (lf 792723697592205320) (lf 8121032777) (lf 8121032777))) (node (node (lf 927828394321723526) (lf 1035927978913873974) (lf 855785096081817648) (lf 927828394321723526)) (node (lf 105015777091735) (lf 100061330014262) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133264076869) (lf 138001863180296) (lf 51133264076869) (lf 51133264076869)) (node (lf 1126035161941164210) (lf 972886377069330440) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 102815008792731) (lf 1138778) (lf 8191327250706466537534) (lf 102815008792731)) (node (lf 5570601027) (lf 126456320278586) (lf 5570601027) (lf 5570601027)) (node (lf 12765570287955624935450) (lf 1130496975964553252) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3252619) (lf 8560036930209727168534) (lf 3252619) (lf 3252619))) (node (node (lf 1335331) (lf 8265042150715703230492) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 13422477384) (lf 40136939708425) (lf 40136939708425)) (node (lf 6913024035) (lf 1130517869235929162) (lf 6913024035) (lf 6913024035)) (node (lf 3547567) (lf 7453277327278972731424) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3391869) (lf 7305703377987562766374) (lf 73735)) (node (lf 1062946280693858444) (lf 954857684774584364) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376005711) (lf 16643981398) (lf 6376005711) (lf 6376005711)) (node (lf 61030076801067) (lf 891803990382395400) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 14027071633) (lf 116557292929088) (lf 7969885249331675054128) (lf 14027071633)) (node (lf 16644513974) (lf 116560447045686) (lf 16644513974) (lf 16644513974)) (node (lf 52232775721031) (lf 1130507969470382092) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 6272568601973985820684) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805813403) (lf 6715389547731715719196) (lf 8560262135479863541828) (lf 10805813403)) (node (lf 46734412161093) (lf 116554004594752) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304989) (lf 1130517866820010022) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 7453340372176197894166) (lf 3162383) (lf 3162383))) (node (node (lf 6778363941) (lf 1026906483659030556) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745161) (lf 954875277229064268) (lf 57730333745161) (lf 57730333745161)) (node (lf 125909316706469) (lf 747674506507681800) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342667) (lf 8560145022098342395936) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155211) (lf 900805696709787676) (lf 7969849215037097885734) (lf 1155211)) (node (lf 11215908654132681342992) (lf 1026915279752085548) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 1117015860944126048) (lf 16040714439) (lf 16040714439)) (node (lf 15906480301) (lf 855780690384781320) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295474323) (lf 109960491647048) (lf 891820490707484740) (lf 14295474323)) (node (lf 1126004372998013082) (lf 900822184887844922) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288983) (lf 1130512368188047382) (lf 6510288983) (lf 6510288983)) (node (lf 1153058410315186392) (lf 7969759128750899150860) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6375596059) (lf 7379517370382741323804) (lf 8781650089261079969866) (lf 6375596059)) (node (lf 125908377215173) (lf 7114276928) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690051105) (lf 1130512369932877872) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391773) (lf 8781623039076013375510) (lf 3391773) (lf 3391773))) (node (node (lf 1035927981061849222) (lf 1035913683316555804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044953874766045380) (lf 8412724216084984234060) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 61029808136231) (lf 101165136265224) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 8781650066171335786528) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 8781442902787499622436) (lf 1204357)) (node (lf 102815948431523) (lf 837764095804915756) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 1035944469373599828) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266164902) (lf 792721498568917000) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980775231620) (lf 11543830572) (lf 8781650069469870669862) (lf 7527046286980775231620)) (node (lf 1515685) (lf 7822257256844736544822) (lf 1515685) (lf 1515685)) (node (lf 1008921229322158224) (lf 138003608412254) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 679987) (lf 909831583300042760) (lf 679987) (lf 679987))) (node (node (lf 153937533730838) (lf 14228185172) (lf 1044957171689521246) (lf 153937533730838)) (node (lf 12819284126) (lf 116560715481146) (lf 12819284126) (lf 12819284126)) (node (lf 136354476007636) (lf 1130496975696117792) (lf 136354476007636) (lf 136354476007636)) (node (lf 7986733119) (lf 7010483406417541988374) (lf 7986733119) (lf 7986733119))) (node (node (lf 53330676293661) (lf 85767678853148) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007083520195) (lf 954873077937373256) (lf 127007083520195) (lf 127007083520195)) (node (lf 141302345375905) (lf 1130525565012131902) (lf 141302345375905) (lf 141302345375905)) (node (lf 3359035) (lf 7969732118148251156512) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3506547) (lf 8560262117887677497380) (lf 2483101701)) (node (lf 97318390292645) (lf 900814489514475564) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 123151745499222) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835899593) (lf 891802890870751240) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288473613) (lf 900822189384204346) (lf 972878686393663536) (lf 3288473613)) (node (lf 135802102669463) (lf 1035927976698970166) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308438262509879364) (lf 138003205521416) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023543) (lf 972888576092618760) (lf 2023543) (lf 2023543))) (node (node (lf 837756402579759242) (lf 15033171979) (lf 8781650082664010203198) (lf 837756402579759242)) (node (lf 6644392003) (lf 954873077803057216) (lf 6644392003) (lf 6644392003)) (node (lf 6241869909) (lf 1130512369127571492) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 7305703369191469744150) (lf 3326211) (lf 3326211))) (node (node (lf 6644129827) (lf 918820091662532636) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745223) (lf 13422510152) (lf 57730333745223) (lf 57730333745223)) (node (lf 15504007363) (lf 1130525566220091472) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 8560081971703559094304) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 3506557) (lf 8191147093527231856678) (lf 1237127)) (node (lf 7449485359) (lf 8486457131592242069548) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1035953265466703962) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164705535475754) (lf 999890383049900040) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 3422773267) (lf 125353654517824) (lf 8191327243009885143088) (lf 3422773267)) (node (lf 33539064422427) (lf 12214517814) (lf 33539064422427) (lf 33539064422427)) (node (lf 65427317907527) (lf 1130517865075179532) (lf 65427317907527) (lf 65427317907527)) (node (lf 1693419988264583256) (lf 6272586616372495335436) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14832345243) (lf 7527046286976412385308) (lf 8781560015069509140550) (lf 14832345243)) (node (lf 55530505150469) (lf 1035944469373550656) (lf 55530505150469) (lf 55530505150469)) (node (lf 1826911) (lf 138001058709546) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 7305793441184017317910) (lf 3293455) (lf 3293455))) (node (node (lf 11611185285) (lf 1008892084881145884) (lf 11611185285) (lf 11611185285)) (node (lf 128106595147973) (lf 116561923440716) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307497435301) (lf 855760899175186440) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211601) (lf 8191237162221244547104) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155085) (lf 85771235803164) (lf 7305793449980110340134) (lf 1155085)) (node (lf 11879678096) (lf 1116987273641672748) (lf 11879678096) (lf 11879678096)) (node (lf 53331750395977) (lf 1117018059967381604) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449960527) (lf 936845484885409800) (lf 7449960527) (lf 7449960527))) (node (node (lf 1745053) (lf 109960491778120) (lf 1071964475802632260) (lf 1745053)) (node (lf 4094124061) (lf 102260621705274) (lf 4094124061) (lf 4094124061)) (node (lf 53332287332425) (lf 1130534358420930582) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058409375531192) (lf 8560081960708442816524) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10805829787) (lf 819740901202378780) (lf 8560289163674697580624) (lf 10805829787)) (node (lf 125907840311429) (lf 1035951066443415616) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332287299617) (lf 999895882152001584) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211559) (lf 7305631313796454940698) (lf 3211559) (lf 3211559))) (node (node (lf 3288653833) (lf 136349911810076) (lf 3288653833) (lf 3288653833)) (node (lf 58829979639883) (lf 1026932872340865100) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108608643239) (lf 936831191234035720) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391835) (lf 7453232293481722200100) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1071957877390688292) (lf 1204359)) (node (lf 837764100167843978) (lf 918828887084367916) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51132458639373) (lf 8486511196778003169364) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731273498697) (lf 891800691847462920) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187975) (lf 100064618348598) (lf 8560081977201117233194) (lf 1187975)) (node (lf 11437260579116744491030) (lf 8412553067204515938358) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6107603027) (lf 137999044263944) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 1071961172301299720) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 125353386082390) (lf 7969876249829001691198) (lf 1269787)) (node (lf 35738356162593) (lf 1008908577555562554) (lf 35738356162593) (lf 35738356162593)) (node (lf 52233044189259) (lf 1130511269347491872) (lf 52233044189259) (lf 52233044189259)) (node (lf 210014640521278) (lf 6272631657866327261206) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 87046201075363972919820304) (lf 1035913683047809052) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8486430125394151096454) (lf 8486457146985404858440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397716005126304) (lf 1130522266879852612) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277119) (lf 828753601639006240) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 828755801064947750) (lf 4630814725)) (node (lf 130303739125925) (lf 7822338316140471222316) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 136347495645270) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117020816129425608) (lf 999889283538255880) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5435957257) (lf 1035930177937129530) (lf 7305766433879904206896) (lf 5435957257)) (node (lf 135801968320663) (lf 7527172402059630149686) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368595) (lf 1130485979237498892) (lf 14564368595) (lf 14564368595)) (node (lf 8121147447) (lf 1044949469739221000) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236557) (lf 126453166194790) (lf 8191246189211708604484) (lf 18143888236557)) (node (lf 15235326147) (lf 109958276907072) (lf 15235326147) (lf 15235326147)) (node (lf 6510321741) (lf 1130534359360454692) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 855785094336987158) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 9150503880653881835548) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 9150593976835685220424) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731139018789) (lf 1130525566756962392) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 891813892027105312) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899020805) (lf 3408255) (lf 891813892429758502) (lf 4899020805)) (node (lf 4228243495) (lf 94564040491052) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 15435874394) (lf 14027448523) (lf 14027448523)) (node (lf 7315742821) (lf 101166478606344) (lf 7315742821) (lf 7315742821))) (node (node (lf 1466515) (lf 1138752) (lf 882809992917844030) (lf 1466515)) (node (lf 32439015923739) (lf 12214550582) (lf 32439015923739) (lf 32439015923739)) (node (lf 103367511405016791359471638) (lf 1130491477466808342) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303956299961) (lf 7010501415318493364236) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 990879889489084556) (lf 8264916049926136627228) (lf 8781587036667273412678) (lf 990879889489084556)) (node (lf 112713432342723) (lf 6040502336) (lf 112713432342723) (lf 112713432342723)) (node (lf 6376087639) (lf 1130517867088445482) (lf 6376087639) (lf 6376087639)) (node (lf 3326231) (lf 8560172038198548529174) (lf 3326231) (lf 3326231))) (node (node (lf 1026915284114751620) (lf 1116978477548650524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 1026932871938097228) (lf 119311039013061) (lf 119311039013061)) (node (lf 1062975421309026468) (lf 972854491231649800) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375445) (lf 7969885240535582031904) (lf 3375445) (lf 3375445)))) (node (node (node (lf 81000833945388945089052676) (lf 10470121500) (lf 7674737338654227218470) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 123156845821996) (lf 3959873587) (lf 3959873587)) (node (lf 12396644407632502259728) (lf 16643981418) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040902862) (lf 1071953475719790600) (lf 16040902862) (lf 16040902862))) (node (node (lf 5838725143) (lf 954875280248963148) (lf 1044943977549987910) (lf 5838725143)) (node (lf 1564735) (lf 102261695447098) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 1130496975293464602) (lf 5973385289) (lf 5973385289)) (node (lf 892989) (lf 1044936278015803404) (lf 892989) (lf 892989))) (node (node (lf 10671579287) (lf 7527109337371195686940) (lf 10671579287) (lf 10671579287)) (node (lf 8412634141899923931268) (lf 15435874368) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944727638820388896) (lf 104465953628222) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522857) (lf 7305658335394219212826) (lf 3522857) (lf 3522857))) (node (node (lf 7046832165) (lf 819749696221659180) (lf 7046832165) (lf 7046832165)) (node (lf 99740291233317385855918090) (lf 13691076684) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108608413863) (lf 720660604922314760) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178845) (lf 8560036937906308562980) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 548871) (lf 3440993) (lf 8781415881189735350308) (lf 548871)) (node (lf 58827831877675) (lf 7527109346167288709164) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263389532298) (lf 1026937269984608340) (lf 113263389532298) (lf 113263389532298)) (node (lf 135805726941351) (lf 855768595756695560) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479093893) (lf 900814492802809900) (lf 7969930279830390702118) (lf 112710479093893)) (node (lf 12550856883) (lf 126455380754476) (lf 12550856883) (lf 12550856883)) (node (lf 114912724066449) (lf 137999850315814) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040902862) (lf 114361557975048) (lf 16040902862) (lf 16040902862))) (node (node (lf 100065692762246) (lf 13691347020) (lf 972891881070067792) (lf 100065692762246)) (node (lf 4362592311) (lf 109963645616186) (lf 4362592311) (lf 4362592311)) (node (lf 8120901705) (lf 1130512368456482842) (lf 8120901705) (lf 8120901705)) (node (lf 2056413) (lf 8191327223218675843084) (lf 2056413) (lf 2056413))) (node (node (lf 14966841503) (lf 8412553052910864777244) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 7822338331533634011208) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345490641) (lf 138003608961118) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 972878684917268506) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3506539) (lf 7305793448880598712356) (lf 1597579)) (node (lf 26941055131661) (lf 1026915279751872556) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 125358553464916) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500738633) (lf 1044923081459761160) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 100064618561590) (lf 8560172049193664806954) (lf 1302663)) (node (lf 101717107957927) (lf 900819985864589366) (lf 101717107957927) (lf 101717107957927)) (node (lf 116562394103954) (lf 138000520839176) (lf 116562394103954) (lf 116562394103954)) (node (lf 1859795) (lf 1044942872669356040) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 126452897726554) (lf 8560181067388035842110) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 123157785346106) (lf 1597507) (lf 1597507)) (node (lf 50033349713947) (lf 1130525562998865952) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 7305658333195195957270) (lf 3187075) (lf 3187075))) (node (node (lf 123156108132508) (lf 7822320292945868685340) (lf 123156108132508) (lf 123156108132508)) (node (lf 44535120453701) (lf 1008916274136924232) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181475939) (lf 1130522267014070342) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 828759099197227040) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1613957) (lf 3187075) (lf 8781415882289246978086) (lf 1613957)) (node (lf 1062946280693907620) (lf 918828889097732140) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695823) (lf 15435874390) (lf 1695823) (lf 1695823)) (node (lf 61030211084331) (lf 101166210138120) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 11879456909) (lf 1116994971498381370) (lf 7674728336952530599984) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 8265096208204882935862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368581) (lf 1130496974353940492) (lf 14564368581) (lf 14564368581)) (node (lf 7986667575) (lf 1044957166320730120) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478164998020239958042) (lf 136348770959466) (lf 8191291225207982391364) (lf 10478164998020239958042)) (node (lf 15235375299) (lf 1008918473160097856) (lf 15235375299) (lf 15235375299)) (node (lf 105180088500219139439820828) (lf 1130511269750145062) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3260685) (lf 1044936278686892054) (lf 3260685) (lf 3260685))) (node (node (lf 15235113123) (lf 116558702215196) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 13422641224) (lf 57730333810761) (lf 57730333810761)) (node (lf 107598678076773038304034852) (lf 1130534363923857512) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3244363) (lf 1071957877122252832) (lf 3244363) (lf 3244363)))) (node (node (node (lf 221195) (lf 136348770959367) (lf 1044936279760633894) (lf 221195)) (node (lf 4362477615) (lf 11543429164) (lf 4362477615) (lf 4362477615)) (node (lf 14966972619) (lf 1035951066711900256) (lf 14966972619) (lf 14966972619)) (node (lf 7315497005) (lf 1044928579017981960) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 918844284475113544) (lf 999903583229689918) (lf 12013756563)) (node (lf 102816351084699) (lf 126456051843126) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973401685) (lf 138001058545686) (lf 5973401685) (lf 5973401685)) (node (lf 141303956185273) (lf 7305658327697637818380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375612447) (lf 9150359765465805717532) (lf 8781650087062056714310) (lf 6375612447)) (node (lf 125908377182403) (lf 136347495612480) (lf 125908377182403) (lf 125908377182403)) (node (lf 123160269275294) (lf 855780694075883568) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195163) (lf 8191291199919214952470) (lf 3195163) (lf 3195163))) (node (node (lf 126455045701766) (lf 9150593952646429409308) (lf 126455045701766) (lf 126455045701766)) (node (lf 1044949476249747652) (lf 112157300310092) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 57731273252903) (lf 738672804676943880) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539285) (lf 8191327234213792120864) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 7453277329477995986980) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 8264979109117012951084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 1117009263874195540) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394278) (lf 1044919782924828680) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7526974222789667537028) (lf 94567328825388) (lf 8560262118987189125158) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 837769590544482358) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 138001997799494) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974931) (lf 130854232637448) (lf 974931) (lf 974931))) (node (node (lf 5972959255) (lf 1008922873824018516) (lf 999917876880851032) (lf 5972959255)) (node (lf 105015844192414) (lf 112162668904506) (lf 105015844192414) (lf 105015844192414)) (node (lf 136903762026697) (lf 1130534358689366042) (lf 136903762026697) (lf 136903762026697)) (node (lf 140754267504860) (lf 6125039690877872898070) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 6509830175) (lf 900805692213428252) (lf 6509830175) (lf 6509830175)) (node (lf 98531217821735768226848774) (lf 918844282260521032) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345441489) (lf 1130514569895690302) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408183) (lf 6493992592248802672672) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7969930278730879074340) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 1116987273641459756) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301381) (lf 14227947604) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835916005) (lf 101166075904008) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187857) (lf 12214919222) (lf 882806693846089776) (lf 1187857)) (node (lf 135802505339063) (lf 100061598449718) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 138001997414408) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991349) (lf 999907975236206600) (lf 991349) (lf 991349))) (node (node (lf 102814874558611) (lf 136348770959450) (lf 8560262132181328658494) (lf 102814874558611)) (node (lf 5033746499) (lf 12483117114) (lf 5033746499) (lf 5033746499)) (node (lf 12765561280206010400794) (lf 1130500274499485732) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3285391) (lf 6494019608349008805910) (lf 3285391) (lf 3285391))) (node (node (lf 2885984291) (lf 8412616103305648078876) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 1117002666804428872) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504023779) (lf 999910175803162698) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 7674638256163890004000) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3416479) (lf 7453277330577507614758) (lf 188423)) (node (lf 3288719403) (lf 954857685043019820) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1035951066443415642) (lf 7449747535) (lf 7449747535)) (node (lf 61030076604459) (lf 909818389160312840) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14027202705) (lf 9060401216) (lf 8191246178216592326704) (lf 14027202705)) (node (lf 1531963) (lf 100061598629942) (lf 1531963) (lf 1531963)) (node (lf 52232775720983) (lf 1130511268005314572) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 6493929530858903093260) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 6862963500321660567580) (lf 8781695121958818873412) (lf 88521223397517)) (node (lf 55530505183301) (lf 116554273030208) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832804045) (lf 1130525563401519142) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 7969849206241004863510) (lf 3211535) (lf 3211535))) (node (node (lf 11611185315) (lf 1035913683047989276) (lf 11611185315) (lf 11611185315)) (node (lf 99135754527527676485861384) (lf 8265096220299510841420) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130307766132933) (lf 765688905285599240) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375437) (lf 7305793446681575456800) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1269899) (lf 918820090991050759) (lf 8191210143922015158310) (lf 1269899)) (node (lf 11879678096) (lf 1035922479141044268) (lf 11879678096) (lf 11879678096)) (node (lf 16040845519) (lf 136354475212896) (lf 16040845519) (lf 16040845519)) (node (lf 130307430383788) (lf 882802288551657480) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1745043) (lf 1008916276754251848) (lf 936856486981271620) (lf 1745043)) (node (lf 1126002723126591642) (lf 918836583665762362) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66526426882121) (lf 1130514567211335702) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315186360) (lf 8560054939110678544396) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4228112407) (lf 7822239228152575868956) (lf 8191327260602071187536) (lf 4228112407)) (node (lf 117111478853765) (lf 737344) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690018385) (lf 909823889604427824) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490077) (lf 8560289131788860375062) (lf 3490077) (lf 3490077))) (node (node (lf 3288653861) (lf 126454307012636) (lf 3288653861) (lf 3288653861)) (node (lf 1663051) (lf 1008918473831350348) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 855766396733407240) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 6494001601647080685604) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 855785095276511268) (lf 1335429)) (node (lf 837764100167843978) (lf 102266124582956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51132458688581) (lf 116555346821204) (lf 51132458688581) (lf 51132458688581)) (node (lf 9076870067985174806694) (lf 101165807435784) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385041) (lf 11543863340) (lf 8781695105466144456742) (lf 385041)) (node (lf 12349489316) (lf 837769592020877366) (lf 12349489316) (lf 12349489316)) (node (lf 1008921229187940496) (lf 138004682154094) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13651122103079349665842) (lf 972881979022753800) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 153937533648904) (lf 14228217940) (lf 1071978769453793374) (lf 153937533648904)) (node (lf 105015844192414) (lf 102260621885498) (lf 105015844192414) (lf 105015844192414)) (node (lf 136354006204616) (lf 1130500274231050272) (lf 136354006204616) (lf 136354006204616)) (node (lf 7449862207) (lf 8191075027137100775446) (lf 7449862207) (lf 7449862207))) (node (node (lf 4362346513) (lf 85767947288604) (lf 4362346513) (lf 4362346513)) (node (lf 127007486189767) (lf 954873078205808712) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445746397716005191888) (lf 1130531062570352702) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391803) (lf 8191093047033168429088) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 8781623046772594769956) (lf 4630585349)) (node (lf 97318390292621) (lf 8265042159511796252716) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 125351037190230) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117020816129425608) (lf 909817289648668680) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5435957261) (lf 102263641784378) (lf 999900284157935664) (lf 5435957261)) (node (lf 105015642841255) (lf 100062672191542) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308438262711230532) (lf 138003608223752) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 991351) (lf 1044946171204288520) (lf 991351) (lf 991351))) (node (node (lf 837755303000948874) (lf 15033524320) (lf 8781695118660283990078) (lf 837755303000948874)) (node (lf 13356277955) (lf 109956934729792) (lf 13356277955) (lf 13356277955)) (node (lf 6241869901) (lf 1130514568150859812) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 7969786155846221561878) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 8412634117704157593628) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 1117002666804461640) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007331) (lf 1071971068376105040) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 8781442900588476366880) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3539325) (lf 8560081975002093977638) (lf 1368199)) (node (lf 3154468903) (lf 954857686116761644) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 125351439925338) (lf 6375989319) (lf 6375989319)) (node (lf 13355929156955920744490) (lf 1044926379994693640) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 5570256915) (lf 126452897726528) (lf 8560262124484747264048) (lf 5570256915)) (node (lf 34638576115755) (lf 1026920777310224438) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232641372183) (lf 1130525561656688652) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988130267224) (lf 6493974566855176880140) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10805813389) (lf 7822194192156302082076) (lf 7969930297422576746566) (lf 10805813389)) (node (lf 97926090784102505085681668) (lf 116555346772032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690034775) (lf 1130507971483648042) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 7674728322658879438870) (lf 3326223) (lf 3326223))) (node (node (lf 15369347237) (lf 1026906483659063324) (lf 15369347237) (lf 15369347237)) (node (lf 119311039013063) (lf 9150539935839179931724) (lf 119311039013063) (lf 119311039013063)) (node (lf 1062977070778040516) (lf 882782497342062600) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244369) (lf 8560172043696106668064) (lf 3244369) (lf 3244369)))) (node (node (node (lf 42333143932933) (lf 85771235835932) (lf 7674728331454972461094) (lf 42333143932933)) (node (lf 1450128) (lf 8412724198492798189612) (lf 1450128) (lf 1450128)) (node (lf 101553310987325458780586000) (lf 136354743648356) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449960495) (lf 972874282441244680) (lf 7449960495) (lf 7449960495))) (node (node (lf 1745029) (lf 13422878792) (lf 936857586492899398) (lf 1745029)) (node (lf 4362575917) (lf 1008908577555349562) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769429) (lf 1130491477735243802) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056379) (lf 882806691430170636) (lf 2056379) (lf 2056379))) (node (node (lf 10805829783) (lf 100066027552796) (lf 8560289168072744091736) (lf 10805829783)) (node (lf 125908377182341) (lf 123152416636992) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517712) (lf 1130525564072607792) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227943) (lf 6272640667264605274138) (lf 3227943) (lf 3227943))) (node (node (lf 7046832167) (lf 6863008545114027376684) (lf 7046832167) (lf 7046832167)) (node (lf 58829979607107) (lf 125358016593996) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407277777095) (lf 972859988789870600) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 7674593222366639472676) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335431) (lf 3359083) (lf 7969849213937586257956) (lf 1335431)) (node (lf 102266058326154) (lf 954857684640202796) (lf 102266058326154) (lf 102266058326154)) (node (lf 100344827939109294114947140) (lf 1008922871877861460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047274597) (lf 909815090625380360) (lf 7047274597) (lf 7047274597))) (node (node (lf 1302673) (lf 100059853537291) (lf 1044936280029069354) (lf 1302673)) (node (lf 11437512784544503578662) (lf 8486340043499488362550) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107619411) (lf 137999446966280) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 891820483057057800) (lf 2023603) (lf 2023603))) (node (node (lf 50029725442067) (lf 126452897726550) (lf 8191237178713918963774) (lf 50029725442067)) (node (lf 1441187619047702576) (lf 1035930175722438714) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 51133398278171) (lf 1130512368859136032) (lf 51133398278171) (lf 51133398278171)) (node (lf 210014103650366) (lf 6493992586751244533782) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 123705863954589) (lf 85769021030428) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035937878814244998) (lf 954873079279550536) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9445746397715736690848) (lf 1130525565414785092) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3309887) (lf 7969741125347505913888) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1155205) (lf 3449251) (lf 7010528451209908797478) (lf 1155205)) (node (lf 97318390243469) (lf 918828887755554860) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 1026943867054456918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136355080093896) (lf 1044925280483049480) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3288604689) (lf 102261695397895) (lf 7969849220534656024624) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 900819986804178998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804051) (lf 1130488178260787212) (lf 14832804051) (lf 14832804051)) (node (lf 974951) (lf 1071971067906097160) (lf 974951) (lf 974951))) (node (node (lf 33537319477275) (lf 15436144742) (lf 8560181070686570725444) (lf 33537319477275)) (node (lf 13624729795) (lf 13422362688) (lf 13624729795) (lf 13624729795)) (node (lf 6510321693) (lf 1130496976098770982) (lf 6510321693) (lf 6510321693)) (node (lf 3383707) (lf 882806692101259286) (lf 3383707) (lf 3383707))) (node (node (lf 11476983971) (lf 954848888681562140) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 8486529204579442917448) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930162274341) (lf 1130534362850115672) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342663) (lf 936849888300892192) (lf 3342663) (lf 3342663)))) (node (node (node (lf 139273) (lf 3441023) (lf 909828290939273254) (lf 139273)) (node (lf 7449468967) (lf 1008900880974135340) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 868442) (lf 14027448519) (lf 14027448519)) (node (lf 7315742797) (lf 855777391849848840) (lf 7315742797) (lf 7315742797))) (node (node (lf 1728659) (lf 136347495432199) (lf 891817192172601406) (lf 1728659)) (node (lf 11584834534455804051498) (lf 123157516910646) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1777753) (lf 1130493676490096662) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 7969732107153134878732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1302559) (lf 8412490002516081475612) (lf 8191327255104513048646) (lf 1302559)) (node (lf 117111478853827) (lf 123151745466432) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376087631) (lf 1130525563669954602) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 7969885235038023893014) (lf 3424537) (lf 3424537))) (node (node (lf 6912663591) (lf 8412724189696705167388) (lf 6912663591) (lf 6912663591)) (node (lf 128107132035269) (lf 13690912844) (lf 128107132035269) (lf 128107132035269)) (node (lf 1062977070777794724) (lf 1044912086343319560) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3391829) (lf 8191246169420499304480) (lf 3391829) (lf 3391829)))) (node (node (node (lf 81000834017446539126980612) (lf 1116978478823964700) (lf 7969885243834116915238) (lf 81000834017446539126980612)) (node (lf 1499315) (lf 9150593961442522431532) (lf 1499315) (lf 1499315)) (node (lf 114912858317001) (lf 16845283336) (lf 114912858317001) (lf 114912858317001)) (node (lf 1958118) (lf 104465953177608) (lf 1958118) (lf 1958118))) (node (node (lf 5838921751) (lf 112159246434380) (lf 1071965575314260038) (lf 5838921751)) (node (lf 35738356244535) (lf 12482773050) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901717) (lf 1130500273828397082) (lf 8120901717) (lf 8120901717)) (node (lf 761917) (lf 7969849200743446724620) (lf 761917) (lf 761917))) (node (node (lf 12819095707) (lf 7822257242551085383708) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 1117019159478976576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025212113) (lf 138001461477438) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162411) (lf 7453232287984164061210) (lf 3162411) (lf 3162411))) (node (node (lf 7046733833) (lf 819749697295401004) (lf 7046733833) (lf 7046733833)) (node (lf 99740291233317385788735498) (lf 1117004865827848268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143526599) (lf 738675003700232200) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195229) (lf 8781397866791225835556) (lf 3195229) (lf 3195229)))))))
set_option maxRecDepth 524288 in
private def p37584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4495bc8370f754ad602880531a914ace0d6821ea4cf01b493352b1840e2cb2957c6f70d4a1a641628310a55b0cbc26b8390a55717b41c652a98052087a951c45508b24a7e6b891e91ad94976037925ca5372a1c3398a889acb47a46d44d2d81a2034c9398cfc8e5f4a243978d2d254534c6061844f04d91e2e3c5844f196534b6943926b00ae1c1c37b82ab24ee0c5c0f280a30156057c0c3817f005a06b40db815d081634c46968d1719fe332c6978d531aee35c409e85250456256a696c04f1a5a4a6c6b28223044e330a94dc04f253e34da696c70702ba331c6968cfd1a2a356c6af822d027a14944ad4d318306028c935929b19c51cbe02b872f036e34c4951d26f030605e495152a7970219cc5be52a58eb220dc3a852a399ce32a40868d188f17095494c826d81321d5413687330f154a860b4816d19e54a76033806919f94a6606180bb19654a56036815724b11cbe39780570d4a4a640f2527b89ae0402698c2ab03c91cbe382806d2526091c9448017005200b49398d31013e02ac0af818702f20244046840b081a04ec397818325291cbe0149273035a1c14949824700d2096c94e804f0e5e4a7c67f8d771ae2034c22d85250c9e0ff493d81268ed320a43b4529f83f6088c6588d6584b601a422a864f14e2083c3c0872b0e9e026405f8cf70a4a349a397cd2f19f2344469d8d3701a602fc3974d318dee0c5c1558d311aca07ec654529d8e0a4a4c12386f725360c5c15582b919cd4a6e0149273005a02ac0c381830816339466f8cdb19de33cc111864f0a4a29c294ad29519c54a661558296a52f027c18952959a2a354c67e8d5f1ab602fc12a806701a61cbe22d85250e5d4a4e37b81bf043d4a462f08390a51f1bdc1558310a51b0a641885279829e49e2945c1f51af54a2693b8d2924de060c67a810d19754a1e38286f704920934941c07125054a1612692838372087a940c40d23d210ac2138dab1b4236e419483a70e4e371493fc4670ad149f642387b68e4f112c029816d01321d343a887270e5a1f4c3dd84770aae0e2a3e4c8490e9d1cbe09387670ed21cac397874f0f92026400383f8a4f71da441487c8a4f31bdc09ac06f0269496e92d813d00da336293bc6f702f20c4a93ac1f51aa149ce0bf92448207036408152718dee0c42937c6f7062549b642d882ea4d71bdc934c0710435499e2138406a3af01cc8eb526590ba20864278820a4c7031c139525d8dee4972930c6f7055a0c4292fc14d026949760708138a4b704ec09e8cd924b300fc046525788ae114c92acdab23d236ca929d24f1a79494602b924f836e0792926c2cb0ddd492e02b81b703cd492635b871b232a1b42923c7070d460db426552458dee490e0378138a48311ac2b451998d6e466291fc0ab062548f61b487938a9e132a39ec73d0f2548ee0e081c30d5948e628792378c661bb236ac4b10fca1b5439dc73b108548d629f81930af11cfe41c873f10b248ce35b871ca40b48143ca4739907a1ce43d3831ea463098c18f522f830e0c4a907c7010af6483c426522d8d9648ae16586f0a4531afc38e5227a3ba00ba912c19b09da15e2911c73f0f4548863d1921f8e7e216490d521d837201040ee521b8d861c7290cc3210542485e3d1878d90b61e3290ac1870629484e2bb92118fbe483e4278804a41b1abc36a520b81fe0a82419c8330d2d1f8641f87e08ec31cec3b05209808a0772903c7dd0fe7216c3f9520590b620e2901c7390f220a82900c7dd0fd3216c3f451ff8dee0bac176828d043147f636384ed23f703fc26d51f98a1a1c8437648078aee125e41e883f100d123624680a1092d47de2eb870d099547d63618307053d47ce35984e3093612ba8f8c01500560dea8f7c1bb03720bba8f6c2ef23d701c40dc821888070cfc20151e980e6119419f840aa3cb479475c83b11d59479e39086f4a3cb1ef475e83b51d550bbe37b82ee8f7b0f1c1d78eb0873701641cd475b8f7a20a43ad51e38be617ec35651e185020a5a8efc0a5015200ba409c701102620fc42851dd837606f435651db80b211941cd51d980e632dc8ebc4670815475602c86ed0d920e8a8e9c0df094d47462a58440a39f1b2437951cd8ab215ea8e5c0d901f106ae2a58444834f06ac04f81a6a393144437a51c78cda1c3a8e2c6410c761b2437887030d59470e06582768b2b211c3e9440380e61194201458d8b2a163438751c1892a027c2b251bf9962149465b51b980e60ce48dc456388be01641e88337073915862b180ab0ac146f60bd8589237711842b251b98846117420151b78e020c7c426884f0f4946d60ed81d3005d46ce35e85050da946c62a9870ea35f14dc1f9865f235b14a438087f32357216c4254217837e085a8d4c6af0da6170c8d3c83b1023213c40847878e021e1c4168852a34b19b48d1c54b0e1d468629b83f30a5d467e299852aa33b120c24580aca3371abc35b86130c2e186433891998da6465e38d91959072464e42d8858a3231abc35d84f30da9463e0748132a31b1a9c34e81e50c25462e8c58c2109ca31028c5c4eb09ee30328c4c6af0d7a1b528c3d18705e20be44c5518793420bd457f518596b20bdc52c518385f20bec516518193420bdc4b2517f8946129401742df84fa0bfc17882dea26b44d489285ed20dd45f62998557093e14a2368c6af0da1) (ReplayFast.packedGroup 6 0x27c0fa82771aed4dfe0d882db044208329bec17b013e07d49bdc2771a2d4de6686817b19ed4d4614d935106024dde37b855d152d4dd61838a96a6e30c1c9a8535d81564dc49ae53738dee2abc1848af4a6e30434689817b1a9e49dc9b7c7171a894db616d830aa5ff028c37b81ad03624bfa9b5c56b0ac14d9e0199366a6d317843435367827a01ea9b2cd63265634f29b1c6871af54d8612c824f1ad118263048686a6bf193c6d8535d8d063542948c2611ac507b605580a70146363c8f4840b1b1a00b419384d7252207b29adc0a7249d494e14c80a724a54d661d6838ca6af17840f353558ae611f29a3c0ab0bf21a1a938d34724e14d4e22d9256a6a31bdc1808a98a69334848f48d1ea68f4d249a3534f8e2e358a9a6c75310521e729a5cd152656344213cc09f017202c4688827919814d260ba81810156043469387170d0634a29a3c17502fe043468d5345813e09da938d25d02fe49c46745343844209ba9a0c45308ae33bc8f48ceca67f35a414d8ce4a5fb02bc0588279197d4a0e97e8afc8f93003c04c87c90e511e0e40087829a5f1bdc69792831aa51d560d8875506160b6c38b86831a1d1d563cd879f106e20043bb875503c202642f0845b0d0a495a99dd33b1a1d4cae0dc932aa67b01540c28104a6770b6c6b15339881635c23d9c8370f654cde3d087bea66b01b437b823704354b169628098a6671d3c04c4595813211f42ca874ca663354c16d8d68a65f01c4949532da6320c92995c6f700e208d410e532985b60832993c533093e155c295532580d2083246cc6af11b14c7e137809f1055497e03786f724bd4c6e17b826906494c361788301063d4c2e680806f0dee4c2c92fc17524bd1e5e4278796a617340492e87990d4a1a6437b930b058605fc189530b9a021e6492e806f0d4a1a6438286f7261a4c7c086930b2636339298fd25d00de1a9434c87050dee345c958931ba5ea036c1648139013e4a4c137829504954c360fd930d052a3442986c10d052a337a680cc9d1a0233fc0fd931a9a0332743cc931f264a34043528699261934063cc82b11a014c9666d810d238633da991c7d926431e843a5531f8dee49dc67b83130306043466d530d858233ec0f8930c8e931e0c4008748a63b031c13c531ba61a3402965c06d018e08fc9655319907a1e9a13cc23f04f11cde39b87d88e631e0c00788010e6149c692e9270a62f33cc38b8cf4a62b1b4c989c7011076213c426477b905a1dea3ccc79925fa4c12986c29519f149c6055818119e61c5c56dc68319e91b56357849d09fe14d436a473b8e761f923ccc79924e2340c37b88c115b5236635b86d28f331e6437b831111b22b6c681522390ba1fd642787f495b71bdc06d92b1026e4c340a68d1b021a32aa3cccadb0dee0c44178827d05c21e6441f87911afe488c8fa81ef052a34ca56dc6f70622340c0378adb1b2a0604988c0db02712b6e56d855d15a520f641f883ca61f1d5404c530d9a064974674530ba562336a984c7ef1016218a3efc84f0fbd4bfe10f8d56a5fb1bdc97f92fca60b1bdc98253078dee28541808a2aa60b4bfc57e53039a1e4c0638b8d0ca5ff0c241808ab6a4470bc49788795863e488c3ca52fd860e2a8297dc6c10ab61c7297ccd8f08aa366297bc61b235149760be925ca5eb01bc37b80db02a604da978c27d06120b8294ac0c525294b8e2318682a4f733f43278d088eff098c93d872f0efe4b8a93dc77f24f64b8e6a181f5195146fe8df8c9ca4f71bdc93d83170efe0ae433f860919ce4abc6c38d8109ae299a957c46f0d0549ee3bf926b0dee02ac0af817f0306061c343929d255e1824188829924f636046c3845704ce09ac6738d0109ae034c952527b944628842ae8d869a5b013c6af8d591a5a05c493d52d9a51a0c5a695c1fb1a554ac606d9272a4b3027c0519258a537111c341477f8efe49bc946c0ab0d0520ae06d92448eff19ec0af926e8ef34b6466d816119b91cce0af8d1502c2058c67e925d19c519e602887530ef2026433c81e08cf7098c33d472d81321f243c0472b908e1dfa33dd28925be07d433d845508b24b8233dd28925be4b8c0fa80bf00a2095439792f1194a01a404c874f0ea21d54395872d0e661e043bb882b251a095494d8269256232c4327867b25e7178495352b18d421a641f791e925c2185c2f692b0a53706c403486a10d32083c3278cb123d2185c94d528d836201a402882550dee0884107864f25c217b494681e0a5e31bdc038821b250e08ec97452ef9ab647a46ac52e3a5be49dc97152ed880e109c206803300f94bae0d885ed03c14ba60f781f519414b9e0f78d10a5cb015408452e383ea327a970ccb123d232ba96fd2df020701540c182ad02054b7e3978ce125be49dc68952df821a328a96ec45508b2352c8f48d48a54b013c04c92a502014b6e42d8794884f01cc8f4840719a2109c6d252d982c605a467b52d7899e30e296acd4b0bda368a969c8490e854b4667d8d090bda47a468351ab8d2e1c048d5882ea59f1c7442cc70123562162966cda5248236d2936c5c30d2e49b440752cb80820232964c8490f014ac637b92b118f14b1e0b0813d013201f4962c74d108e1d02961c6f718ba2cb409089eea4cf117493352c188aa11646d152bf8f7e1cde04c87370ead4af639692bb8ea2026295cc099071a)) (q (ReplayFast.packedGroup 6 0x2643a988290f3a1c5c9bc8d5f05b60c2c14c935b03f634ea13cd27100ba4cbc94e815f009a34a499d817b1b8a495c04c875310521e7418581fb24a508a602e932f0e5e4bfc6bf9271253a057c05580a3009a09e41148d0f1a524cec0bb817b19ea3714069925701321d3c3a88849106e1d9c3dd812b0a4a36cc8f4840b1b560c9c19c84d707160eb46d04229809a49c402e8d7f0e5e4cbc97f8279253a057c114935d0c9e1e6c04c8751106e1eec976c79b0156028c02687170ce64bb40bd8d2123d2102c68f832706720e341d68d1ca5db02ac051804d1b6247a42058da9064e0ce4976479b8f36116c9b7537786ca1772114d29d1a0208a49aecd1502f60c6638b8d5e84530c640af809f01460b6c389871704524d743c088490e9e02643cd936f88b205ec6b25367a3d236c29aec269042108a637b8b2108aa148429380990e9e21243b387810f8a084c108800d001206d40d98221044e08a41fd81252356103409d8093190109e6997929d02be4df468d8d03191a36646ab8d9502ee09e4674809901a61d3c42487670f021f140f6864f0a4a0ffc199812707fa0034095833505f21514388820f05ba4d6611491aa83db057c13c80990ea220dc3dd8d8f03da47a414c8d8d26a3135c9524d7f80ba02ac341872f265e1bdc6bf826915fe2e041038d631aae1c5c6af8185269b04346714d7f80ba4cbc05586830e5e4bfc938815f009a35fc94e86f704da2bfc5c08675267636626bfc31d00ba07ec6bf810d19d14b069608dab08a236ca9a4c74d01314d069338d8e9aff34cc6bf82b126b54bfe9b082531aad0176055868300b94bf66bc85f71ad94b4616d8b1c84f3114c22b8d8f23d2363202ec2790306017444fc89f04be09846a2489f9aa209746cc405d913e09e40bb818325fa028c37b805d1aa234a46cc8dc525a2358c10f81b903e234f2968d2711a1e019c0af804d24ae02643a788490f021d9c055809f01460b6c0d8820d0442496c0928129001600042928db323d2101c2058dab081a0ce49638da119b20eb493387271b71017644f827903064bf4938805d1a9e365468692d11abe0b6c97f845508b235966b28db0a5ff4b446af81b124e23434033815f0156028c02680990e9e1d4442488370f021eec109864f1b6247a42058da9064e0ce42f692eda6b2367a968c0a30dee087c667c1b903e234ea02ec2790306333c02e936f03ea4aae0f88d2e80bb333c938805d19f333ec0fa8cfe999f116c44f927102be02ac051804d199e4c2c67d8cf9253a33f493d80990c9e47a4205875125a2341c1938339106e34143dd935899f349c4675d32b03e233e2667c27902ee060c66787171a35333e22d889f02be0134033809900ba1d34423874104f2060c38b806701461bdc6ab821b266a08849b38ccc99071c5c6ab405d88b6227c0af804d00ce02643a888370f761d3c42487c50f021d9c3a688470e8209e40bb81830156028c64191e9080e102c206832719d60ce423992672556333c02e8cd1027a4bb2667c0671a8e331401b813d00f90176033804d0bda0e3402e83ad258e333a955c04d1a26347c68e85ed26b133ae05180ab04f2060c0bb845b02be013403380990e9e21243b387810f8a320c205832723d21d4441b87bb19d6344c6918d1f07664aaa675c27902ee028c055818308b6057c026806701321d3c42487670f021f146418407081a47a43a688470fa61c5c6c88d8d0ae60ecc23b4c8380ce116c0af86f70f6e1c5c6a292ff191a363c292864f1642083c1fe83ff05aa0b743888cea8f6f1bdc3db8d1a95b7193c590489f84f205dc0c192fd24e21bdc05c80bb016202f467b8d1b1a4e34a468b8cc11a464cd49338d150f6f348416d864f0a4a2c8213cc27901461bdc67087b719c6087c0dc81f119bd1ede13c80ab15b609e4670825725fa33cc9a0889f24e2336c0338c8302be013437b87b719de14943278b210e221c5c16a82dd19d249dc66e80b901321d3c42487670f021f1410783fd07fe33ae333800b06660cd48d58141024d1ede9388cdb00ce057c05580a3009a47a4203840b19da10340158019064e0ce42f68ceb006e0eb41c687b70f76211c41b87af0ea20d5c04c84a9017202c466e8cbd02ae03e297ec27924e21a9434c86f7030e06141648ce919b633840fa81f119ca337c9958ce305b64a3467a92fd03be19cc55052fd84f2061467081f519ca4a349388cdb030e33a40f88cdf2656338c16d889f00ce09740bd8cdd0172057c02692fd19ea1a8434c86f704262cac3c08617109247a43a78cef08aa026297ec18504f233840fa8ce5251a49c466d818719d207c466f932b19c60b6c37b8b2d0d421a6467a86170c9e47a4677489f81461bdc0d681b1043e338a13cc6a50d3203ec086935d26a24dec17e82c904f11e6e22a845926911d569a680988cf3088410d427985360974938815f015601340fa81f104f24de467f8cf926564bf444f875519f909e60f881f5053609740af80ab009a019c9bb8d1704f24d2c0d882db06161e6c3ce883710521ddc33c81e126d234a29bbc29b02f64e049bb9373024215644b5819f15614dde37b937715314e0e3278d56a6fb05ec0c38d1aa6a34d449bdd35d021a027c0fa937d24ee4dea9bec09f04ee35a2418c84f10621a5a9a8d35d021a03ec352869905fa0b249a8937d2703) (q (ReplayFast.packedGroup 6 0x156458c92770b39109e971842699d31bdc038821f003e364a213cdbd084e0964948852502da09e4033804d270e36b406980bd089a02643a6874f0ea2211c42488370fa61d9c3c087bb024a1a0c6d6844d017a029405480a108da368c1d9927119d20832213c52502be109c03984690042102a948d2e32521364e38286f700e2086c10f80ad0372364a948c05504f2109c12c8dbd0d06019c2928dad017a05b4026844d01321d4441b87bb0e9e21243c087670e9a211c3e9805500ba0294050846d1b460ecc938820d19d204940688104a4e301340d6800d03620e349ab8d4a99d304ec3838705044233a40468093008610ea674cdad089a334c03c855908ed109e292815f19d2109c9774279a4e209e467992911b2a043493b8d26a6f74b1403d5379804202b213ccdbd04f11c9e111877e84f309e42929271270e363c08692771a4109e629286f705b61c9c00f801b004202a410f8278a4e349c49488d9525af49846c352918dee0b6c6af8071199f4a4c10f8ccf1a9d49c602a87270a4a32f46dec4690d0532f66c792611b051c9e29286f705b61c9c9bd80712526087c0dc8ce91979364e064824c99d31bdc65fc071043e00b4234840a997b025c6a5472785b61c9a3dbc0c501591c9e97184278a4a017438387050dee057c0398469080e102c206802d064e0ce42228075084e1c9c10f8d188e4f019c05e83b30e4d109e37b8253015a087c0638d5282bf1bdc6ad80712526087c6a581b9012f07c469b405d815649c40af80b1017a017465f8d0b24ce1a0c948405d82be02f405880ab0dee1edc0bc817b012e109c65e868300ba33a46ca8db11b8a0b6c56d4ce980ba32f40af80b1017a02ac04b84270f6e05e437b8ce91642364c38b93789b2732f437b8ce90156057c05e86830f6e05dc67a8db9162e133c2ad8dbf0b222c72674c05d0156057c05e80970d0632f405884270f6e05e40bb82db19d236646c7864f1b7a4b5c6c94dbd8f6e05e4055815f017a025c02e82db1b224e3c6c6405d8156017434187b702f605e49979362997b057c05880bd0156025c21387b702f605e49be8683270a4ce404b87b702f6057c05880bd02ee32f42928da9272204446de539182be02f40bd8db501564e3e04f83d70b22125204bc7b702f605e40bb815f017a02c402e932f0dee4a3404b936327220b6c5908b172726193c9c78730a727371426b8cf4a72336546748d991b22333426b926726f230e204bd28d0f6e05ec0bc815f017a02c405d8d1d271e1cc429280971aed4e3e92787172683335c9338db4a49f33649338db88e634ce46d9409780ba4cbc0af80b1017a1edc0bd8d1902f2347416d8177197a034c946809724e24a7419785251b8a335c3278731263a34ea68ecd951b2233342929340997b4e1c65e926719e134666af8cc71aba14949338d5a9a23135c58b47b782be02e402e87b7251e34623dbc15f017202c466080bd1a46499c690805d265e34549468d290c9e1bdc68d87b705b60cac5908d1d07e210cc58647b782be02e40588cc1017a348c9338d2100ba4cbc68a928d1a52193c04b9271253a029c35286991a361edc16d8d27030a33740698731249e3442398c04d006a06bc3988212a71b33d46cc80d305b604aa9c5cdab1a3e4b04227813d084d4e269478d54a6bf1c5c9af525b9a52366492d82db044204ac004820ca6c74d8c6ab47578eae026299cc7171b61325629c82db0c9e149429383f70422084c1fd8c950e260bec99c538799e6149467753859b8a149492a53819b561c5c6d4479b8f36096412d8d8d0c1236623cdd32f1aae3564304879aa6df1e6c9b74ced9a3e0434676537d9b1a36548f485251b1d4dee97785251abd4de63278d8ea6df355c12d8d98a69b4d3468a45958816165419c8d8a99cf34640868ce6a62f4a749b7812b01a64c5a9b7d33b05b60c629b1c3191ac5493e927829505854d76263851aa6b71034203415fa68a057a9acc09f04dd4d0e02680990ea220dc3dd874f10921e041d68329071a17840f381ad268608329a3c01703cd4ce60da81b30cce46aa976c4d719dd4a4602e932f24e2495e9859253a4f6343a1ffc64f07fd35fe16c82d323551e6e12c92908b2b1d4441b87bb064e00b402683ad26ae0e3213cc40b1ab507b62b9859482bf07b40af8d6902f2060c3cd8d1682bf07b4055815f25461a0c6bd415f80ba4cbc0f68d5304b249c467f82db19164a740af80ab009a1bdc04c874f10921d9c3c087c504f235b48f48d7107ee18246bd864f1642084c10883fb0e2614842938009036a06cc333812519ef0bec8d543f784b20b6c005800d02560fdc1094279a4e20174997929d03da354c12c815f009a02643a888370f7602ac05182791af20ee467b838d064e0cbc99c4cf7815617842f1936284f307b402e93471af609e468b87171aee06143cdc10d19c909e60bd82298e2e35da0f6c0ab0d0635fc938805d265e4a740af804d0e5e4bfc114937d1a36340c6468d991aae36540bb879b19d20264069874f03da212432785250ece1e043e2812b024e0ff41ff82dd05aa1514388800d066a0ccc9ac820e845308a402e932f0e5e4bfc6bf9271253a057c02686f704f21e6c04c92530ea233dc68a883705b62bf43dd864f25d91e6e22a879aa4a705ec6bf805d0e5e4cbc97f822904f249c494e815f009a) (ReplayFast.packedGroup 6 0x15a2695d32f08c2357465ec3b30ac215ac23e44279a7609840b582792682047c2138279197a330e02e92411a9132f602e92411979109e130816b07e3109c03383f11a821ca603886f7043e06e469543f1809a02643a888370f7601742f692d70ad21184948411f80e2019c026809904f2017437b932b266a086c10f8221035a047c9208da30e9e2124394874d108e1d04033804d1a6a334401a83f0823f019c02680990e9e2124394874d108e1d04661803503e2352c662832f023d330e3a788490e521d34423874100ce013469b8cc3065e00cc08fc11f00f54d06130806702d6013404c8751106e1eec02e8d5b1a7e4984945d2411ab1498602e85ed25ae35746e0c4610ad134ee13c92af1ac601c49498d512516349e6b18071252635440f893649a3b34746d1844925c6369268ec45108964b8c6d64ccb84a609746a04c9581a60a6c952427984f2332c64a8d271a3a042669d806702d60b6c0844d3b816202f49a041099b8a096c93091e91b52116402680990ea220dc3bb810926fa35dc69d8d9f8dee19cc5974d3b809a02643a888370f761d3c4248781071a08040fd800d0652370469d820d1b3e06dc2e98049044207729bed1e924c237146d4845904b6013404c874d108e1d4441b87bb0eee042402b874f10921e043e9805d257a36d49be93870bc2079c0d6867304254df6039832726f3102445ec40d08f104266e2825b1b52017402686a10d321bdc6a78617036217b40f088bd05320a6c0848cf29a4f332c64a8d271abd49868f48da9075a0ecc6cf91b91b69349e0398cce992b09e46658dc51b62325405c80bb0162349c6bb8cd724ee365499a8d5f0c9e0b6c37b8b2e9b0b185c6a3c5ed165532566658db1192a34766ca8d1980ba49ba64ac2791996371422a8067009a05ac13080990e9e21243b387810f8a34649978d5f0c9e0b6c64a82130012049268cc2791996371422a806702d6013413080990e9e21243c08d4f1a32357c32782db0362084a68ccccb1a9e09e46e2845500ce05ac0268261013234640fa8d769a3301c43a788490e521d3442387411996019c02686f7266a086c10f8cd7044206b401983f1a73201ec1f8811f823e003a665c27900ba4e5468c8ccb1a8e361405c80b1017a34749bc872e9b0b346413c93951996351c6cc825b00e64d4c0b68067009a02643a68751108e20dc3a087d30f7636143978d6926fa49846c893a71a394e7e11393a49b0b09e49a9806702da34649ca8ccb1a8e366412d804d01321d4441b87bb0e9a211c3e9805d257a4e8c6c8928f1b09351e0b680671a8e09649cf871726a6096402680990ea220dc3dd874d108e1f4c3a091e91b5635ec9308073249e36e49d3c22708ba4e969ad9398a73f1c5c02e92bd26a6013404c8751106e1eec3a688470fa647a46d592611b714b0e05082769a8f02c405e8717249d332e9ca805d2586351c05c80bb016202f468e8ccb26f34af493b8d229a8f346413c92c31b32096c9ca91e926a605b4033804d01321d343a88847106e1f4c9cf8d471b254b7e96f8d429a8f1ddc3dd807300ba1564930937923721174203840b00420c9c0568d47091219cc635539f84f24d4c033816d1a324b0c6cc825b009a02643a888370eee1eec3a688470fa64e548f4805d257a4e7c9d1d1e900ba1bdc93093a1862636329cfd3791b494e7602e86f727370c4c6a2539785320c5a95ec07325794de612d805d009a1bdc6a68d91036217b418b829903c14b0e13c93951a3205b40338717258602c405e924ea58709649a9804d01321d343a88847106e1f4c3dd934f23d236ac039935300ba49846dc92bd88ba033c940d3790815498602683b300e615742ac838b08ee0c9c20684089a33017437b92811a324cbc6ab8317057249dc9a64d559a8a07d46b44d199aaa09e49408d99272a017437b8d1924c20c4c44f526180e61bdc10f802d08121034205845d0372086c110869923d21a8430b935302da019c02680990e9a211c3a087d327324e5c0458559258611ec6a685ed1b4936669448d989aab4a049ca91e904f24d4c0b68067009a358c69f8d5704be346495e875900ba1bdc18b82991a5a338c9308d549997332c9338d72a69f4a2c6a85281a72a09e468c9281265e4d3a68cc07300ba1bdc05780bb016202f468c821f003e02b422e8d73266a3352940c27905fa227c9ca935302da019c02680990e9a211c3a0871725014e66019807ea72f33140f88cc2a50301cc033805d0dee358c10d821f044200b40dc84091a7a1034940803500fe33629cac2790a4a017437b939127270c4c6c753918e2e36ca13ccdbd25c609e29c7cd7703ea353a13cc2790d054b5e224804d065e4b5a9c3c04d25af0ecc1c6427984f236c46da80a508da36a49c88d95199e357c9c392d725414e1e37b805d062e0ecc13c8db1065e1124026938f1b62112405e8067009a1eec41b87510132095c6a792770572349c0869386a72309e42368da907660cbc0528449017a019c026816b199e357c12c80990ea220dc3dd938f871a35ae2f0867e999f1bdc6674ccb817602c46654d47809a1eec1c683ad1a8e07d46b553859aa607d469f5357844a46aa977c7d308f14a460fa8d729b27352465ec1f51ad9109e6b881f51a9509e6971868304f2109c29287070e061bdc23684691b46363c65e938709ae)))) (q (q (ReplayFast.packedGroup 6 0x47c39893870e9e21243e283b300ce1bdc6e28db31aa2349c26683f90bce0b6c6df840f1b8e2c0c1f08da08e630cbc3984389809a112c1d983850d061d4441b87bb034a1d3c42487670e9a211c3e9816b0d321a8430b87bf071201cc45e8406871311cc38187070b3a0ecc2258389270e17b46a793551a251efe23987030e0e167408f86f71b8a34a4693857325a10e2608f806700160cbc1c481271a42064c62741a5870a0e2c1c78327065e2c3496a8db282bf0ecc2258067009a057c6ca8d4502da06946cc889f0bda02643a68751108e20dc3e987bb08fa156c1c741a58896047c033804d08d2363c19781a504f335ac96b41a58f721eec42488370f8a1d441fc8099082a095c66693351aad057e225838508e6019c026816b02be227c2388099034a1efc054805d04f11efe033816b009a02643a788490ece029408f811d262e333c99584d719be07c467041a58ea220dc3dd874f10921d9c3a688470fa605ac05080a50766112c08f806700ba01341c5838f064e002c204812b024e103416d813b08ee349c2b581930bda0694689415f82d602a4052844b00ce017402686f702be346c04c825904ba353c69f84d7043e3384014810482bf11a40b580a50766112c033804d0dee347c04c825904ba057c69f832f266a086c1c58cc504421efc20a93212731347e026874f0ea2212441b87670f7606d41c54d1b88d2112c3a78751109220dc3b387bb036a35ac9c34cc7815209e606c8104836b05ac08f806700160cbc09582db02bd047e02e86f704f206d408f80b9017a0c4c660411f84f2017408f8568998336448de8d1a997b047437b81610ef2346c643c2b9062d2cae8de92771b212c36039840a961707d46a4411f80ba1bdc0da827908d6047c9d0474383ea353208fc05d0dee06d413c8461023e0c4c6c8411f836a09e42338743023e363c9478d82823f2c2c0da827908de366408f86f71b392c2e2238067036a09e42378d99023e096c026812301322c163a688470fa632f23a1c1b504f2047c233805d0dee1d0c9c9827908de1a6423586a10c2e06d46cc805d0dee193c59585ed27351d0e0da827908de366408f825b08ce111c033805d009a1bdc09180990ea220dc3dd8777273a06c42f692d703c24e5c6c7411f84f211bc0da811f0e864cbc3978d568e8709e4237811f036a3664233846b088e1a8434c8617270a0fc40918d9f0dee2cb21f8c3f10e67095412f8d40823f06d408f932f2712355a08fc1b504f211bc6cc846708d611842238067009a1a8434c86170e862c2c582811f266a355c69f927704be498439992be823f06d4666811f24ee05846604b058e0e1c1403a841508822c12585c6f7190d2c1637b8b0d0ce62c2a3a1c1b504f2111c033805d0dee048c0908b050e86047c99a83131aad047e0da827908de36642338447198e047c6624b05836a09e42378d9908ce111c6ad8d4b023f097c08f47438066105403e874310921f5469d41b584f201740da80b9017a2c146c291bd2482347a927c29b1543193c5504d858aaa4b32648c46108d63692582c279036a02e405880bd26fa01b405d936b26ca0b6c057805d0d421a6437b8385252215949ca86831b0a493c30b9267080e348c6a6842b0b0a17b464883e516094e5602b80aca52309e42339290a6fb33548de8cc09b0b0e1435086990dee1a0c30b8d85237a34846948d130c9e351a6c2cdad1b72193c6c2536b9a2e46f46b95365a5fa46f468a933519814bf666a93351ab94a460da80bd016202ec13c86f708c24a2c6d68d7319aa4cd46ae927185b636763278b2e83671d9c3c087c5036536161c286a10d321bdc6c28d4c992b1a0c92a4c91876e0eb46ce41b584f2017493f81b4990b0efc23b442780e6102c19c8021080e1c1495e80ad018e06aa0dac27900ba06d42238568844b0c7457e41b5884e09640b5827900ce017402680990e9e21243b387810f8a06d411281b32482368a112c1b504f2017411285688cfb19f40fa81f925f932060b58067192917ae14d889a844b11ac2378daa836b09e402e8569084e0964033816b009a02643a788490ece1e043e29291036632442f580570ea220dc3dd874d108e1f4c16d82790aaa11846d683b324e2084c1068221036a35c46cf8225071a11e419891ae836b028413941b385b609640b580670dee149c29083f70c9e0fec10988c1042210343338009035e06d40d982210e26049409d82fb00f246ac6408c85008202522f5d2910ce20e14213825900ce05ac02680990e9e21243e287810ece0b6c35086990dee185c2f58c87a5aa2cb22f5c6710d320e14350861705b609640b580670dee149c29083f70c9e0fec1098b2b0422199c00481b1036a06cc2f58125190e33da9a3c85d0e314a4613c936526d6015c213825900ce05ac02680990ea220dc3dd874f10921e043a688470fa60b6c13c805d0dee4a4496b8d3b0bc210341f98415268e2304108856904420284237809119b14d9613c936526d74abc6d95365884e0964033816b009a02643a788490f021d3442387d305b609e4948805d1a760fcc1098569036211bc6a8529180ba15a4945c46108de36e269dc3b326d611da213c279084e017493f442784f20174957842724824b02213cd3b04c205ac13c806700ba013404c874d108e1f4c213932f251634ae6958d3780ba) (q (ReplayFast.packedGroup 6 0x21243e28097265e01742b48109823e019c6e28d5f0212104c6d84595a586025c9978057023e019c0268ce726de02643a788490f8a1efc6ab8d990826363c03985948f7f4b0c04b932f00ae047c08e805d0dee1efc06580ad11721c5c99d47bf8aaa1c5c3df4ce7a5861a0a668d277062e4a3c15c8ce68e2311b46c04413865e0ffa19ac38b00160cbc0808cee8667193c6688b2107fa0ccc19a82dd05aa1c4420884132355349e16d8b229a3f4cbc6af874d108e1f4c6954cf78e2e349a2f4c3f90a8a002406b80d519ee08320dac16b02da36520afcd6b0ea220dc3dd874f10921d9c96b9387036a363a0a1c6af2331025e02e926f012e050c6c880cf023e01742f486831b32057c6c6805923d2346e6c78cc5015933662a291aa998b01c49c1892882bf36646a286a10d320e140af45e9812e050c6c88d45023e1a8434c845f08c6363430b85e91b31050e02e8143088e15a46624407888e01742b2811f023a1c1c9608da500e6101c93391b9237a1604242815d1b364e2c6d383c31355331694d93531b8a116422a93672701050e0a180971a6e047c350869908c211ac237928b192235340afc6170bd1050e0af868319be05ac033804d012e057c341889f0132047c37b8143070a47a46628cd905b64d7c5904cd980b2017438b8db51abe033c1c44cc582d6019c02680990e9e21243e287810ece047c37b8db91a4e495406782db03620fdc1fc88b9025208342068079027608840498cd88287227c04b811f0d421a6430b9381028617a62f68c5c82871d3c42487810ece05ac08f80670dee371464b8db91a4e033c16d81b1164204a4095820d163e1c5492d80d701aa088417d86610bd246ac0a1929519b1057e04b815f113e33149c0845f1b6a1c5c6dc4cc58d421a641c2861719be05ac033804d01321d4441b8777014a047c37b8cc50bda2c7c16d83090e2e357c95981e0998b05ac033804d01321d3c42487c50f021d9c08f86f71b8a325c6dc8d2708ba4e4416d81b107ee2c84094812b041a32561fc86490ca21c542a280d701aa33da0afc16b012e019c02e804d08d2118c2368dad1b6a35346d2825d01321d4441b87bb1ad64ab46638cf0812f1cc404b8d4502be01742b4811f00ce11ac23784671b1a36646c785ed065e4b5c6688c4f8f722c0e42487c4812f025c398c4470896113c2248c94812f057c02e80970ad10e2603880ac834b01cc203409782d6057c08f8067009a11ac2378467113e02643a6874f108e21243e987c5012e35246a58d51065e2c0c69d409780ce05ac02680990e9e21243e287810ece1a6423786a108d6185c23380a9023e025c6d18389034a0fe204bc06702d6013404c874f10921d9c08f805d0dee025c16d812b163e034406985ed020a33d204bc06702d6013404c8751106e1eec69393410bda4cac96b809682bf11cc08f8067009a057c3988cd7189e36546a28d8d02da47a46c78683113e366404c874f10921d9c3e28cc519a1335e22684491ac9313e398815f0d06227c9c08cdf23d2019c0b5804d01321d3c42487c5023e313c68d8cd71a3e05ac033811f0e9e21243b382db0256034402c805d020a4e3268dc3a500b2019c0b5804d01321d4441b87770e9e21243b3811f064e002c006839d1a3604aa627d1e90e9e21243e2876702d6047c0338c4f1a6a0b6c094813b1a3e017469987be9a6b47a466bc74f10921f1408f806719ae349a627c74f10921d9c3a688470fa605ac08f806700ba002c095812703e20b6c09d8c4f1a67032c0d1473182be047c033804d014a111c3988d95191a36340b691e908da363c44f8d9901321d343a7884710921d043b387810f8a3344002800b001a0ccc19a812b024e0bd46998d5705ba193c10783fd0e22199c20891aa9a671bdc99a821b199a088420a807e99a30ffc1fc8d57082a4cd46664cc5a3d2363c08f80670e0e1c14193800b0656049c6c581f903e204ec6cb8d3307aa174c02492cb08820df2398c44702be047c033804d02d61cc444f80990e9e21243e2938123d233446628cd71a3f0ffc99c4cd78e2e36c46af83f9266a105466b4cc582be013408f8731088e019c0b5889f01324e043a788490ece337c66283a50ea220dc3bb80a9064e002c006812b073e346e2f0830903c133463a788490f021d9c0b5806724aa349c1fb8cd099bf353c667c7171aa133168f4874f10921f146628ccf19a31d3c42487c50ece05ac22380a1014a047c03392551a4e0fe416d840d081e10540948da119b204ec021808e999f111c052811f00ce1c5c6678db107fe357a662c74f10921d9c3a688470fa605ac22380a1023e019c02e800b0256049c0f882db0276068c627d34b032611f2398c16b088e029403386f708d211b46d18d4904ba02643a6874f108e21243a087670f021f141c483f9000a0fdc6ac933504363344110807e8713097405080a500ce103420784151b36334499a80431ab24dfc04841a582d6019c1fb8d5903e24cac69a415f80ce013422583b302be1a0c44f83891b2a05b404c874d0ea2211c41b87d30f7611f42ad81a48713057c341889f0766112c033805d009a05ac04c8751106e1eec0d2838901961cc445ec07325011cc63a888370f761d3c42487c5070a112c08f80670e624e1c45e92d50bda0fe4581c3ff082a34fc99a8cc4917b1d4441b87bb0896) (ReplayFast.packedGroup 6 0x8a406a87428453035404b811f00ba35cc16e82291af61cbc6a083351ada4a7c22f8ce91aa6193c0fc8d7907b201845d943358e5e35046bd86a10d321c1437b83850bda185c62d8b1f03e234bc102864f040e35c4537926704910b7604b822901aa35cc1f884611a6d08a604b80d525c635ca06ac73101a9057e16d829b1531035604b80d504521cbc0af82d583ea4b7a0afc15f012e0354114872f2512364c6a092ab23d235c408f82d4845303540af811f00ba1044114932f05ba0cd4213c7170f7d0cd606a8229265e047c0af82dd023a0cd2114c22904f208a40af84270e2e07d46618d4e884f035493a8228882303540af811f08224cbc21382dd9b3236346ab91e905b9109e99780d502be047c08e856508d6109a2b2c6f71a4e3562208c22904f2047c0af80d5082211ac0fa8cde88e31c5c6a744278f361c5c19ad33b066910463508699084e36aa114c09701aa057c6b48d6d1af6104469b82288823025c235822881ab057c02e86f701aa0c5c238868305561c421c7c46d0d0503560af8097023e019c02686f7071e1594997868325fe11bc234846d036a323c6d18da91b1a356404c82db0e9e2c8442486490ca21c543b387810f8a0fdc09583f90012035c06a841126ae08322b2c15f08e30e3c341846d16150e3e04b8d6d08da182433e8d4082bf025c08f86a10d320e141c7815f0e5e4a24213c61708e1057e0af805d0b2a0e3c213932f26de047c0af83b300ce013404c874d0e9e211c42487d30f8a15946cc8d57082624b423c935b1b1d15961c78427265e4dbc033804d01321d3442387d302be0ecc02e85650bd30b6c19a45659ac611f438b856b0aca357a213c097071e057c08f83850d321a8430b805d0ad20fc4238927487e335a41148d7a871f057c341433185b609e60fa8d4482bf025c08f83f1265e057c397827902d606d46cc8d5708ce0b766c782d58c9e317a13cc11f012e0fc4997815f0e5e4dbc1d98067009a02643a68751108e20dc3e987bb04f20cd416d82dd05aa36646468c5f08fa11e432686470ce614f49c3838f0d820cc48d54335823e0cce37b8b2284f3355c6b18c5f0e2e19cc6af92d708ce356a0afc3f100ba1bdc237815f036a321c950415f88d211bc1f8932f0766025c08f805d009a1bdc0af831705320aac15c833304f2093c2138c3904122c5a13cc3b300ce013404c8751106e1eec3ac83351b0e09e497644279aee135c6724333870a357c6ad8ce3065e34b426b875d266e0e2a0afc469012e019c026833308d20fc4997809700ce01346ab8d5304a6057a1f8c385023e1a8434c84270c2e0fc40b58d9908e3317c3398c5c87e3025c213847100ce017402686f701320fc43a888370eee17a418b928905324bac96f45e9812e109c23883f1040a019c0268099023e17a439981f5160a353a399c3850d321a8430b86f71a824cc46bd85ed163d17a604b85e903ea333c6a245e99ad21c5c6bd4471913e1ccc94443f1812e029437b8473084e4e1410f802d070a019c02680990e9a211c3e985e915b611c41f8927495b70ecc9bc4427812e11bc213816d271d109e02e86f70626109a13cc067009a02643a888370f7609e22f4d2ab1a81109e23480971aaa025c033804d1996057a199d36102bf057c04c4097823e017404b8057265e0ccc22385e915b61a0c9a98c831b32115421380cf015a19d44944c83a6a6047c02e879b165749042034adb8bd2111c1c2845108ae109c95e86832581109e6da8dad084e15922f4c4470896113c2248cd724aa159430484271b450cce04b805d066617a40b58cbd24ee2cac0da45e98666025c9978057023e047402e87070dee17a456d9277062e0ae4668868325124d3464180cf257a02b4036892902ba193c43b8d21027a334a668cc8308be33b2641cd23021a33c256dc5e90666025c9978057023e0174648868319b22b6c6688c8299b336446cc80cf257a346a668c6f719a1320e6418d629923324464b8cd919ce1c5c3cd4ce79b22117c6c64cd9992e36e422f8daa992f118c2368da48bd334641998097265e047c033805d009a17a4341936f01321d3c42487c5192e34ac04b83330bd21a0c02b811f00ba1bdc67b8cd185b622e438b80ad019e36e22f4c333012e4cbc033804d0bd2324c9b7809919a236442308d9499a31d3c42487c50666324c04b932f023e019c68f810908c2119c94584131b59324e23784631b6917a61998097265e047c033805d009a17a49b780990e9e21243e28c93192f355c6c88d99257a104c6c74c9380ce013404c874f10921f143c0876701420ccc04b8057023e1bdc67b82db16424d0c09581290e2e1c546d0800b0012035c06a8c971b7246e4106939105f619843288cd907f117a603386f708d2118c6d68d9119263574197825905b60264590874f0c92194438a88490ece1e043e2812b0bd204a2199c09700ba4b0c199816b197a49dc2cac56903690cce199809700ba1bdc6684333a586025c02e859506661a0c56d8d952482363256dd32f023e01743dfc5690f371bdc6d48d5f1b8a47a416d8adb1b610cce033804d2586025c2ca879b01321d3c42487c5265e047c37b8ce70f7e32346ab8d991b1a47a41998d8e8b2b4b0c04b932f023e019c02e804d0b2a1a0c9b780990e9e21243e28d2b1aae36646ca84130aca109c6c74d2b8e9e))) (q (ReplayFast.packedGroup 6 0x115401c813d016625d496383f312e10b5619a84130d4a1a6416482d488274a3406a44118e061c1c2ce800b0dee46fc65b8cb3193e15cc58e440b81aa02ac34182dc87ef0b6c55042d580160b5465243f1801632ea19ac0d501561a0c0c282dc81ab0354095c00b1939035606a811f801632aa06ac06701aa1bdc08f8071043e007c10d8221266a4cac0b5833507e2002c0958cb087e3033c22f80ac8257002c65d84551946014409543358dee047c038821f003e4cac99a821b04420354033816b06690b4e16c82d30e2646aa19ad2c1256a002c658812b05ba0c66067846101590b760058cbb05a31c5c65b40d580163274341846d0016035465541b589ae2f6206ac06701aa4b8c08f80710dee086c110933526564ad468e800b196204ae0058ca31966328464c825d0072105405b8129a58a01fa06ac1291a064abc06a4129a55e06d208fc00b023e04a409582d1063232ac16e8db30e2e49046d842dd8d4a1a6416e4319801632ac34c81290d42185c168812b0d4a047c16486f705b60c646a58cef1b664b5414d8a9e86330b44094812b0d4a1a6408f82dd85920b5216bc969060e25e216ac2db00161bdc6518c9b249e32ea168c12902561a9434c811f0592355c6ad8d3f19c6358c14d82d124820c62168cd6319121a8434c86f71ab2185c1f88a9f15b22b9416c82d30a4e1484389864b0c8a46aa094c00b025232720afc71505a20b5c28e4129823e025c95786a50d320b2400586f71946326c65591bf02bd047e04b811f025204ae9298d008253002c35086990dee328c6558cb119760b6c3278b21237e490430b8d47195d01763e287810ece14940058ca3195631fc0d882db07ee084c02e812b192a04a208fccc70d0504260058c9f018232ca04bc00b194901761068009036204ac6a585251a9d002e68c800b00ba1bdc08f81090016017404b833500ae4cbc16a8dbd05ba49fc06a42dda3d201cc1f7800b00ba1bdc16e92551a0e04e4015840b08ce109a16ec07300ba1bdc2089311001601740268cff19b64a7468780bb08b202643a888370f760b745868327067234141d6838b09ae15a4686441180ba497416e8b0d0056041219ac109012e01cc02e86f7082204e4015841308150b7623382dc812f025c2388109066a1042238d32f066a11c2203c40719e9148e6b88d530c9e35ea28ec5230a3a46aa04bc0970d0510460058cf8812f042402e86f7014a4c4404b42d5a6c24bfc6a94097801611bc06a846305aa11b42238cff1a12342c6838253012d0426005805d0dee042408f43358dee01bc2084109866a01742b4810900ba20ac16e44718016495a213c7171ac90cd6052810900ba1bdc988833488271bdc052841180ba4c42203c64f19c50ffe04c874d108e4bba1f8cd630bda34fa19ac00b2616343c19a932f07e10cd60058d0f261633ec19a83f1a4f6119c9804335801633aa16ec00b26050426005805d0dee042408fc11f1a05042697182d502121a0a16ac00b00ba02e405880bd1a46335493c8d0a8213002c23780d508da11a422380a502120964971805d0dee0b5416e93111a150b76005805d0dee025c9888d0885ab002c02e86f72622341a084d2e30016017437b8109265e33f408fc06f26210426341833500160294234846f08da0b54084811f01aa097416e4335816202f497e42dd80d6111c005804d01321d4441b87bb012e342c6498d6b24ba4ab467841098016017437b8d070212356216ac00b00ba1bdc67d81091a7d047e005805d0dee34246ad8109a55204e206ac16f02e633cc92e8d0c812f35ac02fc04d00d64afc96b400b80be025c00580d502124a24397822903ea4b7206ac00b012e047c37b82dd02124d4c11482d501aa0b6c59086751b8a46f46948333863a2bd206ac00b02124d4c06a92f91b3236548f48459080d0cc69b8937285bb002c06a809700ba04249a9822905ba116422a8b2b1ac90b766b18071252649d216ac00b26a603546dc8db508b2115420391e91b5908a69518d7a82134a6c005c0970452002c084872f05a909e68f486168213002c06a805d0dee0c5c1148109049e0fc4971829900ce353415c868319e2325c64980d302d24d42084c22901aa4b8c6ae807125261d0a005c22901aa025c08f8067009a0cd413c932f25fe02643a788490ece1e043e282dd02120ccc1988d911b3236348f48d8f198a193c1ff83fd001600342068127041e04ec1108227199a0324049433382120b7406a833500ce0134114809704f24cbc97f80990e9e21243e2874d108e1d0408f83331b2236642098d8f00e6499c22e939f19990cce2f4810886630b6c199410985ba035413c932f023e01746b18d57021232442134109821209e416e805d265e15a49b1410984f24cbc06a8d5d1aae0b746b1833500ce0134114809725fe02643a788490f8a118438b810885bb035419a8067009a08a404b8279265e4bfc04c874f10921e043b382dd0662364423186870bf208046cb433181aa047c03386f705b622e40958129001204ec1068221044e088c9718cd51a721a0c02280a101190b769978d5d08c61a1c2fc82011ac109e6114827906620b741f88d51198611c2198c2dd04520e1420883310d321a8430b8097023e1bdc5908b1f0ce64d3a208c22907e21ca469f43f183ea08a219ac16b02c233040da42dda5c6) (q (ReplayFast.packedGroup 6 0x1e223bec7ad0ef91dc63d687708ec71eb43b14777901620223bac80b0ff51dbe40587ee8ecf202c3f2476590161f023aec80b0edd1d6641688248ea720b440e4751905a205238ac85b0e291d3e42d881e89431e84250474d8f421f623a1c7a10f691c4e42487128e6b21243d8470190ae1c02399c8550e011cc642687008e5b212c380472990a61c02392c8510e011a5e41a86968e2b20bc34b45478ffa151a389c7ff0a8d12863ed84a0801f1cd400747118e4a003a33ec6c9247102560368094812301b404841e580ae0792202c07308091026039840883d3015c0f441e780ae079a0f5c05703d5087e038821e843301c410c421780e2085a10ec07104390bae37b82ea873b01641ce410b80aa042a047c06d011d0236036808c812701b4049410580aa0412176c6f705d90ba637b82e88cf301bc8c7413380de04ca098c06f026104de0378136873f01641cf43a180b20e82328c3ef02bd078603881e08c9b002c970464b867e476a324c00b196d191e0058cb48c8b002c6594609801632ba2f4c00b195916560058ca28acb002c65045278016326a291c00b193114860058cb88a3b002c63f44718cd21c3a213c17725c9041e02a81068827015406c8106882310dc2c64407818a068a1fbc66d048d0fd6336843a8747164c387431980b20e8a16ec17b0ad10b4e066849085a320043cf42298ab629720d7c7a10f99057e02e86f702734d1418940d5908e1d9202ec05d0361026603280b5045a00e403d405d80ba497c0058cab001632c404c80d5265e01740058ca7193e0c740058ca5194e31fc38286f725ea036c64c8249248a089c9838a2303022814324865102be32da06ac0990016328c653829525d102668e1811f01aa015c02e800b196204e465d809905a201bc0c083188133002c9978ca50c9e115412c925d1936013c64f816500d632cc08480990e9e21243c087c5263e0884107800d035e0fec6508415263a326209cc00b193e0594035932f00ae01bc37b822525c60b7416985e10d0e079c05580290271078637b821e81ab017492f80d48363002c65440d5823e017492e86a50d320b2408e879924ba01bc00586f7194632c464f8c9b04ba059414d80d51976193c652821f005249140c082d081ab01ac028800b0dee4b8c6598109089202643a888370eee35ac0f081ad0362087c652405d8256047c1fa82db01aa0174997800b0e0a1bdc6538229080e2bd41348a0d1952091c0db83f6880f002c95791be8453002c658822919750fde0058225195e015c37b81e505624abc64d91bf1a2232da1fac05d265e025a06ad1c301a90cc60bb80ac85bb17e433f421b836e07720d9c09f014215a206ac11f01aa01740d9800b1976002c997821a83674abc0d942d3801632940848cb3195e32e412c844900a60cbc1d892b88367002c65581b305b909b639682128367017499792e30365089623686088367002c65282db08210176095811f00ba03560058cb080bb002c651806702d60354665805d036608948de83f104da0cd4169805108aa46f494c80990ea220dc3dd8331018a002c8de8cb300a211540bd9241195e06a419785ed071a16141d78cb48663002c65987070e0a1bdc64c8441082a0c04587426d80ba09b2169c07100161bdc65180510f16088410e81b925d109b61f882298016086e37b92711949083623586168367017406a8ccb02d6019c35286990dee06cc051820d1a9635c46d98d2100a20c7405f93911b6206141648cef260a0a6c54782db0cea356c33c826c841b06cc05180d500ba1bdc11281850452086c106823b05a6344c9738d1685a70884352869905920cc4665816b00ce0b4c18e80bf260a0fd41fb8ce1009e09b21fbc05104d90b4e352869905921bdc6a08c8b1af64cfc16982d586022a8a169c3310a42149c37b82d3260908a635286990592332c37b822905aa344c68a8d2919ba0a6c1fb42d586621484293816b00ce1bdc18e80bf260a0fd4203804f01321d4c414879d05aa193c3258645191234fc14d8c81151e1b046bf42d582d635446b1829b26d908a637b852326624a0a0d9c0d500ba332c0b580670366352c6b88db31a420c7411493911b620b5410642299ae2348418e86f71ab60b6c57f41b381aa01740d98335044a0834114840b8016327a169c64b0c8a0b4c547422999960c7411485691aa21a8434c846b0c2e4a9a114c31d02d6019c11482d58ad2014403886f708c2086c110823b1a6207bc69c422980e21bdc10d823b03de34f2112c05d05b9083603887050dee4a1410d41b381aa01740d9800b0dee32ec6528c9f0c9e0b6c11241b399961bdc2918d411aa64cc41148d7b117e2c8457e8717060e06cc6bb88490eea49049758d6c80bb035402e83350dee01c410f81b900164ba4651405da51a002c65880d5041a0b5404b833505b646f406a8ccb02d6019c00586f7194646fc65b805108a60174424874f013209ac57a42d5841a118c2b482d4866b002c65343338ea6026216ac0d500161bdc6528ca7193e46fc16d8332841b0354665816b00ce002c6518cb3194a329c02880c308920b6c0d880990e9e21243c0820d0442089c64c929505b61044237856881ab04ac08f800b1962104c44f80d50e0e1a9434c83350592102c0bd82d526564cd40ae80670016328c64d8cbb193e328464c80510536) (ReplayFast.packedGroup 6 0x57401f80909af316bc6bc4d978a6615642944d958cda022c1244d9386c20dc40174d918cca0bdc0e682690465363e1838cf89b1b010c04a4d8ba1ea3a3c1d690fe9b0f391c82d83ad20b9361633985f09b073cc4824829b2159360684f8efd044e42e26bfc7dd0fd2136a40ec07300da009c009881d087935ee2a18d389af318c42eb4d778bb21aa414b4d73839a171a6b8c0ff1e8924962ad855d124932ce1a58cb29adb029404d84949ad300940f24d6599ee15e218bc0a3062d358e24285a09ac31aa40ee82969abf1d9c2574d5d8a82353a34bc7670d2d356e2a984409ab31cc46abc83b0dad35563ef84b09aa701b40388d2d8cd634b26a8c50b0995353e64287249a9b08ac1118ef09a973b74113900a9a93169c2e14c958a7632526a3c725107a326264ac6af09ee1ccc3928767192935161f985289a8313e469fc49d096134f627685571ed134ee363920a9a73126c27384b09a6f008c00980f89a6b0fcc32b4d3381f60a82698c2491a5f026c13b4d2d83ae092a42cc8590e3534ae4a28661112d349e35e8d269a53480c42f4d278542483439e88449a4712542204d218ab214aa68fc73b0961347601180a30215326e64d8724997332e42574c8d8d5e323268dc1bf03cd346633086730e62217468441c5838a071c3564d178d5a071c1774d158fea20142bc4d138ace027c2494d118b0a159a687c0cb04dd343603584530f31342e1009066826305fc17281309a131afc38d44298a9610a43874d0788da0e82682c2351a0706e410e4d01805633c48bf80f899ff189c5e24cfd8c42186c5e04cfba34e1b4a67cc2f7064117162d385c49207012441248e599f223941a8890299f30d4c1a688f099031abc3a4d18905ee4c4a348c7e110450a96911852a853b3d8c7b285e51e4d084e14e86910549048e113807b0e924c92006c16901a60492003c4550c9e096c05b841500fa1d04395878b07f60ff4003800d1902048c1094cf78eee1cca67ac4371985039e073924299e701240174cf18b6a33be36686ac99db1774334866b012933ae0be80e1021533a632a82fd19cf0814174455f8abe19d438c4ce5a3261c62671c1df20b133864bf82f915e1337e2d285c299bb126c27084b099ab126c66a4cdb8b4a49b266cc57919af1ddc4314cd589c24bec2588cd38fc2217a668c7210a921c3a667c5490995333635b86d499970bf497d4cc78d321c3a662c4cb0d4e175a1c1ccb9096d0de61bc80190705330e06480909983010c215833906f532f6376869b0bb132ee35485dc99731d9c3994cb78e421c3a644c65d191132d63ef88110b821a4c2574cb38fc212ba658c6a70bb2175c024833b06f532be1b985dc995b0bf41754cab8eba1cca654c7df0ab6329e4028576994b0db48fb4ca38b6600ba650c5590a59327e3b388432419327624e87f719371f842584c998d6e483264bc3590e6a1f5264ac83d09621a3c9064c938b6616c401741498a7e0522648c4f7096114be29a852e991f4c641904c8da6261b42645c28105d13226035806919050526033806505f206540a44c878fee321641e920c9907169c32b452f893a14ba640c06b08aa1e623dbc06d0f6d31fe19b83d3073530e6021808e965706945868339035505be0b78169165505be0b78f0b02e23e2a0b7c16f02d605cc7864b2b82da05ac7a84b21a5a61ee2168c253063a4c3c168830a963f02d420c803b02512c7658b90cd0786431258bc3ad076e4322585c4630d012c1633684428b3f028434145998b3e1c2c2cc4af581b605d40a6813095cb163c3874adb82f206a256cc0d91543060c0824a99830e159a506c3e30821181606782728bff00ac06e80df063217fc30286ac92eb036408248bf8aa21c3a44fc0d92679216e1a183410d5909b6034825905b609b242bc58d034d21563e1837a8f3b1e743fb852890a71274294485184fe0a5a427c0cf04ed21362358318909711343cc4849818e09da423d217063d0cc602a8330907f00fc04648378196124241ac54f0e1d20ce18a882f850e0bba416c0f901ba0a5a414c329071520963e1837e903f11ac1cd481d86fe19a48e8481588be0e6a203c0c5080d090e121870e901703240ad8435011d202619b837a8ee700b41be419d8ee60672400c33706311ffe14082ee8ffb0ca41c647fb88be0c623f7c7890e011fb619b83d506fd1f963e984768fb7174c1bf47d983064b923e6c0c9086602423e2c7010f120c823e1c33d06761ab23e0c16d0f311efe39987770aed1046375863e880f12542088490858f055c20342bf857e1a7c163412980ca04a202fc45100bd1ef603493288f7702f464247b58c3247923d8c44b270d1eb603293988f57002c8df47a187921ef22e2c6b10b890496033812480ff019403f420f80d2083a093c067024d0e36029838c80f7019403d43fb80d60fea1c5c05307150e4602983908203013c08043f980d60fe21fec06b07f901f6032807c8103019404044b38d6612ca25bc6b3096d12d635984b489631acc258421380d2084a369c6af0da51b5e35786d6895f1acc257421180d208423cfd1832301171e35885c68b831ac42e045c38d62170a3cec83f10651e6e41f87ec8f2320fc3c8475f907e1d7a398c84f0e611e1642787848edb213c3b64799908e4d22388c8470e211e2e42387c28f131eb43d547818f5a))))) (q (q (q (ReplayFast.packedGroup 6 0x16424a902a9f9f18541d2889d26ba235c7e782951ec93f3e054809d092a40a230ac615076e3d9446b83a50152027402b8495210e0a540f8902e8c2b140c46b83a50152027402c849522ad184630a869b0c213d9646b8f6511ae0e94054809d1f9e016446b83a5015202741db849521ed3d961d2889d00b2146c2638f651edd3cfe79f810d1f753f3e24a91069edf43dc78bc3ad21dd1f6e01080110fb5235e46b83c9074a227405480a70a32159c8bd4f0f821a3f3a6fcc6b70e31235e281805911ae3ab41d28df8926319b4045844491af22741d783b1074e252436b883b0fbe235c48a853b096d235e46b889d075e11d448283a707660e946fc89311d4937e644e851892630dcc32048d7913a0ec41d783a707660e94761935d1d4d233e180923291930cbc1fc48ad80ae395471e81ef1cf12276053809d115a3c3c44e86eb1192233c0d488d707660e9c2638e8091af1bac8df48cf813a016402b88cf20ba09dc87a48cf874a027402b802100220ecc1d38e471d020dfc2e982772355233693d8e82919349b4787889d0dd6232431988af00ae015446688cf11ae03fc0ef8f24919b029c04e81a900ae01544669223033603fc4988f24919b015c02a8f9d1e2603fc8f248c9814e02740d48f0f113a1bac02b8055119222847ce8f1305360c547dc48ab80b23a0c1d88e8c913b3c3c93c889d119a03fc455850f24fd22ae44e88cd01fe37e40868f0f09be22b423980590a260f9c1a588ab1e2e49b44514f17893612cc6bfc7df100a246a455d26d1155246e29d8578919b37e444e810d24f23c3c26f88ad08e60164475891b0a1e0f9c485834b0a7615e490884b6913b49e4053809d03523c3c26f88ad08e6016444e8f171192143c1f388cd0696488c363849b1afe12ca78bc0a9014e015478b489d814e02740d480a900aa227478bc5671e2d37e67b78055014e02a42b38df89edf4a0407f88cf12363dbc9275281814e02740d480a9113a159c712489da4da227293cc0a7115a02a42b392789ae719946b9527fa4da228293dc3b3077e43b2590cb2100f949e602c927722ca0f2c757527787660ec47635275876643ea937c66b0e1d3c3e7b780a7013a06a49378f0f00aa49c67b4810d1fcd49be7878f6f1d8145ee02c8ec10766457a8b3c49b095d3c3e787916703ea044c088917aa4db1b2c1659198a2f7029c04e81a900aa09dc78851679e1e22b423980a7013a016402a9167059606a48bd8df31bca0ebc2ba88c9126218cc1f5517b814e02740d48f0f22f6043c14a8e1103de09dc70a4f0f814e027402b805503523c3c6f4810f1c253c3e02b80550222044c7874f1b89a23c6a7f9cff303f64132828c05900ae0ebc1e48e4c9fef015c7288ff703f64142933c1ef03e239da456cf6f1159498617e82c8a4bf3c8471d810d1f29485e02b80551ca63e7e794810d1f3d3cae02b80551c52044478d48ad915a3cac8b7921724aa015c84681f524bb213c86a4f2b915a485c02a925d1ece495402a80571e5607d44278f38926322ac0ef8930a4bb22b490b811124a9496e42790cea4ab016402a8ec11bf2134475752179236485c467924f814e02740cd81a91c49485e48d88cf242e029c04e8055033606a478b5217915a233c48d80a7013a06a40cd81111fcd479648f81df114945ee05480a700aa459c8bd81110ace3d128bdc0a9014e159c88751678152029c2b38e8a9f433a240878dec915b22b47b7c0a9014e159a6b8c10d1f8522b6456925b115a02a404e86eb1ae23dbc24a8eba9edf3dbc08691e49edf016402a8f6f1ec23c5c1dc88c89ae3029c04e81a8915b029c054856724ba01548b38fa1249e49544568d71123d3e8605380a90ace49747d0805522f637e40fc8f6ea2f7029c054856724ba45ec76380a70152159c7d0809d04ee485a8bdc0a7013a04340d491e49f43029c04e805700aa3954795810d03523e828b3c0a900b2015c2f08685212b459c84990810bc642528b3d17b22ca17948b3517b8bce17b48bd525d8dd60f8c884525b9eca442292bd0fb0bda445a92ac0a900b2015c36492538d061852927c0a700ae015415f86cb058a0a1c1895241860e486c91cc31f11df1e24432489d9156066c44e48c991de066c46452239236066c4675219885e1c3a90bc1f303ee0a54716520b9c2607dc70a5203813a09da8fbc1f904023e6a8f2c0571f4238940fc8fea921f08d413748cd921e066c46651db9fee07e471c51bf80b201547a08e83021a3ef28d5ce2f03de39aa804c1f503e2402265dc66b03ae32ec14b519980ae015413f82c4a31f07c475e51838b5e184a8c0c0591d0607c480c50f580b23a0c7c5c1f521613d96054809d09293d8e0b4816b24313c3635386ab03913bc60be81049dbb15442654dc78892103c6e2c3f906ae1f1e3d987c68f7b11b41ce476b9f6a07d47d14125815602840d4412381421a1a004d23b03c9000616d82270ed60494000800902451dae3b587690f061d1c3de800300f5048e12781229b7f0d1c3564dbd808e0df41c084c707d536e60cd8db5991e1b5a6d9c7e10f4d36c626384449b5b1d643fc4dab820a0b226d4c05703ce00940564da78dee1c3a6d2c6b90da136763318d9c8ff70fa43fd83ec9b47143c91e4da18b4e17026cfc54d0b3936761a786270b81366e0bc838899ab14ec66a4d998e1a) (ReplayFast.packedGroup 6 0x3ac402c8e9f1eb6376401d80b30c12059c0c585551ebe163c7874f5f80b2376474f859d1d561c2420d844512093d6e37580590c12062c2aa8df50b3a1c248284df58b1e37d27acc0590c120e941de8eab0b1e3d646ec8df59bea1c3a7acc059077a3aac2c7860902ce0e94059803b1e1f1c3c054809d00b2012c00f8491081a19b421282191d52398c22982570252089c1398e708b0f18542618061006a161c7874df58152027421b8490923b01546f883a71be923fe1d8907691fb0e9447e47ab8aaa02a40538055004200742938b0d248a135c3d589188b0b1c2438685850b3911c600e80110dd61c842868ea70a42242c07c8351069a153448e847111fd3c3e1d280550a4e37c41d383ab1bea37ec2c5858f0dd63c3a7abc061098618541d2805900ae39347238e4b074e0eac7288e570b16163c37580570b2a3c3e3878585815202742c24ae5845a01fa456c6eb22f51cde2d785d6898718541d280210022130c263837a8987130c30a83a5004200442638fd106fe0a5439b85d90dd6145a39bc4c70d4222b223dc73708f522b645686e90a2d22ae10382de8fb71cec36b44c38fb60e9426181b10c2a02a404e84951fca2b923edc615098e0e9402b8f0f11563a1c83083b922161f6c0f8901a915700d478783a5098606c430a8555076622ac7ad8f570b3a1b9428b4f5783623d5c7ac870e9e1f016478790f69eb70084008837b115a164c7acc6e50a353c3e02c8f5b1d05130e1d286150362130c3858f0e9e533ca474183c321d93ca61db83a91d013c1635d920c911b0074008854d0a9203e230ad203006a015430a888d076e3c1479481f51e6d3ca601a858711193c1602b80550b0e3ca2446c03500b2015c02a8f0520fe22347934f05a406185402c80551e0a07d479a4f05806a480c02c8f05111a4332782c1f50c293c060fa90b48c2b00d402c80550c2a3ab42c38df6962f39dc0fb8ec28c2b185401a4921876a0f0474f461580b2015430a8df3111b133c4904615899a24822c3c4d71241160e2c1913b079a44fa2c1c3c3078a45822bfc3ad07720edc8a64429876e0ecc1dc9170806b0e9430a85831ec2161c01a83b3075a0edc2bf8429111a470c2d0488d874a0ecc1d683b70afe161c00580a9013a44f4248457fa3ca452c2bf914488533d8401a86150b06161c21483b7075a002c1d280a9013a015c02a804b003e1c3c7f2914b1eb241e458b85891ede02ec1288fd3092245040b1840d0cda10dc22882191e023f3c8524429876e0ecc02b908703ea434a01ac6150b063d842c3805920563d9401a83c91ece43da01acf6500b2235c00583a500aa012c010801121f23d7c8ab83bf017a44ec8f282950b4240b401a870f0b9e470c1be90cd081a10a4336843904a245447828449111940ae7b0858300b240ac02b907f21f207c49274fe5815202747f2502b9ec20f0c30a8583205615fc2c3800b074a02a404e8059092242048468b1d227b471c139508d80b2015c0fa90749f9f00cc7e75081813a0e9405484910c2a160c7b0902b0afe161c218800b0e1d40ae2c3800b074a02a404e805922be0f0c1e4913d22b2451c815458780b2420484692550b0e496a92ac0592406432c1e490cca11b0ecc1db908d0b0e480c869508da4ba45ba840c05721020ecc1db81f5211a161c843508180b2015c0fa90810b0e3d92927c29520592236116888d0251488e9118e3a911b03f4446522380ae394c90181ef1ced484639f88d89e1f00840088f0ea3cb008400884c90a960dea8c0ceb107523a9a7b0c5831ec246028d5c1ef1ce1460692a8920a28f0084008842f09920dea815c70f1fcb10c42484fcf844e04a2456c4c71f9d160e2c18f611d160a5490188ac9f9f3f447e747278e4e025a730c44b00963f94730806904ae1e643a086410152027401080110cd219ac2e88091080a38cc6eb8ea10456105403f4fe5803e086433586409fa3131c7ab48fd91ca23f41a789109a7f14d469f4f618152029c2b445838c2a3d842c14f6f8152027421284909ec30eb41df834b00b201547b785810b223d840868fde9edf016402b8f6f20fa3d9e14a81f120553d6e1d2805900ae0ecc1e590fd20ba1f6c8c045838b0618527abc02100220dfc334837a9eab3efc1d98fbc9e1f0dfc1bd86691f9d161624886690c81160e00583a500b20154010801d00221614263837f06f603e433491b10b26163c2c18f0f021a3d841d98f669e1f3f941d98fde8b0b016402a8f57076644f47aa85851e1d3d5e7ad91471eae16140868fd09eb716042c88f5b021a3f528bdc3a50a3133963688ce51071185630a8932a0a30a548144f6580b2015c83f905120f9235e46b83c90796458246bd157079a456a30ac56b0c2a235c1d280a9013a01647b284951d5541de1d58ea29ecb41dc46b86151eca0e94054809d092a0a5471c50f58b4e19742e15077815202741d2861511ae12547434f658c2a0e94054809d092a3d92817c5af0bb13f3e00e8011236203e27b2c8d71eca140c75c4ebf8bda1a1475f4f6591ae072c1d2889d26ba3a8c1d58ebd1eca39d47e790298c8218fc2d785dc9f9f0274320866b04e53d9602b81ef1ca1185646b83a50c2a3d947e783ad113a4d74054809d00ae12540f890769f9f02a404e805900ae12540f8907c9ecb0e947b288d71f9e0eb414a80a9013a)) (q (ReplayFast.packedGroup 6 0x1bdc14386cb0d59452e8a58218958f2b142998ac6a697293c2998a50900f201c36b4cfb8cba33ec6d0526597ea499499c53498cca1cc26afcda11abe205a9a1c5350a822f929a0c2f7254d452e2d9914aa67f198c99ec35319714cee37b91b0a67319cc35f8718a66f127465c4cb586a632d299ac1cd23514cc627b932f8d6e4cb617b8d4ea6570bdc39953298a6a150429d8be2906704cc41982eca643081464152eba5d6205a97bc5a50d724bda651c5df0bb20dd4651523185fa48c298fc19b08e147363bb876f0ece1b0424d855b23994c5e35491eca6271b3416253118f124c6a8a3c55b228d32e63598cb8a61f0bf4967530b8fce1d8c08d4a55947a295432f930a9b7f0d146df530b8e521d645fa530789ca13dc61f53058cba4c125fac5a90ce6194a523cbf50cca198c5234bf59502199c5fa53058cc2197c5225303893212c2980c4690c2d08c63c38230a5ff06543e252fd860e0c8297cc263048d4bbe064808e911b2234976d1a70dad4bae3b384b6a5cf11742024d7f8ab635fc66e52e18ce63422419c13310654b7e1838ac4a5bb0ba40bf81329027204c2e152d5868a03a48ef8b0ca5a31b2430b52cd81422c32963c0ed005d4b162ae8528a5831b042ae92cea57b2c3422e8444a56b064c4cd52b381560c5224bc579092e1b42956c55b186d4aae0c892a6a5530bfc84648fb803a23ea953c30721194a8e81485dea3b302ac8ec4ca78fea329a950c48701594a660109298a53f062c190529da65a4832641c65d19054a6e36183070e354a660548b0ca5270d1c5864c9190761f7c64852918ece205a945c3470672175a944c1c7037217628ecc21f005a2c32643c6b709ee321c8ec5077a0ee217a942c4f709f62ee2941c4fb177505f61b58d7881c305f40708132a503033424a46918d2212c293fc34b096949e608e82eaa4bb18bc2d792548e6f18bc39b525b8dd6385a92ac6c90c1942ce8598fa70ae642da927c673178949163398c68a40f19cc61551f78ab2156c60151e589d614045ca51d9893a365a8e6c4af09b20e9c2bb47a1a3a61ab2214c4290f4114be24e852f2393481c2574fd59f2e16fc7ea51b381860ffa8cac7f3100545ee64f84b6a2bf125c36b473f8e7e48328a8c5a90ce619628a5c1b90bb9451e97d8cd71235450630b860f0c660e6a89ec4850a22165a876c36b0bb942963ac88610e3542366479188a10f0dd4840c1d90bb941de41e88d8a05b1cc441d88d8a05713d427b8bc8a03720ec368486b803a21aa807c01d11d13fce0ca81469cbb06fc10f4dc7832a2e126dcc4f509ee13845d7400184a600026a6c5051b7109b60b5826c9a970cac6e3476ba3ee1daa6a0cd4d1a95344e2308d128bff11b42ff405f817a017a67ec65d1cb92b962398cfc91ff00e45724583877223fa2bfc57f0b0533fe29a8d40903b152c40e461b8c3633fa688c17b1a2132862998ca09fcb14cc8e64d518a9235426ebc4491bad24c62a989309fa305dc08245c58cba1712778c0e11de13f3e183921a99bb14ec66e47ad81621eb27b7c00b23b13d9e39091c89ecb1bdc09b802b026a02ac586817f00b91eae05380590c1202a43d585690c913d8635791b29ebf060448e4e73830219e2405c03f101538de7398e3703ea403a739c1ef03e239ca39dc73b23213d6e28585969eb314343784f5786960f9a787c1b703d13afe14082ea812703240494ce199c20bc417a89929cf70bc417a89949cc3441488c864f213d39761a985c49c6738cc639866317f938ce32f865d17ed386e366839e99fb0ecc05947b58d9a16bc306442988521ed246bc2ef046a47b23d0c4291d7a1e8476144298852235a5dfcbc319fa2efa6fac1b903b937c605b844f0251376e2db802e99cb1adc6724dd9866e20526ebc32b081e0fe23dec5f70f7933de0df8218923b03a492140359fe607d401a48ad89ce13b42798c22911b198c2e047a98cc646a239cc0a90d0118560f78de687470e8c36b458b83de38ca2c3c535093a12ba1d1c83b0a6a12741d145858e32465490644c39cae39ec0f78e3e88f71ce436b447199ee15f21d1c7df095d0b1e25386ac84af1ddc3d442518cd246c2098c58f0b161c3a059c0b3077e0f148ad40b3a2720f2c89f403583e2403200ec3a50152027400e849500c2130c02c80351d063a041d38e86806b130c0308035003a22b430a403580b200d474f8eab077a3ac201ac8ff1d4e0e9c75e401d80c2130c30a8035014e016402a804b0ad63d5c00e80b302623a7c70e8df30b2205c475582c7089a376403280b70836470c738825108f504c644683a5014e01543d581311be2386c0b884d70b220e8c47f8ea3058e11c47538dd7016e398401c8e330ba21902098c1310b220eac71386eb0b1e1eac44683a50e1e15542c2413186520e9c22b80a9014e012c48e8e2102e2135c1638ddb238639d409893370722178475f413180ca094405a87568167007403084c30c2a01647418e811c2e0e9c2c88e86803b3d5c03084c30c2a00d41d2805902ce161c0d88e831d02115c1d383291d0e162c787801d1bea374a00ec74b01520274025801d00ca02cc01d875704ba095c2488e7f1cba103403e813b027a04c47024f0f80b23a0c02a8ded09ae115c0549337072217842f686851d1d161e7ab80610986185401a83a500b222342c38e9f1eb2) (q (ReplayFast.packedGroup 6 0x2f8c08e9329146d29561c1848d01ea18bc52a8c19271219fc2ac8b9d185e481c5ea84751b6e46149f94b9d973e2e1c9d28b9c94ab03d45f1811d26520a041c1862f0d662ecc9c48a5527d12ece07a83830c5e4ca45f1811d179e2ecc5a282f714812ece07a83830c5e0a049948be3023a1acc5e78bb3069a11d465493f897672ecc51a8b3905ee29525e7c281179e15f4690877510c64ce25e7cbcf1a412f8e1408ebf23da452c8f082cb19d12f3e9c48bc70eea218c3fc875927662f121c1c3830aa619a469193c506ca203633492830502322c177817f025e2e3c8f08ca30596007c4064b8f83a632c48da4383870603d49948b8f27a62f3c5218be3168e0a04359849d05ee4a245ed872d023a30462ae87f30a552e3e07a932907062e3c9f08a3d179a2e1c5a085590a060bdc2b08513033636ec6b24b8f81ea4ca41c186b3171e2d149d48a4117160bdc27a8733239a2f625c7c38301ea4ca45c7828125121584289811d1821305e0cd8d64982313d42ac8d2122ee1fdc3fa87e1100a4f8c2c34b8f8d6628c45998b8f0cc211c617b85590e6213e4402819b12350e0e07a840d05024a2408e85610a2611c41c18c0514a2307c6088b511732157424f84f105ee36ec8d74383881a4f4c07a9329146e2ec45358b69069a13f417b8382946f1acc20693d3093a28dc1a684fd0a5e32e41f98b7705ee29ea51bcbb916762e9c51b855d182b0bdc8d74471881a03d41409289023a4ca42388c15174211d42818c17194e0fcc6054cb1a4da203260bc50323ee14b260ac47101ea1034994857d182a197c3338a38982b03d4206932905024a2408e84710afa1acc9fa8c1514720bdc59e4c15893a103499493dd0fee1f8427c84b0901b086418a8c8a8afb1564909447181ea0a042069329275211c45a78c17172e293c0cd847505ee140c2be88051006203441091930f124ecc60a8cb125be0c82238c40d275203d499491f30d6628d459c84f905ee066c9db8470a3e710349d480f526520d3427a838314e60bdc5b74ca989ea32a48f953f996ba0bdc52e43838d660e0a909c34d08ea13d49098586a7ef1fdc3f08586a7eb1cb43f98d20a7e74f2c60c533997fa2fa499c8bfaa7e3127c2ab91fca63f2e5c23a931ea5134a249b591ed002e00b41bd85daa79f364c2eb53c5810e154c33493cf278a175a658c5af269a1b2407a8cb10e12144c37653ef99ee4fae15582e8a7d34e343998775185e348462f4ce9a7da027c0bc8d9894ab4e24399877514aa33a49f54a55a7d2295451e83f3149d4fb618a82eaa7d714ec6908a7299d314ec396874f0e661dd46748d2118b94fa6396874f19d230aa9f3c3710bb5308e14386cb26d600b461153e584d249029ecc67f21754d1e3989346a297452c17747118e221ebc1ac4d198b5e176a674cd190ce616a46745329a6524f629f1c3bd0aed4f869f086670cbe295a9f0cbd30cc228f29efc49d233d4f7624e91a0a297452c10c93db802e00b41bd53d9a7b214f42998bcca7b32f3c29b8c10a7af4a248f685d899df16bc67753a9a752197c3308a409a43127469053d3a7a6197c3308a42a7a72fbc3338a7aa78b16cc2d893c4a77330bc3308a5886eb0bdc99b40878aa619a400c808706ea4af23edc7db09654a2635485b326d547fe134831ea3cb028c8ff4d2380da01cc04d80a51a4536e624d8cb889c7138c6dc91e527a514be29a852ea5074a2410c4c238052129c9dc44e398464a0c2714c23980a308c2778b98a7ab01bc012936a89c72ef42718c429e03418c7808e88a79f02749e753d3981e13a45d153d1820a0afa9e7c0a92532125421d4ca7a64e155c65351958d5e353a296c5330aee465429653cd8e12175a9e5c3f326c10bb617582ed00e20a3a9e4c4ed14d14f1e037807105d94f16147802f025e4daa9e1c4f30a0e2e9a147c28d051e00ba9e0c5b303914efe35e86bb15594ef60d4815ca57b4af422153bb867210129dcc6f7051a16cc3565389a712197c3308a48a76f11d45da531f8a064c7a9dac475178d4ece2d4867319d234229d8cc5f0cc229ca9d7cc7d0cc22a329d6d3ad0cbe198452553ad9516199c5ff53ab8c5e1bca9d4ca710cce2f9a9d3c55b16b94e961f99264a47348e438d53178bae4c5c2ef53a38cc229f29d0c55d1bf14e7e17e9390a73b078c9cdc6130c1e4e66236839aa3ff061c8ff53978cd205f29cac66926754d86299872d0fe61ca43ac85591942365c08e86930d1e195c967820526c14e4e2ad84eb19c94b1624f92c4a7231b2c1438dab85d20bac67b812d025e36aa9c7c7310f4a0c926bfc4e11afd4e3629d8533182d4e2e2ad9234a7132ff43338a88a70f14fc29e89b8a70b1fdc3cd91fca7070ce420453818f361fda9bfcc730cca2a229becc8526a94de68c98cca9fe714fc7f952ad8ab24ab29b9c53d0a662f9299cc55926714dc636685b70d594dbe2ae85591885279e9b78c530a72279a9b7c5330a7e27729b6c06102354d8e353869d26c54dae10c82eea6cf41840fa8e86a6cb14cc29e8b44a6c7078c30b536185fa0bb29afc11d05dd4d768d386d0a6b7011c1be53578d5e351a953c2150495488691083208adb0c1c8c492a7107215b490f4bed97da14f429f89b697db2fb42a289dea6ab15643fb885f19424d4e9198cad823a32b29a8c307236d4d3e13491b6a69b) (ReplayFast.packedGroup 6 0x1b2c07a8bcd04ad30565a1849f0ab20a648fe8c150ede04744318ccb1d7d347e27c852e887305f45d484388d231a4432a4ba9a6fe198432e8a82887310e408e817d17524ab45bd8c59188a1b04993877510c63f3c38e939f15c52ea621c811d175208a45168a6714e64c9c299819b09da34525d4c6b1087204745d48d1f01ea35ba6bad3792721347e17b87310e5a21743f98d171f9e347c993919f15aa1a3c98793909a3f30ec0cd84ed1ac9345e2ac855b18752ea65d48b6516de127c99387f70eea1e6c43191fd25f64e7c55c4ac78a762b1a114c559045110e61408438975315649d344399a2e154c17582fd26d600b48f686f702fa347c36486cb27da02ac0bc80f523c20c640ae86dd0dc21b8c387843708720f942148ba89a3f03d45e74d1782fa35d42a982eb26d60bbc0e38da5269a4fb40bc815d005a345c36480ab06320bf410291ed1b6e1b2435a86b10dee154c07a91e10dba1b84387843708720f942148d1f1b722cf452a8a389b73493c85286549b6f369468b91ed0dc60a5a6d2d36b005a00a407a84a68cab169c32a4d998ce62a1a68bc6f71a2e4daa5d4cb9b19aa2ea26bac65d26fd35be29d85331831347e29d8533172d33a65bd8b3f16de0d4424e862b1abd2f4e5e98b4e984713e46114bc9a71a2f22658c7a50f0a08ba654cb6b05ee29b2653c4691b7e2c3264ec47f2541321e6d68652990b00b42534c6d896a4a446d04c23a7ee4f7a3b2c75f0f4d107e1f9841e879f205c3b283ce983f0bdc6b2452f87e60d4c2c3852f0fc604743ac932105dd305e1a98db8948f4c145234bd395562d3424f8bd2979f1bdc9b582ef00522f3a60acaa916862f4e2ab9385264d2f3624e853b0d660a0437b80eb09622f3408e8bd297c7216c18c4bd3a6d60bbc5e7c02d094e07125e6c7dd0ece1fcc9938b43176628fa5e4cc2516ae2f2452b4a4f9826293c5a78bc98d6229525cac50309da2e525dbc4fd09ce2e9a5d9c66126552e3e8cb920c94871acc29d8d58947b14d424e927f0bb914061348701236e1e0417e8501045d28d606681a9101b02ac2494501840a322a1bac7a5263505f60be8c5102fa03d46108ccd0a0105f640683750a0203d451a817d183214ec51e417d8cd205f42ac84f5240e37e442f883d185614143118da4901b140407a880d146b28d462f480d81ea4ca4280880d147b306427b86b7241a20ec3ef8d391875203607a8501050213d435b8bd507e614149be45018a0231ac2808375101a0dac3348b8f18f920362808c7d18be0dd407a8a43185d14062808c510a020dd4406836b0cd22e3c631480d8a0203d49948c190d664ea45398a5516dd14061ba8a3d0a0231bc334836b0c6a4c5c2eb806f0b622032280ca3d01ea30849e980f526521acc5f88b7914fa0bdc134872d236e1fcc17e850127b928f61ba8a3d06d64e543348723171f18d498b85d70bbe01bc097812d0b622e3a52ac2f703364c443804a3d81ea28f46198a3d0ab212743598b85151a30546004a3d86ea03d42ac8a4304e2295212bcb41147a066c2bc8257263529569f08b59230a29645ea826907e64fcc6ba8d6f08ce0692521c4f9050218d42ac8533146220142bc818b1486047464e8d2094874f5c6118d99013e4fb251ac4f5185d1efe2ad8c3c8afb072c101445d88ba06921c1cd1f0dad0dd61c183750e464e52296c3a31a41140608e8ebe89eb156429d86b709ee32143fb885f1a4248cc1d1c11d05fa3afa1bac0f509ea308427a93d301ea4ca41c18501074631b45bb8bef177229ec942834d06e914063598bb114d62da42968c5287471acc27a93d301ea4ca41c18bbb0a0218641d18bf3168e290c27d8a54874718641a68c6f09f60e8a280c0f507060a0499484f517761acc9e99289023a14045f98b47148614b635b84fb265914061f9834d09c614ba27ac0f526520e0c140852d0c3213d49f08bb70afa295c5cf8b570a0230c22bec619176615f41f98b4117ae28f4280c6af0a0229522bec6191866140436b883d26a913d6296861901ea4ca41c186b309ea40ac2be8c6127522db452a8a708afb40ac2ac8a3110761b5c5e4921317fd13d6296861901ea4ca41c1857d27521acc51a84f50f7e2d145f58a4114ab0bdc6ac47bf89ea0d3423a8ca9187a1b5c41d87df096d15f629680f526520e0c35986190ab215f427a9213146220ec36b93ad0f7d28c624e8d548f7f292c5a582f7182d15f630c857d17262ccc51886b709ee198417b8c8c8afb0fcc52a452d81ea4ca41c18281251204742be93e1176e14b42ac8bd314ae2e7c5ab8c3108ea0bdc35785010f7d2ede60d8b4f179a293c35782f7263d14b65d9852d16822f5c51e86af0a024cba296c55907e611d4271852c97672cd45c38a3317460fcc17b86af26c115f607a83830af92e768c993b2946b1acc5db8a3526622ce22bec28125120474994857d18be40ac2ac8d210fea20142bb93b517f915f69948281251204742be8be926520a04944811d0afa2ed41a68475195230ea2bec49d27121acc2ac8d210fee1dd43fa883d0fc21ccc4028b9d09ea15f42578577077a1b5c6004b9d94aa0fcc59982f7146129566438bca946f0554387438387061bdc14080f1146e154c9ca86690dce1b6414b85cb03a6174c8f681530d5a4b542214a3781ea29546108a5518a229545f88a5501ea)))) (q (q (ReplayFast.packedGroup 6 0x2b3c1a893371abe0bdc30e8b7c829f1274390854d090a44f452a855502f64fb42b4811d029e119c295843d19661fda536c17d175229443aa849d179e04740968a6d15c2299c51689ff05fa0c1c9c88a0095c31ac45678351266e0bdc6744acf967e2eb4563c2f704ad29b6390854d0a22121489e8a550dda15a40a7861908ce307c6af4a618e42144491b47558d62461412b8c0c854b15741528719023a21743aa82ee854b1b042ae849f054a1c6252ac7210a22358a528cc5f18322dbc5288a53893630ea528ca730d622ecc3b384b09487290c29a853717ad290e60d854117d523861a88b9290bf0d443158d728e9330c45c18bff05ee4cf22b6cc3d182e2faa27ac49d093e303a185c489090202b212bc55d1485071e2798c3e831f36b48d0417d8616063c0be8c64831f03d40be82570616063c63a8c2509ea315a0c7c281031e0c2c0be81c70ada1bec2998c370d6e13ac906883b107220848c993b325f6315417e86cd1b5515b607a818f061605f452a856d0cc2294c5308a6d09361adc11488e08adb1abc6a3885f19520bdc27a8a52838f03d40c7830b02fa29540e386ff0a762d4c2b68ac8838f05f4185818f038e198452984f514d9071e0be830b031e2954357885f14a21af49068d4f0e9220e465481c714a5295698384eb180d294656484f515ad217e5a984f516d5063e07a818e8f3716d46ed431b8cba217442f88110f36352418d85c49487127c39992c10eea0bf493c852a89b74dc401740fb8fd2464c24f855d09b61c7407d9260861703d41858c6b14861adc1858a5508e213fc5284a5594860c2c52a86b7241a20ec3ef873f1a7e294252aca430d6e0c2c52a4a758aba237a52ac73f14d5293e01681dc9487095c1858c6e945f1b0407f8fcf2612136a501c6950a55238690688df907620e43fa919326a614aa465c7df1a711d5610288210ca91cfe32e81cd17b911c62d3865d08e11c7e35b873e8d234bb42e1431b87561362185c0f5031e0c6c185467785ee4f922afc65d179914b65b882f714e90c6e27b84f5063629c45b6866505ee18a4521431b8d6e1974567430b97b205f45e48bd9031e1adc0be852d061614cc9a58b4f03361414906931110890c2e282829917b21adc35782cf0c521b446ac883b1072210c41091930eee322452785590abe339491985790aee19dc18d816501820c2c46587548a5b141435b852d0c524614646452d8dfe14cc563856d169d11c63149334831f063c12b817d18ed063e12b818f18dd0ffe658831e838f156429d91930fe614b490d419986a64bac67e418f984614ec12b8ccb1406063c51784f9033629d42ac857919b220120c7c53b04ae332c358818f170611c4630418f84ae332c358818f0a7629520c7c53b0502095c66588e111be2dc42ac84f91a3e066475f8c8b023a08146908ae10ff21fd41a88759100a063c32a41998502095c5b88d1f09f2156446f88e10a760bf40e3811d1a422b843ba87f506a2218c402871f031f15e42bb86770cea063c0cc83fe838f095c14084f9093a14ec66582ef23da4dac3488cf723c2071c67f86710ce60abc3f18b7f0ea2183c0e686191a91332e332865d1515280e6118257199629d45178a030ab23f3c42e8cd98fbe33fa665c25718462bac3588b85060e14ec6658b7119fe156490f87dc9997066c5a14c2384ae30ca60fc34b087930560e58ab68d230a0417782050d212d565aa86d697bb18a45e64bd98cca197452b4bd3840a08ba5e6c6d116ab469c6a44b4385ee1fbc67c4ae198462dc2567c53b09ee483441d87df19ba12c424e93f919292ade16691e08fd70d4c1a88b9084af095c0be87eb18c92a063d28307063d291617e89fe8fd7095c3f58c6a8d2f1a5c25a4a3f859618cc8e749ff8d82127c2ae82a50e3927ee2ae8bda8fd703d412b89fb0fd629f24fdc28102fa1b2c9c882cb061a2f3c14b812f008a2d523f5c25716f21fac401cc510a6a30823f5c2f70cba1ac4396919315be3144620876f8aba3f3a344c2f7269d0f3e3158061079e35ca21cccd90e39095e0be8439148e095c9b9876f0ac22dec3f58281255a200c4fd86b30d1203d461246898d121bdc1f992651b2e36bc3ba8409068a0d1c43186ad269a3f3c3648ae093f705f421c8a4704ae4dcc3b78b7b0fd64ab451f880397ba066c2768d650d6603d45e847eb986e4ab40cd84ed1aca1acc07a8c128edf05f412b8ca908722dec17b8a45156e2a0212bc17d0872291c12b87eb0d6227ec2ac8533033628fc17b8ab714ca127c3b784ed23fa15e440189fe956f066c2ac83f314ce14cc2768d1522f928fe0cd85590a66359427693cb189527ee2ac85330336295451f849f0ede13b48fe857913f6200e6ba880293fb0bdc3f78d8e8fd7095c14086b102fa10e452387eb0a7a2adc5a18bcd159e27f40cd84ed183d2d0e18386c31f9e4b3c43193f90eee489255bca5504511fae5ec8a410ab60bdc0cd84ed1aca03d4994425796de0a040be855904ae2d8c360849f09da1dbc8fe84db156e03ec36582cb058a0a5c022821a8edf1b042ac87eb0ede1fd4431932707461c7212bcb6f08724d94140817d04ae0fcc68f8b4315722f36365939105960c3414b804501d62d56082821b05892d0e2ac817d0872291c9328281053203d45e98b55023a1b245e742578ab22d0c2768c151552) (q (ReplayFast.packedGroup 6 0x12f4356517390761f7c8b3516b8d9a46626bcc36d1af13fce17c8ff2a27b152c89e4b5b81162d6a32ac65d0ca9421e33690869b4319746d04caf8cd232ba47fc0b511fd3bce3358ef29fa303647e84d498dee35228b2d1e900b934060168d009ec70a34174443f82c23d8a168c16505a110f621f870d0879452e35893488aef15dc66b871ca1b31ac439850cb8a6e1c92863c04723e203e2852c5b50735426e35d84f30da141de023837a991f323c369505598fa197c60050338ab2486a6cfc06f00da367a815c06d00e6110a659c57f1d4a32cc76150098b620d9c2eb4001816a0002801c5df0bb216c41bd46078c0e1ab27aac49d09693c1e2aa859a9dff1b343094ef38b6607442ec4c538516490a3dfd36f0f7e314a776d05903e239fa76fc1a500b939e6017812f05d939d681a8ec303e2423a6edc55911bd36ee0a68db99d7e05e49f64dad82ba03ac6d64a5584fe33c227dca5509ca13ec59b4a7fa79229fa3bfc3350efe148a6dbc373088936be102811d05c536b6037802e9b5705e494b81a89b4b01bc03882ee9b3f026c05193bc9ab301cc6ac4d9da03e42fc1168efe830f061c1754d999b32426c779822b202136666cc8223045a3bb26cccedf044e400a6c7d0331e0e08b486a49f7860e0c044fb4d75866a017439385649ac7026c137482b8e1e20ac0ae4d5f855e0baa13ad29704e91dfe935877f044e025a6aec17f2485356e3d5815d00de352406d92b1008e01746acc339005d353e20485b106721772393d2690e4d35260168029248649cc0558d47961a017268fc2c515420b0267fc2f723fd33f63308bf499d31abc6ac4ce585e20c041904cdd85e24bc266cce75218e0eb48654ccb9eaa385a659c3ab1d5932c607591b495771b3460886ac954b2a9455d4a9186022a42654c667046532360cd931a97672ecc71790091fe131d628293c298c342fc80f82232141315e1628c3d81ca1ab261bd16524ee45d2618c3b107963a0a612c5d90b6216cc60fc0eb005d0a161418285005d30461448c1e8f9b010c3e64bb398222eca611d179225e1c5c8bb4c1f851600ba60dcc1b20aa080472a4c1b83ee07e473c4b8f8d6e2e3a2c2c6b70b092aee58083091575305e87185751f7130460fd81ef1c8d2fae17f82f1211929a65328a6897c33a345eed0b903ea419a5ecc1d704992f3e0458d5a979b1aac1604bc986024dd25cac4f917292ece82490091cd52e4e0238b9306f52aae578830915552a96183830115492e4e13f87c29707153465b40dd81ba037c3564b7f82f6159a5b3cae1209207e47354b5b8aa62c125a7cbc50c462f2a5a6c30121592cd613e81df23e92cae29b92c095c307dc1008e46959f1abc2728d5c958f41dc6fc4a57958e13f452b4ac7969a13c459a4a6994d22d6a532c4ff158d295e2738b36879f03d40a78a6514ae0f3a532c14f079e296c35b8470879f0f3c532814e94af13fc52b4ac789e62d32200c40123a1299626f817d14ca29b661984e7189929a62738b6694cb1c849164401965610048eb4a3389fe141c5194a618a0e13fc5d04a5b89fe13cc5264a5789e6302a52acb3509de2d321e7c14f01ea0f3c52a444794ae111a52aca5514af13f42738bac94ab2e842788c0c888f303c2788ba2879f053c26f817d090a0a040be854d088e16842cc8709079e4fb42b4846702a64742223c281088e05f2529ca5b09ce29a2363c6c7093e0fcc29b855d06364e042944a518b4e3672521c54d06d2121491e84a314861c24222843b02ae475c2cc4a438a9a16842cb815723ae10f251cc01d1109195e10283ef0cad28be04f831493ff0cdc1cf48bd88d222f20a7c0f5029d187630e8c7a925714dc4ff40fb8d8203ea18dc55d0635238624e8a528e9303fc7a1452f8d9a183a0a7cba90a5e053a39fcc190a6e2f52297c52f0e7e14d462f852d14e51cfe39f8ccd14e51cfe39f86b1265d1cfe5c0852d145915b60e581a08a5f30bc52c852d8d6e1cfa18dc49f23f5053e140814e84af0d4c470414f829e291c18d8c33148614b427a86b104ae14bc3a48a8a84af292c5f08b4b05ee095a296c52d0ad90c6e0be854d0dee19bc65b414f829e0c6a1e7c12d23c9095e29a82568637332c3588c3318c614d45c28a8d158e31320d0c2cd052d053e0a781a10a6a30bc29a8b5914b23034360855d093e0f3c5d0892b039a0c6a495cc0d0d823f3c38e939f15990f3e0be8c0d093e15743908511145e48b456641a198be05f439093d51832068461d892b176a1b0424d8351079e1b2c9c8830d179e0bf4185814d1b3e155438e885d0fbe12ca1e7c17d187629cc5b7872115ba28bc2aa84471b3e11cc1e74447833e05349f641a1834219cc3aa8c5c83431c842a6913d14aa05ec2b4846b08de119c22384850a220e94206856b034245ac8b9916301860cbc23b83f90fef2c0c3ea41a18e421534288913d14aa05ec0d0856908de09d486c47558d922982152c55d1895053e5288ba9054a1ac40be87f70eaa1b2c0a78a890d6229b41a8933705ee2e023aac6b10fee12745e7811d14ae2b3c51c875514c92b3e24e86b114da0d4499b84af05ee1f746088b6294db2cf45638baa94af05f439085112456053a3fbcb5714ae2b1c60547558aba0d448e4852a854b05f45d48a510eaa29b435a86c90d96053c3fb8a671b320a923fbc49d0d62) (ReplayFast.packedGroup 6 0x92643387ff02de01b40518023013606a4287801b004e004c0128dad01f105be36480a50146026c036801300e2009430c86ed0de64cac18985670e120b2c13b81e50492183c2d78c1b03ba24946f0816f11a2397a441c8831122223c445819b1afd219e00180a5004e252c1cd875506311a0633691b0884301e4210420f9f72043479e40b38602226a031c619077202ca001c0030c32252c031820f0d96026c0368071059609dc71586ee841f018c052809b0026009430c826f04fe0b2c14b820f03ba079c18bc6830f6905be04d8277061d018e3ff8df30036028c052809b24fe07e418b831500e601c403780631eee410c81f85251172234c17f88a880c7006c05180a5013649fc0fc83171a3a01bc18a816f009a01cc03680630d023dfc7be8ed31e123dec22983b90162135c12c92bf23a11a060518315040207e400d80a5013649fc459827720950c5e051831500e201bc822906f11663e02107c619041d0c3e0fc820103fe3fba003c0a31175000e18b8d2f000e0c3c30c894b0d96000c390924c8007186436580a50d02000c433870b2499219e3348866800700940f380a50136124c4a08003105e3962433cd2306d640aa001c07110ce01cc83d806d00de17942f180031ef9219e43385e50bc64102433d0ab0bce411a417c5e71d651f26038806f105d0c5e003830f0c324cac3da42098d061842003c0071ac6354c1874007800e1ffc18b40b580da01c403bcdcf00ee372c1118dd080ef089c1158e2c800f01cc036806300e201bc46a88671162251c47193c71a3a231c49482ff1c0e397c6ea8e951cda37bc1048207041602d4228832f02d2034c00383330f920fcc3b48077024d2356187893d12820294343802503d22354996493d814a1a0c92e492980e201bc73189291c1523562f3893c91771ffc189430f9ac225043ff8d61061e179c30f80a3004a22ec18988d50602079c724493d814a1a1449e48b385b622cc44dc307113524f601281e900e6393c0388e431cb2178c49e4e439c86193c72c4d69898e0dfa6b0c94b0c32358436480a51ad2494a468cbc911a1358636480a5013601b40098071004a186416586ef0e121a0c13b925504923582715c70904911ffe038806f0ffd37860368071048a251644b8945040e23126e7cdcf1c5608b472d45eb9bc239f41168e40861f4cbc18785eb128d37ce05280a30ad124a616d8e928bd701c473180731d52193c9958eb2861f01bc70580711cc601cc75480a501461864364830f0dde1c8434185671d664994494430f85961b24012861903ca184c354802503ca39340378e0b00e2398c051802305de042c1878df31d260b6c2f5532f9282187c49d49298c9e24a2996ceb30bca3932995c0a50d05328e3348ca2a64f1a7c14b53258cd2175a98fc65f0a8a1cc298bd35d1b4142063358377210130e612580c7011d12863d7835a801f12840074433886630e2647c6bd191d30762828c1ca6231b34164528ba5161012987d0671e8e0a6c8745231848e48c464552f985e20bfc16f831f040a4be2985c2f1236d07060f281c1052d4c260e690f4a60f0d14586530583964782978c6ad0c2e48ec97852fd842a0bba3b9c0170ee54bc615b81e4a10700fc04a507d805a079282bc283052d413633581d7205d3ff633585d89dcf153c1b984ca830f06040c344c389863b9c0fa81f120253b9e7fe81fb20ad000e83e9083209a000c7734de5809a3792975c0bb25d54bb638282471ae94bae05f80c31c41379602780531be505860b481611bc937e62ac8df8a5bf153409947578aa21d5a3e3c32b07f61f1c1ac52d58082330a136c2db08aa193c136819715f94b2611c8270a583351c19c805ca543011c2654d45893e3512624c6690bbd30b662484e718592f3634e8bcc956b2bec1848ab4a52308ac20c8a48a513117c1d0479585be0bfc3ca51558b2e03342cd50858d66150c398507ba2aa41ec2f19084a2ab179c2f29154a50b4a14311862918e14a1663b861f18f54a0e3158c76a4ff35a4056527983ea3ba27d0cfa1022604347a15273a4e6044c0868f36a4e749e46f551cda4e6044c8e65279821e39da939ce3b021e379a935c1eb03ce0acc91d4e3f806600e471f52659d5e14947545261866e0e6a7b2cf65025548ae06784909bb30f446ec5225865e11441c6521f813e02ac24840e581ca042a90dc27d05c11d0e3a1874aa42719ac2eb49e193c2066c4ce51ff8e4216828fec5af0c5e17628fdc1bf03c947de232833f063147d62ad91f38336064c4ca51f1a5861a12208c3e108210a8e02780510545479627f8543232945ce22484789a53150c25b4383893613941c14bdda61612da529c2f925f91f2e52d8a528f07153c2224757a2fe132a395c75310c10ff639085110dd9084627291731931083e5b38bdc835f17b42f290fc81031b0c694921a800f0cbc228805300d605a43ab9333035e4b2496983f9264a048404040058cda09c2001c64f04aa115420a8007044e001400183fb041e1e0c3e54007882a089c327825501861154003807f0e821cac3c5821102420ff28ebd23b03d14746228832f07153c467d98fab09ae3c428e6c10d1e413d164778ce49ae33d146b88e8aa39343ac2f690dea35f0eb48a451a78ab622928cbc05700aa1aa434d82c4a2ef391c2f68e82853f09f417f829ea2eb))) (q (ReplayFast.packedGroup 6 0x19a4242909d86d610ea84bc1930336267a849c50522be48d2775cce526323baa844c2ff206141ee388817c9f43156c7d047118cda4cea2d6c5a50b5a1c423dec3db0f7941be364918324a240ba822c6bb09ee14ec906904390761f7c00d504187da20041f54fa1832a3e8281cc5af255e183248dc19b09f2246a81ac1e3039140c613e8d3a99371acc64d502d8b5e32ba809c19119c932d62a08cb4983b1acc60e50058d5e40b27ffc66d1b4d1d2627987489ff736cc672473b8a861cec00d4fef832246447f2d31919c93e867e788ef14a5381e70391569f03455424885969da720443ef85c30df634e2766cc7b0ce631f2107c20f1cfd36167e38f49021a3a3a602c46309292ede2d48d848f0f0bec03c85450f0e08ca5cdc6b10d662e6a5cacb95176e2e642788c049ad3011c6b449299da624a47664c17982e43927bfcc9505893df67ce8f25021a391a7bdd1fb1eef322c177817f06293cfe18890ac9e5f0b2c42845cf8b9e18ea78ec0ff1e793c2614b869f0de13bd635184bf0e1d194e28691e6831f0fcc0c786529ddf1b94387474384fa20c2270c4e1228d01f601d83570e8601f208cc04f009a0462775c505193135862708d609dc70c0497d47eb8fd62e841a78bd49bbb04340878ddc940717e40f5497986d63122170d23310ba1e5c3fa8a0305c1253e4bc895105e2253a4bcc2f705e625e276dc2fb05f2289276ac2fb05ea2862769c07512523c741168f2e964302dc0198b2125ad3b3e42d839a9d97005c01480f89d8f00a401693db19460dfa75dc0f101d61e6a759c04710493ab6586843c98db0d4c63644db84fe295426d4e959926075c6e74e6381b604ca20ccedb08323f5a709c03f25dd345606d817502652ab6062808f807e023a313c85b073d18861428d470d5918765e48aac8a5714cc2ac8d150a55186e30d861d0c4e1884638461d8c3a31da708ce111c2638540f88f9a9c2707ec0f78e129c233e3c70881f51f193946014801503b923061a38408916322c484b903b03e23b22458c8c11cb207fc7ff48a99cc622a44588e510ae6476a728cffb03f238f2454c8a903fe07cc72a85731ca1398e7318f99207215cc8184e639cc63a540f88fa30ae6424a74ace270ae63b1a731d18f2111397e17f8191191d396e2d7863127cd390e38584449033064419087890a8a1c023bec1911b69045636b81150ec2210a101c629039a199413485c30d2220643c4877d2636044c10142dba1d2427c16d8f889c5701847464c1d8a86326a607c543135522b64568c0f09fe1414602422b89fe3072111c22b1dea3b841118eee981f22b46078c42835712140d54c0f915a13e46074e299a2e3142629c28718a5381e54883bf1d5937ce77882c29bc316c442d83370e0a17726eac66d0921335e02b8cd69ba311ac54c493b9f4224ea118c2fb0cce01e42a282309b9f19ac2ee4dad8d361a746524a75893e29d2522c2ef05d204745224a318a6a28c26bfc30719fd358624d83530a8212ba691c2f7229534360e792a699e703240464bcf8cda2f3a5dfc6a90d360b020b9c44d02e61e62215c42b270506d629281b484572efc84e822b20252efe11682272009212e060884a8c372efc30d8bca99af06dc54f4c95a476079a3fec44b074e1ff21eac33707a9321e0b38d0c8eb70bac10f460b8c06182c356410182021d6c8e846078c02181a0f6c16703d930f61ec881498370a249b1937090530e9c414479585e21e52589c1c5043d2b3e2fe81e68663032c19843fb88920cac1fd4ab581c630f20f6c44d03d92ace0b282530f312ac6034825925752a7e3e18cf2953b030c23e446788ce4c1a1c8c5ed065211641c84a9b8c6219ac81443d587aa1ef2548ca911d4a0ecc8a24a91874e0eb475c49f7852e26fe02280f892f708040fd903492a72d4c1808b12928b2514559830915f1251618383011539250655a830706022a7a49ec9f713f20c24502493b9f8224de70b81111e2524b6558830915ed24a6494822b04463b3a494cecb044e3c7a492c5530875245e79f8e808f8f103c3e34907881e45ca23cd32308f12356177817f05d1234646888d51ba207dc6e648d583f2080477148d19dea49e46ef48c596ce2f823b5c76b2416389a460c1f303f2390245dc8a911633e340fc8e10915307fc0f98e1289870c041838a9a861f130c458830f1152130c458830f1c5922e645c89bf09fa26a245cc4f109ce269a459c307152122c626181fd03fe07cc72248a983ee38a244dc2f905e225ea0a2c1451b21224617b82f912a5223e1d983a71d4d21f600b802d06fd219e75d83b922b114a61e885d689cb335c7f242498d762b3a00dc49b09ca12c2001c92d00061ffc4624003849214a4001801b00da009c009802510ce21f46a98dad01ea34ac44b854d122e0bcc64a893690cf0b3c1248023002604ec07c8d530eba225c4a28883120d1d763348866828f1ccc3ae814685bf462490282de9117081c441c07300da01c403780791dd63b541f981211181219e2a78373205514a6051809b034603d4001892d199a245a137c7010f123392124c93b0c52000e001894a816b0fcc32f8c870a51000e00180a5004e02d418c416f8e16367a05ac0a5004e000c1cd86c910ce026c0368071004a18643ff816f0a1e0924386870b0dde0b2c0f28295049609bc441830f0169) (q (ReplayFast.packedGroup 6 0x15c72a84571c99228633588be8a3f44dc83985e72251003e28f800e913b015c99d4889a24a3d42442c08b10d319b412647ab860e13822b3c4d71e6d02a646d80a700ae01542b387ab12763df48df84df10d202a444288fd1145221602b8055057e45ac17e88e5122502a63d58055015221a449d84df11b61c7c02b805505fa0afc6668307114d02a602a87ab0152029c4428315041e1a0c38b8d84910b21a43d591bf00aa015c7be80a9233245ac35a86850daa36142f6892690e724644808541003521a644e89488f5722744a488690532029c04e81a3029a062c2b388db062a3afc3d580ff121622dc27f8fe490d3062c2b388db00ae015445782bf233245ac42882fd0d6a21a427f84f3121521a6906883b108a1f7c3c4832119f21bf437f88690daa006c48c48698396244c44492f703ae24423d5c055060e3cf22b3c0a7013a159c07a81a28acf1eac44e88db0152029c02a893b237e142c07a893303363c4c434892309ae159c6b8486980aa24cc0cd8f131276137c8df80571efa02a44428869057e466417e86b5241a2a644228d710f12135c19082f910e521a68d7920d10861ddc452886909ae48d2442c0ff053621cc17c908c8f57227446d805700aa007447d87ab11e203d443582f903223df47898937110a228414d908c91e30154475c517127523962f68b8e8f5723ac44e88fb11b6029c04e81a9034603d40c5801d201e13fc44288a10f564d0451c47ab86961eac65d88e50cda16344984885803a015c02a82bf232e0bf467186fd05ee22148b5885103ae23cc0e592f711e1338e00e805900ae0c846da87a70c3220f477f920d0d7223ca475c8eb113a406447d80a7013a008400881a301ea403c1bf84ff0a2e43c2475c89d2032029c04e81a301ea236c44e901900aa007402c8ce311d6145c8e192eca033015449d9019203b131c28b501980aa245a671c263003a4d2413481d7110923f618a8307041d2276936889c91d3407480c489d913a4d2a472c8e511fa23a244ec8db113a18cc053831500ae22bc49f830719c5227646d80a7013a015c02a831526963d9c499889d234e06a40cd8f7d041e0a6c789534b803a23da9a4c057176540762f6901c9eb715247ad45ad8a92165a2d5c5ab0b594cf602b8055059a09fc9884f6d89ae3db299dc1ef267307ec7295337a24a3d3a8d7c6bb0d7a22924b3c2f305ea259a447c88f1d7a46bc8ad44978ab6125a572c6a90d3e1a9435580090c25223e572888f1d61331631a836d0a1e1bb4384870b19894cd6376869b0bb54cc634d869d0a1e3292941c5430035434e06e84c10fed434620a87ac9a8b15746a24fe19fc24326314862d17813f869418bca9f070dfc1bd8669205d06d60da8f368fcb15cc3f24e29836616620dad0cd2192435486890d31f06103c0da4b1f8aba38a20b1c163163d106620c8fe0a65f09a454653238d621acc614407f8892105423b932300fd4cb61848afea17b42fc26890bca6570ca495c53199a2e2792867c4d1099e433a892d12509ae133c8915125a24a134489652eda5da42d295cc05308b24ae2250c79909414c562668f4094ab0d1452a53078c52300297fc66d03554bbe3148c64a5db42c42688f30a5af2dec3148b8488fb113c23e52bf8b4205ec2cb52ad8982474a953c507160d481659488cf16f5378e9568c6482c305846fe81631bc52fc690289bb0a7e2fc28d9c6af2629321e23484048f83019c3e047e58892030464387e4a14f027c05584949fe7453c853864f22853cb602780511e593d2e2a28541134d18de30d8637222106be88c81af20cd313e22791b2977b31d42768bbc9193232462791d099573fcc29f8caa828f0be40a34baf98ea2ebc2818c42950b13342678f4a9497292c5fc86671509292e332866314954a1e3328663149149e67678616a4cb3b9c3538caea4c71afc2ac871c85c708141714b3585fe211c59a525389ee34fa926c631205d48ee180921ca46730bc32f8bd4a44f16bc6e741218ab20482910c06d048948761908529a6322362170c3d90a510486090853905c11fb602485d30fd9486e183922085af0b5c180830912d504a620a8449025145568aa81a30b353c1e0c58f06a41714fc97f52058a7a15144f251e784ee09128edc2ff2435463e0ca8ce485171aa414593cea2e7091468d830e9fcb3f9464c425d95c61974574425984ba096481e5097a12e2ddc0c889e2a2bf39fc80b81f103d641626e3cc6f1b8e27d28acc69f0d4a1aac58944d9893e157426c4cb58cc632d25dbc6bf176d3bae0cd8eea911f0ec44474d458a6e35128abc6f725d9356e37b8d5a879f16ec1e7414f8b76053a521c50b148500060b580009a1707d468548c988a223221fdc40f07f520a62258828a28308dc931513d847648723bfd2870efd44ee390913c955b055c5564d15829a3452219c6990d4219fc1c7c38f0c25032606484329a03009c6804c578516315a703c6c922810b4605f82d086371b0418d41998a8206626bac6f71ae91c9e37b8726888f29842234d218a6a34825d8c28926e12e965d2855b1761375e2b790e28fef0114913445388a6103c2b98dd70fee1eea0c0c18101b605540994a919c0e2a441db83af07523a8a703ce0722760f0c1dd8eaaa27744e41e48e9e9c0f381c89d48cd919a43da8a3c5490a1a1c842cb50ab8a96) (ReplayFast.packedGroup 6 0x23dc28d84e31e0d30162cf8c049f2b036c17547f78c32402400185d70d4e1a8434d87f69e9f177c02390029c07380c02e4f4b94460bec4cb4f2b8006186448589370bad3c8e2d981e7177d3c4e45685af0d9a3c1e32380dc9d8f47dc21e4ebb8322278274ac0030c32177c1b2890c9cf316cc60e4e55820a0b0a727c2f705f2257a6c6cd8d07d939162a09194981313fc2798c089ab3289c1798af895f728a41798afa922b0d7c48a494f929e356417a82fb140938f6016801903b938e6311822a9c6f47b40be8678906705f44194e2d85f22602701c15f0efd38060cd929c9bff236c49c4df385f24c7a6e6c30d0159283e17b8a0e920300644804db59de23afa6cdc05d055606c26c9c2871be60baa6c2c6110c1e11ac8524d5985f2253a6abc45f1d9d136631484d89a4f036c09b48cf8aba233a680c6670f0d136626c8c4513d62dec7f78b29050e464462c8cf98a7229d2671cbb1183b03dc077802e8e3f09a498645858936307226cc6cf250a311435d86cd0006186427991911072464c3f48c590aba136438f8585240a0e1417e86710dee0a1c30682eb0d4e04bc07884da99630a1c1758ef10591328e0f18efe971f0c045c74c9d81b20b12649ceff190b0e5c3414b9985f242125c3c0db01f1035606a8b99134d10fe21f8f4b170d30968fd830e983f06445294c119fc22cfc5608bb511b220e48c98fcf0aba2eb2607c7c51e0e4b3a090c2f502412e6606a853f17312f0e17d914a974f152c2d04ba5974a15642ae8ba6972f022c2a9815c95db1c8c8d8486b90d62bb44d348a391462f02576c5430a722e5a459c8b3154e22cc1848aec977b3d3c74b810d1f912ebe0e2821c81c303841644ba388d63b3a407c929022201da3a7c80f0e9e19525aac70d0499226e9828b548a8f226c2a38aec9713028405581a2960b04440868fb103f63e5255ec8bb08312aee5c480ff15792ad62ab920e953f49cc7d84795840e1e52424c2471092092a51cc0a90591286e35386ab24f1004600890d28fef00443fb428b80220a2a4c7c0111d2925260088ec68f3700443cd494380223aea310c0110c41136e00884da927f004454f493980222aea49bc01119251d5e00887569267004493f4927802239e2491c0111849247e0088d5892330044658491580224b1a142c01105090c2e008830a92270044608491180223272147c011051d0bb600882ec921b0044651490b8022364a482c0111b350e2600883889203004468047b780221eda47bc011236902b600880ac91e700448ce402f802200ba46dc01122fd230e008918c917f0be40c8832490330be440c48a78cba2f1a448c891131e0bec50d48a38cca28ea44ecfff079d22561a989a48a8f0bc417a898e887f150c2a089a4824f072c87a40d58a8614ec4d640d384fa476c17f8d27087e0c840698141024e03542a3487984fe3b3a439ccb520350d1627f834490d714d4607473984f60a5a30ac5a7178d14be336808b04950d8e35e91b286af00a46424345996a355a12bcba304ae2f0a135cbbd175d099e10a85530116099c19d83451609099e00880df005d05d60ba814d034506a61b18792826b0b9409a4101802203c460f40fb83c614ba054cab50209029e1948356813b075c3358d76813343e483185ed2225016633190ca80af126c3a140559c2e3a2c2b98e86809719a484e40218d7246ca00fce371fea413c0fd8e4e803b139c8b340118152229c02586eb129202a4453804b0dd6007c99e82fd09be186400e88db0dae20ec422878919fe00446da82f9112a23dc453804b003e137c30c83e307c218c449c88791262241465a80f51229004646d80a9114e012c375801f267a0bf430c84df0dae21143c48cff112a236c0c88879114e012c46d819100220f8c1f08931003e186405484df0dae066c499850b10761f7c41c86eb059a1b3413f80570042242c07d890c804334fc4394011813a09dc00f80a9114e012c37580210022190443585af03ae03d4442837b1b9d007e49f88a70152012c3758639082202a4453804b0dd60b3413f84df0c32015c02a89490dae20e48c982951286007c6e7869b05920bf4970401f914e186446d80a900961bac4a484df0dae21143c4801f112a08641348cff05fa322c98688c2809702a414a804b244601640fa920311e501660258057242e3fe48e1889d20a5012e48088bf2386012c47981f503f63caa025c901117e470c02b8055009637ac30a8de88097240405388bf238602740d18157029a04ec0d488db00b2015c02581011c8a39347008dcd1e5609ac133806702d202643a087990896228c2c48ff68203240405388bf238602740d1814d2696229c05480590e7207bc7388e0309a2040414c81df059a18cc48f410181a605a402c8e71003a040494c8e368e73240405388bf238602a404e81a3029a06a49a588a711b6016471a8e2d1bfe1344135826700ce05a40698739059a0a649528457089638f42c48e388e73016471a8633127e1ce42f68e40920302a414a920300ae015447ece1124e6044c08791cd11f707bc6f441a991b6029c04e8057126606a40cd88bf24063842479c05711e6044480881f120a523ce02b80551e3e23c60f88f2291cb01dc6cc8111125122fe14a80a8916f22ec457cf991c4e07c47d148a78152015c04e88a584ee0a5418748a380b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40e435e84ff0a3609cc001861905c246542a0862306d64c944bc85b1123103a607488f70c5b00b41a088c28c47188c5fd451b9fca146c139836d1b36074c0ed800311b6354431680a90c32329482284df05c24652316cbf10cd218b2652cca50b62307228dcfe505c209cc35b851b138e427427f93971d2a465228dc6b71fca0b8428d91e510f1146e7f282e104e64e5c8648e9526ad0b861398619224a146c17081d712f144969cb904d27113f96789916722d6449413986190d5e45fc8c8883b263e46342428fe4a31b18a45fb517f8c5231128b5d08525de14147b088430c521ddc6f19234a2cf1adc36792d71e2644dc27f920d108606443b0811b04024a7289bc629184d44a64bb89f112ca2684455898a9cb7076c72d51258c5231ca7f2c50b06d20fb2540cfe50a8a2a02869c2150391432627984ff18193c4e31489ea9d2b3a54789509d8c4627ba81cc0a920714216054862915c541ce2798ad4a09f413c4e3853f1841413e29d854313c9411635d86bd15a940e63118ae681a72b7c5bc80d3164d406e79e81111cfd3c4e5ea8545138d39e675f812d01592bee57d82f705e2284a5e8d34317a214dc6094d599cf23562727cb730a762d4a5f2ce4f17ca266a4ced1f707cd2586789896105ee2672789c2f905f628a2783c28127652bde1798af69b1b0a5c0788284937f41145794891a08a26523fbc2971ca226fa257d38713c5024e0498d8c84e712bc139462d81de1fda257c0a90d9e186431684af209a3042257c89101ea12ba448c619095e18b405486cf182208444488b910a8a26ca448c62d11223c1c35e8f13232a18b480cc4f317593c1e3168f06a01f19b441a50039fee26ec29b89da9fef151429c8be8842316bc108458386ce0a0c60e406380c6160c74f83bd1d5530c66188e87077243da7fad0f907723a227f7c0db27d93f964eb8537136d2f9617d8a26950314e45f244af8c32432482684af0c5a2e82257d0c90b5e18b454084af09fe2cfc78980a91fca2b0451d8b910a8232027f2c0030c32327c48c44afa192186468c902f0cd212ba7bfcdc10b3512be1a584ae950318b478980a911222cfc5608a3b136642141348a809e57150429a8be895ff2bfc17882f7142d2bfe51682f315fd3c8e50082f315453c4e5e3866114753c1e0548ac09d2b150c2a089ba9cf30bc417b8a109c73081c16f4d798f36183a629cef118a60b2264fc36526492f661258247018e023a46fc0dd01f121e63118c2a85c3188c17047fb8c462df228dc62318f2197c5fd44e38cd23a5226cc36709c508461b99324836b0a1c9d940a989b218640548211036a09cc1b6850b1aa2128c3fd41b589b208442d780030c3206d4382827f19de128c07b84a51bfe23dc0f18bd91e0d06d626c85af0d9a000c30c8d792012175c9cd837303c606d4271421189b2084428d865b0cd219ac3118c2b188e2a1c5fd824905ee2df228dc21104e6136400186190d6e188c6158c471812483441d87df250627bc078892303a603ac795421184fe02a426c86cf0c321b3410887050e121c34677851b10f2175446f839523a5237e3da83e709061a0a43cc6191a321f0c8e9451b8c321b3428b88790a36165c23590388423136410886190b5e175c9cb827f0696413435b84af17aa303452c8c190cce13cc2ae9191093e14dc8ca82f311be2c52257c6b711c213fc64f8587095e15045f4421189b218642d785d7069618b45d08bb5175a14d41084dad85fa33fa5ecc5af0d9a460c642860e8f0f19ac5ec43718c462a1a054c0a904e6136430c837109be38e41b68dad248e0fb41f4845f04fe2f8a1b8c0a904e613641b8836d1b360a543c34e018f3e1cc23c3c4d906e202a4139836d1b36075c30c8833271203d40e586af1c02188c57089ef150e1e1c5fd4e0189b20dc4054827306da366c0e981e69b37000c30c85db172716c473c4833a64a1a6c35486a10d4e3dfc06c810503063c8a1b8c0a909b20dc40eb862318d22a1c35b8b7d04d20bdc700437186e202a430c8623061e31a45be91c3033622ea1ccc271061d0dc6054924b0152346c1b884d90c3221441558c8b07323bcc0f343998c3209cc4bc938926ae188c59682f116f90dc63118c2b0a7631a2170cc790cc22a1a139c62d0c462f12054c4d905c202a413986190b5e0db436683e7072e0dc405484d904e60db4170861907ce0e542d785db1af21c1400181e303b637fa139c6cf09b20b8405485150b5e1b3430c83eb072e09cc1b8c6830c1d09ce36684d90b5e02a4139837100060d840f186cf0a2a462c32380dd005d09ce17080a90d9e186428a83ec836b10246cd40a98c32136482684d90d9e000c28c8c7504fe02a478381d303b6191c46d8cee815309fc63a86cf0a321364366864719de02a43e192ac815313642d786190d9e2e4c13f8c750a32191c67782e1264a21e405091eb04e60a5432386cd015602a42b080dd23a620cc1cc8a55248606d41008e889e0f16bc36680030c32176468c870506ee0d9c9ce8dfe972716bc36685d91a321c143348b9290f31b3443c831689c716bc1bb8dfe85c3186426c851b0b5e1b3c00184e3272e0b8438284930b3e1ed407d839507ae0f442ed88f703b637fc789451b88be118c3da42e189c616bc30c82e125c61ed2271c5af0d9a000c30c848d0cd24c94817837306ca) (ReplayFast.packedGroup 6 0x1f7c6138d3f18b1034e04e80d30d7a1b4441d881121ea072c36782cd01ea2adc14b827b0cba1af4368883b1042003c8ca8aff195e21ca007c6bd0da220ec4088da10d5e169c418832d21ea00f44108c8910721e342558b152112003a069c0d316f50b7e36782cd16c20a7e4c380d7913a190471540d3813a1af4368883b102243d407a81cd0da220ec4088da1069643d40e585a70cba20845ef86571459016e24c8d5080af1b3c04e82cd00ae069c16f80d313be3f147e086410c720f8c1ed83e1074a178470b8fbf1f7a3eec02d87fd06521ee439a835906b6103425480d681a71b3c16686bd0da220ec408865d21ea072c8f080d3230e413c1b140d38d9e0b3435e86d11076204487a81cb23c2197425486bd0da221143c4883b0f2e461c1b1829f01a6262a16fcb7b0d9e027416680570d7a1b4441d88110cba43d40e591e105bd14ee10f824a85bf2de48c38cdd1341015e367809d01ea0b7c35e86d11076204429d817d142243d40e581a104f6015a29dc09d01ea0b7c35e86d11a9a309c632853b093a31626a6c6cf013a1af4368883b1042204432e90f5195e072c55b932919d221ce178913710e62c3a16fc09d0d7a03d46a68ba91c72393c16f4e398d7a11c45164d4d96f603d435e86d1107620846578bdf96b221cc5a44bb783be2eda5e7cecb050247849b581db170d2c9607980ed126d1df617c877c9423027435e86d1108a1e240be8bdf1c7228446468b24949b07d4856455f9262247c5e7429fa31221143c488390f1a1af417f829f03de0c7a02bd18910721e3435e855f0cba015c1b184ab039a293266ec53f19d12f9e18092e094f7027481889f0940f353453d47438cc228b216fc09d17be46ca151c2f105ee281a105ca1d05e62bba06bd189107638cc5f3400fa31220e43c6883b0f2e1af4357827d19ba0b7c10587430546035c0074e399c720bfc6a68a769e0f0eb47464caf8cba32ba455c6fb188e3c1c45549239aa619ac4914f2399760d2c7b04e7ba1963062657c55f0b4e4c5c5e1c1cb0696195a510c2f905ee255a491c0f1124525a617c82f112d1253617c82f712992656510899516c22f0c29c8b5c9637236c10a8f0c9157299c4558b1a972732bc3ae8b929a5734ac9c48b93195d397e17c92aa9c5b26840cd89e49ab703bc07b898e9823354c33590091de630724efc9df03224ad45b9489d8d9e304223ec5531139030e061847c929300944a4490d98da243207dc5b701f504d60bf81349aab18d49984c9f86764ab2648c7071ab531b62d88c9e989f1abc99141e18e0a0784125453b8a763242616c66318d930261788e5e93ef09fc4fb4b2184aa313a578c62f20dd063e32f818e956710545904949802e252205fc0bf1565212e0b3884a816b14dc05a4a1f981230b24c7cd53131d246648c8d8c8caf14bc32b8b5a93bf266c0cd89de905b011c4164a059cf638b45024a099412287c1798af094130bdc1788a0895fb45ac2798a8e93f325ac17d89f8951f288417d899494172a3c17a896a940b39ec57946bb96ee267c5b1855b2125015e35d86d110721e3441d8f23129e1bfc2d380f51416015c1798af115fa2bca02bc6af149a288402b8a049417253c35d80f50da220e43c6883b1e461bfc17b82f1149a282c57ec49b1aa928ae8bd8a2b05e62bf28bdc2f705e228528b5c2f705f213cc4ac5167943e0bec4c94a97952e264417d8a1c952f0bdc17c895492c7258c51582fb133d258e17b82f912c51aee35d86bd277e0bc454b498993122bf417a899ea26f2c541788b58a24b1a7450d498985f20bc44c4509d86ba06aa842c3490d3a184a83bc8ad22210e063e18047070141162318490a0731ab43e184c120ed1c563f48d5081a714fc29c854501a512ae35785a719f612ac38a5031860e1df27f2cab915460c043be4bef96b247944d04be796f6309c5cc89ea8cf319e49f6496f92de150c29a897092df2b1429c896e949b287c504908914991fee3fd89d90a6e26e23fdc5390a8a2f9a257d387095e15145f747e986be30721b8c09d2009050671c91db05fe4aa40a0903112b109ce07484ca8493153c1b4923d205603a62518c1c813b1fa405486190d9e0b3404e82490f3e02a436787e904e6000c30c8aff05022adc8f680f1123203ac49b80e90ff60bdc1b840e9993e0d84074839508ba0d227b0c6ff22f53c864e382f916b129a617b8a689e270e2417447e98fd21adc12486ff04e63c4c07a8f609e2702a48428f1322fe464441d88430fbe1d8494191370a16104c4c3908501fe13cc14a811703fe3c827b0d13709fe483441d87df003645fa7abc9c71a72274a4c3c50b0e93104c3a447e98fd24212461c8c3130e0be457c47e98c524bbc7b088390fd245fc9f88c589b374c0c3564d5982fa2bfa652cb6100362d4a5efc17d1ab125e64ef82f916e5230e17882f51335117622e83e6838f14140e3487981de188e25188f68a37310429e8bde8493146c07a824889bb1d245b242e190f212da124c2e1226e421412492ef0a763d84648849b22fd09268bf84ff210a09cc8c488390fd220ec3ef86bd0c32126c07f84dd070a09242428f5709650926719824923190b8605486b704e6188c9cb861905c24134864920d232a21143c488c30a822b345ac8d7f14b1230e5618a491afe2d2243cc4b30a82126c5ef462390f2)) (q (ReplayFast.packedGroup 6 0xcb45a2853913211956678879b127111566418655065611546e24691a3ee10ea2e0c969141515f64a689f88adb01c40368d30896b20443ef85c10d2612d226ec07100da092a250c5a719f62f0c87a432d8a8a14dc4cb4115822a0bc450742ffa3ee0f92146c28d042a0a8617788d51cc5092663688f71219075633490291891045657b8a2480b7242c6e7400f801e016c08a84f315a5045600784ff09e6016c35e809d16c6302c36988450f1203d460f89d080b7003c839805b03a9035e3ae926510f23b9a02dc00f09e6141c5d6800f022a13cc282805b0492027406b82a10d7a1b4c41e84df0d5e0db466780df094603d457e8a670cc246cc17f83038a7230ea17fc875139223dc8658b9313690a8635e809d14be2c6417b866102fa46cc15089ca8493003c2798b6480b7003c28384f3188a227436782490d7a027402d4249801e03d435e809d04921b4c41d850509e604540078a5f038e272c69182a18a7230d2124c00f09e6045435e809d0da620ec07a8994822b04540eb8249001e13fc15086bd013a1b3c369883b05fe035c55b86bd0da621143c48c1f12fd0bfe00786cf0d5e264c27d82ff263e2d041b582cd19750bfe0eb82fe822b0274007830301ae1af436988450f12092427f82a1183e027436789c3022a25fa181c24914ca003a17fcab719c10926367824903ae354c6ad85830341092635e809d04921b4c4228789183e0bfa02dc65d0b4e016c8d4827b0ad90bfe35e809d0492003c06b84f30542027436789cd1302045632e81148493003c28384f304920b7c59b4249801e141c44e8249001e13cc35e809d16c2197402d827d013a1b3c579811516c10926007850509fe0a841248b5109fe14144e082f9032202741838c8e8493003c282850709e60a8435e84df013a1abc17f80d70da620ec12481d717260b7c5c68df31359092635e86d3108a1e241248c1f1359092635e83030da621143c4883b0d5e2c644e58c3f263e19742d391a917b6072c3368249042a48c2181c6cf0dfa0be44bc811513090bfe007850509e62d7a16fc36d1ab50a8607a81d5a192003a0cec6cf156d04562d38c152351035e35e86d310721e34178827d05fe0a840878c8e80b71b4c41d86af0b4e33ec418834b00b5003e0078ae9001e0b7c06b896314f6067206bc2df001e067406b809d165e30244f840d7833a0b7c35e800f0d9e0b3404e91e103aa035c07c80db1d7e0bf43be89c50daa276206bc6cf059a003c16f819d23c207540e781d724a21ffc04e88db022a1c5436780d6822b027435e86d1108a1e244218761212e069c08a811b1f3a07d414d832285bf003c07a8c2f0d7a1b5462f419d9702003e0ce800f0d9e0b3404e83030dae21143c48271140209a498d8e6b021a0b7a182d1e104bb322c0e58bd2833b1b3c166819d065a0274181819d001e1b3c166825d060a25dc57185a70d224c147f243058dfa0be44b4889b12e50c0e0078ab8833b003c36782cd013a1b5c41d87df033a03d46a98cbb12320d2c1b283030df612dc91943038d6e2b345618f231c89067604e800f04ba03d457186d71076208440885a70d2236840e5834b0cae2b0c65a8acc82930a1414b411983262892007c19d001e027435e86d1108a1e2441d87970d9e0b3439c84dd02322f3c04e9129032230243a44119823213740ce87390f3e09c404e86bd0da221043bd883b0f2e1b3c1668149255626cc4b2912900c209a42be91e08293142c85a89870955046626e8739033a003c04e86bd0da221143c486cf059a0d8c5f58749179e1af436888450f120d8c41d876d02921e7c8468303060a0c94421876102321b3c16681a71f8a3f0425085188e934c6c50b44a1895216ec1d2836d07c60f6c7dd8fbf25d6385c7de803708960ca42504149926a052443d44dd833a1ce43cf809d0d7a1b44421876113421d0c66e8b7917de1b3c16684dd167e01845b280ff022d1376285841309b91ce60ce800f0d9e0b34196c32d0e6b075c4168cba86c70644716432d9aa6075c65d8583052d0a7e0308e6a833b027407a819d053e09c400786cf059a0d8c19686310a2e42d43a484ab84d2299a1b1c41321723d1c13480ff14cd0cb60ce829f013a1af4368883b0f2e09c400788392326208436782cd06c619841348c81065a22aa1b1c89714ce2a1c48c80ff03be00b401581e9020e3c92196c0ff05bf104c798429f833a03d4007809d0d7a1b44422878910761f7c3cb86cf059a19ac6a981d7197624648f092f906960d941708b14833b03d4007819d04e21b3c166809d11ba2464016802b0d9e0b345b2810701fe13747988f470a2e18c46f681e903ea3c920cec6cf001e03d404e86bd0da220ec3ef82cd16b2237465d891906960d94170414183a60682069d1c31109015e05f819c801f034c00780570282027435e86d110761f7c4cd8b530a86329202bc00f01a6015c04e82df0283397c4f5400f8282027406986cf059a0a7c35e86d11076204487a81cb23c219748c383630e72003a14fc141013a1af4368883b102243d40e5865d01a61b3c1668b59134247842a191872009050602b809d0d7a1b4441d881121ea072c32e80d3108a1e2441c878d0f2e1b3c166829f23c2461c1b19003039a050433692f92062262a0a0c141142d0a7e36782cd053e2d92069c0f501a6027435e86d11076) (q (ReplayFast.packedGroup 6 0x3bb480b4e69a08e401c0f88e689e57426480081ef207d3ca635b900323653c8e13490989e2f07e4829480d813e2032010d329004233a278ac0a31b53026c0528da9061d2f663358ecb0457087c5ec4021804208aa773c6690b5e239c2ee4ed980e201b404d91e68c473b9c932875d0c4529fe3348ed90bb1268e4d18a7e8c0f181c0f34e4d806a46ac7264f0b85f2482a783d32f17090ffe17b83fe9db343b431f474f8e9e43d276ac2811be53b4647985989d830a0415041418506050275ccbfb0cc631c266cc2df0c7e3042605c6312099204e0e688128e6b0b3439a4a5f83d23c3c82b45058a0a297a580c297039e307252fc4f31395268e28284f314bd263661d8c192506276a17ac98d13460bd4580488f99b2302c4474e2b98fa197463b44439b7e110a5a9d0fd1e0e43ca2d6c6b316a50d362a48e2b0b59095e1a68256991f323c6004eb79d9637ca733d2890afd397e6a98936931b0be4178898c9cb30a4481c4e4fa57a00fc679808d087602849494c259c9606cc6128cb2858f1f0c1634e4b9f0202ac8aa47a1807e03e22dcc5b90f412c7e58f82ea9c8b145483b4e3b86020cb24aac66512a938e607780f7005e1f0c1394e2b836632ca496c19b12591a363468812931720e48c9898a8be316942f84be799e610ea4c5cb8f0a8627c44c58be713dd2e3e5fc8b8f16291cfe39f85430a6a276a17fc2ff087535be58785411629200e6b78802925b06444ae44c3898624b250ec6630cca28726f9d36b1bde398a3c1c3690f0537be10c88d4830f0c041838aa28303061c0c093ec9bbb150499f4dc581160d7497f4db59b6a044c0878dee9b6b38640888f1494db43245364d9b821a3d4a6c6c4c71ad9320640a857e97732ee492f822d153d26be07481a91839269e6408a8c912b269c44a89ae9adb282c45a4cb3a57e068c2d04aef81ee1c52549caef152632ca577d11b1d220edc88e4aa9984a166a549c3c307523a4a184ca9306120c1c5774a9395260c045544d4d8cca2592698c85b23be2f8a66ece1719ba3eea61ccf4d0a4a3c2a614cc330a6a318a5fcd207185d2f262f285e320d52ade2da8ab70c19225e355889695e72e141788b3095572aac63b42a38b6a42120adc24b02b61c3a105c2a30415187630e830917922bca433c867079649dc7574aab8cc63002123cc39048d0d36698834d18512a565558301060e2a521a6c34d06a22fe2698c34f06a22f5a691c899040e231a510ca2122cd33c689790bf03ee41b2670d01b21c916f62de89de8e2b236c38a464fa2564284327913099bb0eb47de48138d62204a65acceb0fb20baa659ce97075a448a657c31907c932a654682fb13e932967669116991f0d4c6194c899d1a3f140868f469903199463b4b139626091263acd8d039e0402507c7070e0a01749608a0e982b190460a496792ce3b544c647b984fe237c3fe87b8986b18fc4624c318b42166c0678c2588c2124260fc62518f5302657e89838cfe22c2490c4c7218d23d617d80791951202692f81f11f3d0f1e21488090783302447a83cd07820f1c751457f996615fc4908982982b3f842904c0b877e0ecc8624c0991ea30241e183bb1d79302675383c922912fbe015837e97d707ac1874bdf9fae3a9c0868f5c97a7119c21e4bcf81ea144a5e1c0f50a2d2ee67688ddd1db12eae2ed8b9f8b6616c40804b8d974a49c476048f591ea2e341de83bf1d852e3675c83c522e12d7e2a8855306f12d4617d9004968b09143374b4183d20c3a58fcef1057d27e64fc8e468a0702745e5437d80920df2135c50304d52c663c9875d11b52c261b38c1c95fb493c5e34af78c822312569d1fb1189140e63a8502959b153c2214ac3970e0bba55bc69d069129ee83181111e491dee794877a94cb39341d48e4a949f293c2f285e721fd293e82e85e320d1290688590f308363bf2417c82f1c9a178c72c49f9a0ba0ecc8304103820636d24c3cfe913f23b0a47ad14d228a0f2c75248ed91da499c71d81f5202123b682993391ff1239e02388de916b011c1bf482f8bca20ba445d289130e30f2436c8f511ce22d4443886d111623b2508c5d31421270e4e18e52944b42c485783ad1cd52846527837e941f11140d24a0b8056006407c49f9821a3daa4e4c6fb096e4ee24e3c2911b35270e83c83ad20fd270628b84471e0126162468d6d049125a64c28ff3075a25a24d6c23523d5265642d91df1d9d261e2fd885a911f39bc1d38e7080c7018c44749859d6e399c3278ec8930715fc8c0498189be0f0c1db8b1d03f6409a4bfc4610b3525ee761897b21ad25e676688b092ef19bc612824492d345a48a9864f2151253632285e9074e18223b0c761129a0f2c1de8e80929b3a341df90f2919b31342ae8c62913b30c444e4875919a21d478b8e868a07140c2788c42926b0dcc24648dd8cd220d2455c4d721fd2276746910b076643f244dc87b22e921e668b8878912f1aa41a4487b8b6a16dc60e477b8ef643c223ac475180121e658f8c4090eb49ec1d38e8090e749d4884482d819a124a3fec297008a472a3dcc60305891e365d58b9f19aa2ee23bdce89075a43e23b6c70f0ba218ea3b0d10b1d0e0f1487747499c4e496c711473f983214e44e347399e561cfa368c6d10a8a14dc4ad46d192aa14e452046bd8d7a151429b89828d7b2c2429c897c865b) (ReplayFast.packedGroup 6 0x19d499989b5119e1c4a4bdc6af0fdd248e007858701523a54802491d801e400c33188e181524012456c54509f520ce1b98b188e6b18bc54d44b38b6e12ca38cc1d7124506a625181a88daf355466246a986e620ca22ec63108b916163558e3685170be465541ed89ce1612060c0c103d90a26144828a8d1b15046164587803638ca27dc68d236502de050859f143501fe05b807e84c325fc2d04165806a393471a412984c2013405e8165025112ce14490348963353c02e4411a76a31aa1bdc36d0c623462170c5072031067630e88b3070e2502070c25f1be1008680b905903de42b200dc6cf00360384007819d004203d486442679a3621220cec27f01e221446a98b9f1b9e03ac49180f50dee067431886cd09b62154133852e833b373c31f89a121a6242a010c01b001e09fc42880e101e2354c5cf8dcf0d9e03ac49180f5033a008431886cd27b621541bd891f00ba378417e82ab23350086367801b01c2003c0ce809d10a2354c5cf86d710761f7c6e7834b124603d4208864705c21c8c9378531096e48cc89b802085c31b3c070801b1aa62e7c6e78923001e2144208863f07be027407a819d06960b842aa859902ae11968e1878685c31b5c41d87df158e0b845fc419d81e2354c5cf8dcf01d6154c045888514fe034c648815d04ee136c04f891c81c312cc00d8d53033a373c2d986a90cd616bc0f386cf0bbe40a434d8d5b013a1cd425880e125fe42ac24284fb007e021426f898f07ca3e542328dcc81c3038417e8f5c81c3038417544fb8036067404e88d910761f7c25886cf1b9e1aa46ad84b30cd6177c81485af25fe00fc4c78f9505fa050c5fc8d3f131912c6367801b1aa606746e785b30b621aa46ad8735096619ac2d781e70bbe40a465d869b013a12c426f88ad09f60bf4186921111e615542cc8b89195d12c600d819d0d9e356c39a801b033a32ec04e88d910761f7c6ad8dcf0b5e3a5425985b30d52079c34d84fb05fa050c5fc88e1096113ee08182c88967006c0ce8dcf0b661aa436785af0d36356c33581e70e6a2f6427d82c901b203e401f853a833b1b3c1a5801b013a011c25986f7050247840ce897b170e1c6417585af05fa262c1b584470dae20ec3ef814317f2161c25b854313b5262e2d786cf1d2a29b436b883b0fbe12dc5fc814292f7354c66c8b0909822ec238cc6f7008e2e1c6af88e689671b3c00d804709661aa434d85af1cbe16cc66c80d9001e079c5ec82c909f74a5c10f827707ed12ce367801b1aa63ff4259863109f62e4c2c184c1001e4e0c677805d02be4a5c047877e89f71cd476590c70d9a3b9c0f08cc1043e057c1fb44b380361b3c023866b14fe33641238ecb043d006e4c580f5013a12cc3ff8b9f09f6176c2ee865b0cd21c643188a610dae20ec3ef897b0e72006a4bdc6d7107a1abc8c28e7b17a91c6604e898b01ea12cc3ff8b9f09f6176c2ee865b0e121c34334897b23c213fc38c497ba3c20a0436b883b10721f7c41091930e32006c2a087db97fa4ecc5fd401b9a7e33a400d93f88e3305f45fc8ac70286155417e8ebf029a1674506859a89f7262c25987ff173e0a0437b80f509f61c640ce86cd0f86040453086310fb51c66259898b09f61ffc5cf80eb0e3218c4485819d0fb703ec0f18c928e331b3c4c584b309f61ffc14086f701ea068413886cd0f8604040f1851711d913ee367898b0966478414080f5013a13ec0ce89a102fa38ec27f84df0ffe2fe456381430aaa0bf475f812d029a3b4227dc34b131612cc3ff8b9f0d9e027453f86d710761f7c4bd82e1131605f42a6809d0dae20e48c987ff173e03d45fc86b70e3249242aa82fd1d7e04b40a688f30b3a166438483e10bb112ce4c580f50d9e027425985af001e214436684fb1a321774318865b0e0a19a422386d7107621143ef8789139236a44e344fb8fb613fc04e898b01ea1f6c46c88450f12296c1b584fb14661c7c9534a5b9316027407a87db11b221143c48f291412401452d8b590e3e35ba3edc34b1316003c13f80eb096609c407880f5013a2e3c3ed849919de35d419a891f25d2078c2ca4b8f8dae21143c48b59162b296438f8b1493931b5c4228789141233a45ac8d6f0e3e2962259c6cf0966262c07a809d171e43244e44b8f8aa619a453f902b173d272636b88450f122e3c4e48da98a822d246b78d2b8e3e29224e4d38915fe33a2259c98b01ea43244bd836b09664e0c6ba44b38696262c007827f013a214436b883b0fbe03d45c784b3093225ec07880eb04e234ac35682b313912e3e5c78b589a57172478a893693933e7c48580a31b521044476497b931603d44bd498b931616bc79886cd1a56272472d924c93933cc413886cf1a5609fc4e491e10a2e111c9f788ec93931b3c695894f14c227240ea8fba93930274695834b129e1b5c41d87df13921cfc9ab498b9a563cc413f8eb71315268668d93ea931734ac8648d2b013a3efc36b894f200a262c5ac854313413efe04e8d2b0dae20ec3ef93b91a7e4ec27ddce9527124d5a7cfd269039125ee04e86cf04e218fc28b844712f53ca627f93b89a571e7c04e8b931a563ca27b0d3b312c538ee138863f061d1af671d86bc9aeb017413a8d749e6306747984f5d90f24842798c6cf1e61396e72d870511bd3d36276938a9e63003c18882cd04e23c1c55290ac9ddb)))) (q (q (ReplayFast.packedGroup 6 0xa4414a804708ca19ac2e78ecb170e03e40f480df0bb232f439086dd11622bf421480c9214e213c58983150eb63dda2ecc04711b9173e60884c90dce49ba232c435052a0b3413884650b9e1c84373898500522d022e7c5cf218e19a490c45cf84e2132438785cf17d511961388295086a0b344c787090dce1b742ec86a708c9263e0238413052a0b342f590c70cd232f446ec6e10b92237a2f5c2710cfe27fc1b984c921061c3c2e7842914762bf42f5834d15fa19fc2b08ba51b1e04447b845df87822a4437086268bb7430c81281fb1d3910d61668291052a104c5b1843501ea09440758bab01e22e7c37086eb131e1774356862704e21c3429d8cc30bb6487c24683571b823e042cd92b3029a2efa2edca3b15fa487c138867f06ae07a42ed814d05a64fb495988b3043a350473445db84e22d5a29dc67f15222bf451d853b02fa2e5418888b3226114ee57e82710cfe47fc95f814d27da0c444599131218609a452b4435852a0b3421a86eb0dc6177c2ed866b0d4e09c4232d1d7061d10d6166829516c6104c1488465266a2d843709289091a429c5c986691d961c3c21a8e6327da14ec1388be711b92d8e38486e70bbd2d86232829508260a4416693350dc2189c33f8a9115fa23746ad85b3172a07a4762903703e2424246eca3b11ba3b2c5ca81e916c123761388afd0cfe069c07b88dd012a15845d28d8f16323fb2232c413052a0a441668721266a1b842328bb116c6384c427878696c71c845d88b690c4e09c48418be716c52efe9f68219177d2f9e50591d31d6e2ebc5ecc311177f2a4c5dcc8e512792d8e3908bb10cfe2bf45b18a3a976319a48d14b63a1062d8a5b4c54911ba3092232c2cd052a1c8499a8291069a282c765839f15222da4335926f234a08ac0c08599155a11925b4c2cd0e422e3c14a82910dc22da25c7d295174e420a5b4ca3b04e22bf433f8b639416474c75b8baf062222cc6a090a296c309c447648fb9c22018408791cd11f649ca5abca3b16772ee47088b198226043c8e69273045a3722566ce4d20192a6e0c98191167529fe77c8dd3075a3bda22dc04d00a63a0a22cc45b08b243ea439c8731d15238e33f85610f7e3292106c46f0419115e82e845720c9231e6b1807111c6231c44c894706023c8a4a3cd23128d29860388e61128d18f631e861b0445296e0548f068e6f16bc366827f0c5e4eac52889c510a21c2438188cf127e1cda528c62f0ddd28ce1348a829437213c6ca49f7a5c60f9a4f1c1d710a12756365827f123a074c42849d184fe1b2c49180ef12b621424e6c2150965272e33f83f08a7719ac29d49c99de600bc0ec890c8b6719ac2d981d10bb9236e353908111b520b641683e4911b477444649c58d961c84377497f8d9625fa4ced397090a42ac1b5899c816b16a405a49bb814220fa4dcd2011a7d219e4338c368e871d0c5c049b58322272a4c6c5530cd220aa347c68f0ac9262e4808c1c90271b34409497f8e423d62397c6cb0e5d248e13f8923123a073c428492384fe2564491495ba496347a4acc27f10a203c4075821b1a3d248e765891d83ce245664e8d1e919f00a400a802b1bfe144a23ac5610f7e123423a826b0a3245ba461c673268d225e0208cf288eb31bc23a8bca911b0714123452b893e14aa438c54f17ce2b32437c6b119b5204e98980d91a3d201e0508487195d1fee1438654848319b4120818c8fb708547b1472f84fe008c05180071ca904e6366827f13ee1ff406f9313058617e42fe85f525e21bdc09c872e8eaf001c2fa8bbe8e4f03ac2af471380e24882369c9150ead1b4614a893a8d7b104c49d46bb8c2e0f6c307468f8e4e0cd2346c3df07c6132a33ac6651025161e1668b008a0f449c2f6907089df0fbc99044eb872a225a24bc4850a960da47ad850b1aa216842339295087911c66bd8a6686ab0d54299853913c90d56628853f13b5063600d818d17ee0d161a2801b031a1bfc46182810d6e0274369835505f2273453a89d686ab027435b86d305022d8453a8b6a868b006c0c68355068a003a1aac54513d50d160548587200906361a2818d16920be44dd4345801e0634275834504fe19d427784a905f21bfc05486b711b2141c1d2868d092e33ec1aa89d314ea11c44ea44978a0a1adc4e889e3212e125a346c7ff051a2bba283c00f031a02a446c84eb05f220ec40889f114a226ca277c2f905ee09fc37f8959232229d44ad4345831a0d14275c00f0152063428386bb04fe13ac254867509de0e9437f86b711b233ec1aa8b6514ea11c45b4450789de19d43ff818d001e09fc27580a915de0a3437f8a8f213629d47a544ef801e13ac054801b0d9e190427785a7167e0d3c283888c89df2d8c59e834f09de018475384c71d8519d68c3818c89d7063400780a90cea13aa1a2c2f9001e02a41a286758cea3c821a2c345138919d61a9868d0d1e33ea275c34516ad11c641c919310762084275855b14ea4bec4038d4b05fa339c641418d831a161c007819781522fc4802418d9246063407b80ef0ffe1bdc2c3800f04fe247405488d9200a065c23884db051a03a2238c839232620ec41087da832f1adc3fd84710da106362c38923001e24740549005031a0cb435e81912439063646c88450f1220e48c9856b0952264443889b910de25f4180923b261a050c0c6819704aa) (q (ReplayFast.packedGroup 6 0x51e6c6851314163b2c26f86c903ca09c49cd8b610ee6051c386859d255e36120a3c27103ca08ac46082a1028e450445d8abd15763c620a3c14712da26a44d289ab0d8e26c20a3c191154e2cdc5998b390d8e2cf206ac29505220b3404a86c901aa1bb4384870b0e4240bc0a3887b1c721ab401684c1273647ec15081810b79051e14a8095059a1b243768709205e1c8438582911d96282c7598147030332041e04147972a069c20982d30432261c92f814703fa2a7a0a3c84f088a00fc8a08ac281ab0b3404a8413052a0a44364862f0dce035407780f70f361ab407484c109463bd40a3818104a20a34337834d214e19e21a6ca910c960e6c4dd843c84a31b2407780f70f361ab407484c11dea0944251834d102a123421b900f17b230148fd92d0869b1b2407780f70f361ab407484c11dea09440d384a3152210d42fe88fa84a3213c9648a910bfa3c320c0c2cd012a0a4414a84130c5e1b9c06a86c901de03dc3cd86ad01d2051c77a84a3097e13040c0825105420a348fd866f0a760c2c40a928d25a1094607780f70f361ab425184bf09820d342d08815087e403c21b8250887f1ab425f8c24880f260456683a91cdd0d365c4839b1522101c0668dd504a349a45ec4181800a12420a3c147174a15840c082a10cf247ec055928d224906060d388b3062236d489641479dea12fc07b8c25069a403c002848119e628ec0a382a123f61a0c892414791660c446ce9269101d035616686e7012a18bc209829505221b247658a0b1d6603540a38b95030210d442781e511d906065ca81a7012a0b3431786c905223acc14a8ecb0dce104c10c818104e228ec54f8269167d06068e38181171908665ca81a70432079440442199d4a388c54d8894828f0b3404a8291052a104c37380d5028e035431786c91d663b2c10c87731bde0c2c29d42199d66282c10c921f27da036c96f8e4b237a39cc61886ad0bea23ec4764219952216642fe85f3073608347254147852a3b2c16686e7012a104c14886c9028e08642a58773091209c451d8def107e068c9b591551ce61ab42fa8b3a8433487c9f680db25be392c8de8e7318621ab42fa88ed1c22295c0c888b8828f0b3476586e7052216647bb81471ffe08620a3c291012a0b34317859923fe36e408e82951d9607940c586e70e1e196c5cd843f04a223b452b8147117116660c085990a8f34546dc4251859a1b9c14882510923470c61842518302470c2cc40d58c5e1b247598a0b04a2069c5ca80d5086a2054371831115260b5c0c984c2886b2a442fe839b258623b206acb95034e22cc2a38b9b01aa0c447e4901f167e447474b89df03f610d2128c62f0d923acc5058ecb092209442a591c70e1e09c410e853b102a177e21b8bd88a772a445c7864b087909467598c2514163b2c386825123a6478c5488e1304562f9a248cecb11660c44248854b238e1c3c1388a3b043a318429d8437101d14ee5c78d4103ca3caa248c547167e2e6c4598ecb087e1244387865b0e661d9c7ab88191721124621f8b9b0e1a38cc11591b704d228ea128c2710e1a08aa04ac0950dee0c4402e83ef023e06743264095859a025414a8d2f1e2a1bac04a82cd0bbe0a5414880f5004e0e7c01281e9014a026c37382771db218ec47688dd04a22e54248854d0a75177e1668095052a177c37585eb9a5e3c522efc2950522025416687ff004a004c69b8023020e029404d82771db23c54373863b106621b424885eb0bbd1b8e7e98fdd075a388a2e7ca5704d219dc79990bd157d10d62df91b6812b0a5404a84350b9e2d7c31d82cd052203d4759837912921b7466381e916ad173e21a8295059a18ec2e7829116821b8c31381eb0c762d8c03145cf8c7619fc57e81eb11610b4e5ca85131631025614a84350b9e0b4c04a47738e4246922c6c01517dd0b4e4ff863b059a35b46c684c908520324169858d0ee61234427843104991dce31d8721201e22a22c6c63b04e22faa169c1a71712163421882d28b9f025421a8d6d052a10d404a863b059a130458985cf0dba403c3b9867f15fa07a44584b13812a130421a863b04e249ac18745cfa3ae2c4a04ac0950b9e10d45b44bbf8c4a18ac6384b69859a1b8c14885b994163b2c2dc4b63909e0c3a5b0d1c3061d173e14a8b608b7b0c442b081a7174a22cc2e79021223e16f48994b61859a025428686e30dd210d431d8291097a131431391d70e1e2c4c031848d16af00141874b419cce177a04ac435052a025431d8a0b073e15fc76581e916252c6618888b3225e407c0ff8e96962718ec60448a9986245ca04ac435012a0a54148863b059a22a438587210dba38e42b08627051a15fc18888b3174a408489981ff1d3122a607b8095052a0a4431d82cd0dda403c34e8ccf0996069c2b0848d0e1a177c12391fb11522eea04ac413052a0a4431d82cd1626025434e862723f215fc0d38ba50ac228ec2e789df039a4732589c2710c763b2c5a0409584e20a54148863b01ee333c265854f034e158404a848d0bbe28ec5d28d8f1632173e7cb8e2503fe3faa232c125250110d623280f5086a0b3414a88dd0e32173a4c7c17d1bde4dac0a68f7f23fd237602382910dc21b9c128885488cb10d416684650dd21d6a2e7c2710b9d1d6e26389211762144a2eccb9511d9173e4a48b4088cb19fc21a89ff059a) (ReplayFast.packedGroup 6 0x2e6433188a30ee62e42004c7210f3a00845e0854d001211f4583881d158209f42e28bad167e1854040c0ff1a7602043c885550f4e4a7c2cd461580422f04390800908fa2c1c40e8ac1175a09f4361879d0d6214345d08d3b09361e3c30a88308b8b0bc459f4009975a00245838b3f05e200845e08b910cc61e743588b2b1769002607a802117822e445d087eb0a822e845d686f700422f0400e8bc70fc61d442e281cb1e5e00248f0479d90aa2b041838b3e893f127c2ae879c90ab0bf442a8b0705961b2c6c9485586022cfa39bc6c914a100864048b3f0e6e2b04010828123c23dec0eb8a3b04e209a446290490c5e077c5e240218e6e2b0459f8b0706220bc4010826304e22cd40eb866b23fa2f12010cb3f0e6e2b041838809215a09a451d81d70cd647f452f80208e6f2cfc40488f913c628ec13882690e6e2c1c40e8bbb03363e9c6d58b4c8e6f09fc36591e103a61cdc48e4833864223bc684482d9e8a3b8a40ec82d103a2e82416cb3f05e22eb441689b31af606447fd482d85962eb424d8721245a137c36586ef04fe214402280eb0362256c68f8b830c5e086c3368bc11bba2e4240ec2cb12fd203e0eb801a90130b2c04a47fb850e268465847bb8d9a1bdc26c828710a91e36517827689af133426b8f6a8eb728cc5bd46c784d229ca0ecc1d903a200ba33cce7f20b207e4874464f841a4332316d07f099e3c9a309c613040207e482546139cda07dc724425b881e241c1958c9680d301a412d932a8bef1c2472141ad859606b22efc9e11d76064c5ba45dba17e407c0f7906c86c738b40c9836316f117663848271268a0e24125419594ee065451345cf8dee1f243fd4279994e09e2220c06d00e611022dece850b733a2c2928e048b3b02a427d410f821e0444713453b82fa340a20ec8cb10b908ce358866710221e143988d73083a08ca255cb9f092319a4876446786220172224c5f71a0d1116224840f0f7510d686a820da19e3ce42668f34806b083401a843503de39342688de8886b38d42688de6806b00d40fd81f51e350ffe0928684843b29641348b58835b06b4209829505221bac37386e1012a18d431985b9043a36ec7bd821884db05d46dc420d959a134478f88f11bd506b61068413052a0a4437586e70dc2025431a8633043a06b413681eb04310b4e6da8bbc84db055c0928be304da1a045bf843484db0e0441641ad8c6618d410e854d05a6166c2d083d91bca08648eb84670cfe0c4410c83ff23f607a48eb81ad1ebe111492f8a9f03f6388c74b8ec51c1a3ad41368e64888b0c446da834d89ce1872169c54d02ae0b4c1a683d9237a10d6188843511da47ec6cc893d266e299a21ac311086a139c54a843f950a222221ac31101aa187479981111cd90d36128834d03d623b21a6c34d101e327c5d743ff8cfe0c445fc8a950bb50d3653384e714b10b4e0cf854d1db21a041c088f304a30f942cb846b17c5087613892c30d022f8c1c0884f07c9086647e88ec841b0a4437080950c6a18cc2dc4095859a025436480090dee1a84188805d0c96083437592550c2611a483e8b0c841b002437b831100ba0fbc2098527023e193432384d10c39060637b831100ba0fbc6b6811f0c9a191c2f483a91165051e0a39023218207ec74d4147828e39b40ff900a82b70f046ab857e81ab12ac5b2408384d20ffa03bd31b14750026166809505220a5403b80830dd61b2406a80f500121ab431691d2828f07f41008e3080131a9c00440d581aa051c4a140d58d5a18b49cd408380ee03d414a8291059a025436480830dda1c243858721205e367c5ca8eb312861ab4316939b1ef6060458c4083859a025403b80f508260a5414886c90c5e1b9c75980d502b608348fd85fd1522020c2468681236241ec2ef40838d9203d47598a9123f62e0c0418681086e47ec7bd8bd8841b056c07a862f0bb203d43648eb3170615341068d5704a2120421b86810432263c10e8bd884a31b2407a8eb30a9a0944106ca911746165a0adc62f01ea056c8fd85f5041a2e547bd88b3062242fc80f81fb1d2d083636486ad01ea3acc5c180830d0228ec106843711c908362a68ba70b2e055c5e94083841a19bc2a6824502ae020c554420d8a9a47fc0ab8b4482b703d42ec86c9170615340ad8681041a120421b82d3043300b42db821885a728ec4c7821d11660c446a08f2a841b153407a881d0b2e4afc4a1820d0ad1056e364815b04a3355c5c1866f0d923b644a186ad0c2e02dc822415b8a9a1b248ff8597029a055c2aa8db902b600b42db820d04331a0c703415b862222cc47680f101d603d436489950b9e28ec10f824481ab01dc07a82cd012a1b24148862f1d661b9c13892c30d023b3c06a922b1521035603b8095052a34bc4a182cd0dce09c434092c301ea0a4406a91fb03ca280c7bb815b005a470c45983110e1a10146188b950c9e1e3206ac6c90d5a02dc13b407788260a541668077004a026c05181a303ca035437581479a5e0c3a06ac02503ca026c76c827711da23ec0368b3b110d01de209829505220b3404a86c901aa1bac374814711363634505807704324b0c1cd884f00c5051e14a875b1a3101de2898ecb1736051c098865b109e09443b9843714760e644358ed5167e47ec459892900ee04345a14251909e384c4bb4147828e086676581e5061d))) (q (ReplayFast.packedGroup 6 0xce019804d00ca1da43a3833304ca01ea027c04f1ef9017e07f896a809f038c13f810a8087391c021809f12ea29ea021c0430142013c6888f9c809f062c1b2404385ce41840508d4320ca010c2b9856f1f3a418c0658e472092013c82e8d0b07b611241d0912523c5013e04f80a105ce418483285731f3a1edc7728e47019641242b79063009e417c02f840d0836416c19c8d0b1766174c1f0837c80bf027c05082e720c215cc7ce87b71dca032c824822d013e028417390610ae63e743db8ee51c8e11341d780af08f21eb2027c2e720c215cc7ce80cb2092027c05087b71dca391c22683af065e105411690d10e8a1d0495b878b23a2155c1fc404385ce418483283af00863b940278f9d0196391c824803300be417c0b9826500fd017e72380cb20920b9c830844d075e02bc02f84770faa2ecc96987ad0442089c1c7405f85ce4184050840d08364eec82d404f83160b8a021c04f20ba014c83283af05ce418406380c520923e74042905f00d6010c83482550181010e82f832f018a3e7406390491c8e014c173906120ca0ebc338805f0086416a02fc037088a103c3eb87d50fca2b840fd87b31606093c1ac874f07f5010e82f80c51f3a059c06390491c8e0b9c8308043207a093c061805e8087010c0638bb3047637d42e988c4810b031c82482e720c211341d780851539030e2f08122810b031402982e720c2113405787d70fa64adc0b880c72092391c1739061014209548348085080a0c9c9b487b0810b031c824824f010a40f2027d065009e076482f833f01863b94063904904aa093c834903d190e021604291eb1765030e83282e720c21134195874b0e9a030c198432ba0ca013c72381d920be0cac198d04901960b8a195c33f04aa41a4643840d04ca1eb20ecc2e720c2113404f81d90fae1f543d98b030656412406582368657095412782631c8e231483483af05ce418430c83d520b600dc207832b07f60d640fd874e83b30ebc1739061015e11dc20a8ee5018e2a74824404f85ce4184832844d009e3b9406380c52092030c723804d05ce418422680af0fa605c63e0842b1ef9030e1d782e7153a4182027c2e720c2419422683af015e01940618f25009e05c43cc87d308ee103420a840320bd030e173906120ca113405780a1013607647ce83311c8e412402680c30f8210ae7788f7881870ebc1739061015e1f4c23b80c31a16106c83483d520b505ce7238033009a412403282e720c211341d780af082a01fc23b8221044e1f4c5d9903d0f8205cc6818f7905ca41620ecc06505ce4184832844d03b2212c0268e46845b088411683f7844e0e3c7f841d9875e0b9c83080af01421f4c23b841b20b631fc0ec9062875f0b9c83080a1074a0fdc83183bb075e416c930905c87ef0fdc050842b18fe416a215c2e720c2108e1df8e4687ef0b9c4fc438fa3d640f21b2c89f1ef90b9e06682e3813e08de4ba8f7c83b3044c723416d8f121c7a0a0c8d924760c0441d884503161e5c3c48b97063e098c08e82e31b29039e1c7860e81c30b2c0d840878d960b2c49140518d92145a01cc6f7010e00e40e8821e80731bdc0438e5d00421a9435086990d46103433582210fd60d947b285650b2a0144073824d0a46057c01c8423197e3dbc32283f102da0382073c6f71cba165411b81ef0669021e3509087004219ac0eb824b19da0fdc215815e8043022c3c38b9701b600843888681131a35746a480ab141e087c50d40218042075c297402180421c0c3c38b9701b601bc04381d906ca2d6c6df82e723b2039a043c787172e036c0378885010e24dc6e78365005e085443640218f0e2e5c06d806f0042243436c814090db4d14921402190da1e1c5cb80db00de07641b28b5b0042476492140218f0e2e5c06d806f03b231b436c886d025a0084391486d8d36421c3c38b9701b614bc6ca81d1109e157a3c3c1d701a50506045866b03ae03ac38c87870a5e2e7c2ee80f106d60d9431f802f01a64b0c0a081bf0d063244892893890d7075c7a748559ace4c2a418cedf0e1d020e18080828a5713b4295481da22e22ac7a447eb8bba1c14356479d801e2a923c8d39725151d4687390df099a439236ac5d306f119661408f768bf317e49254035806a23b221fc43f266d185629a90431e0917165dc82d28a07140c2e28e21075e388a2e2c3b3076e3f8a281cfdb1c3a0f247ee447d83621bdc23e92d9251a167c45e805c88fb41f400480190d421a64015802d0a06057c32891e9123e193430b894d0bd20eac23e4503a0fa002437b833508ce16543508699003200ac01683ef23d2247c3268617129a17a40fb847d87521484506864686171b249d54181840a196203bc669126e4ddc4934021842a021c185855e801300245e586b700422e8436a8bb48043008407a89b2804300245e5809d004200245e58b3f05f2401429c8bb48043008403b88a7178101de0048bcb167e23644228789101e064403b40218a0600260c089b3167e00245dd879d00422f0435888a71e15060607a8ba100122eec3ce8b3f033613845d64009967e00244d9802117820be40c0850d17422eb445381ec83031c840c0922d1581060600489b305f21c843ce82990322486c2aa81810a92166c8aa8bad012a104c0bc8f1c830300244d982f90f3a064419087a5053200845e08ba10302) (q (ReplayFast.packedGroup 6 0x1dc07a898a80ef00cc018800d052a0c3c14082cd05560ba467b904d1fc20bac68a82b1088e145c4c340658cda22143d0824c80af0d440044033801a0b3414a8031050218fc4d0830e801b00cc00691e100ae06e4140806503ae37ca032c2811ef600c457b403380fa00c41408033262630d2019c00d23c2015c0dc804500620a043ff86f703ce178436689010586307409a81390f72237c2d786011fc244f4412911921723a3477e8f4721e643f45a98f8904aa02ec032832902d24ae2006d1e100ae06e401882810ffe1bdc167813b01ea040403b807d11d634540ab82eb010a079c15d8a5510b6111c28b910121f23e1c77d90b51d123d0c2288169001a02c4019408580620a04989863f088e145c85a86372222278c52d407d80fa0a0456c8b1e80fb0ae415e8d9280ef03d41408f7b0062270202bc28111aa0bbc1508d1501ea145c4ba893a80630a043ff8271268a4b0c01891e1008a08fc11a81d7039e0ba417786590c823f846e680db109e3bf4057802f22160c9c03b8e63027603d41bc90f314821d8412b8057199a2e2a03bc28105de036c8f081cf008a157c1504031852a09c43ff8281268a4b0c1668331018e00c4696864105d20aac15782ef0496036c341807701ea03dc1208d7912f101de96187ff05024d14166833104e2031c3418031049619b417780db1a5a3f8432082e9055a0aac15780cb109e0de403b818d01e2097c6bc806303e20e7203bc37904ae2f7a018c2cd04e20a043ff86f7047208d410a807d05d6036c0188641205218fc26c80470f7601dc07c403184e208e411a828100fa0bac06d808525861ffc9a282cd06621a0c10a80c70196213c11080a7016e05841bc8339020200bc202818d0062095c8a491211fae3c0c753914f0252450a19cc7ff04e208e411a828100fa0bac06d80a725860b3442793450662031c10a80b702c20de434186f7003206940f8825f0566079c199c85b156d097e4588afd0d9a35e20f8c0190a2e0f1a0b0d34501ea398a05bc7ff016e153c6d889ae816f02dc00c855f141502de45a8eac814f30444358c6d1391021630c8fe109c63044435407da5861ffc1409345059a0cc41388683046a085411c80c7019602bc42782af05560ab403e80b7010a3f840548c11205e21ac6368c7b1d9a2d3c1ce882f0796029a042c27104424b0c45780850c1e429430840859e5a260c57e81f100ca38fc0308ebd1cae0584707844f04be021205bc2810dee190481485c90c7e02dc35643319b9a3c4a197d2c324550cae317904c863b0b2c365827f03623aca173c3110c410b961808b8485c710341a242d981ea0632168c673176e1cac94d42a98d3a1aac252895a84cb0aa4083420793e627741f989bc83e33b8477481f11bbd020e103808284b316c42ee4253949a39fa0d7ca4f035d0926124837e849f07c447442378d82126c34b414981ee2bbc01681cf029108b604e8cfa844f4af404692cd10e107660ef803a830716bc2eb8c7f15e105de00388c682e7243c32c41719d1e07d485d416ba2ee3a3a0b3ca5f007504f674d8d9b1f99042e17b8269060e48e207ed3a318d5034606d936a818b05ac55840c38186031476481fb2075031610081fd1c81030e86d8e7d03fe4052060c01b1d9a260a05fd297059102d663e8c01016a318a05cc1d704e1029e84585e722b901fe58b8e5280fb0b9410f406ba0f61232027c42f091e15241bc404d81f201148f0404388de02b201dc04f1f3a391c035804f1f3a00ec830859108ca00ec83083e31c8e342c02690488077010c03e804f1f3a01fc0d1804f1f3a05dc01d8d431c8e29ec2c98aad234a4a5203fc04f1f3a069c03ec03b009e055c7ce407b87960022033ca0b161900ee026804f1f3a391c0358067027600ec82d88c5098e01ec3f68bb280f70f847238ee520ba01ec6b4863b06721784559905e80f7174c5d940678076416c723804f1f3a2d9c833806707c201ae7e88a7a80cf010c723804f1f3a01ac0338a7a80d72d9c833803b20b62ecc2e98d8c80cf05dc0d1403b884600ec026c04f23863e7201dce471dca412402687b31c8e4124772803b009b106c3a287ad11fe08841fb403ba092391c026841b007601940278f9d256e342c1008bb303f60114033806b20ba3f440268f2514f60f6c03d8b21089241a203dc0fd175901ae0278f9d0652112c1c680a710520d6436284a90b4a03e47e88ed3029a3c9440d8f7902d22c842f84067809a00ac06880d901b63c9453d8f7902d22c8483487bd20ba0ca4225838d014e20a41ac86c50b5617c4769881a809f013c7234057883601f2027c18b02263df483180d906ca41940278057020e0414778881301563de440091f70742416c82f83d70a4a114c8304057809e062c089906306ca41947be905d08ae01ac03d80570ffa12a4263905b1b0e00dc0c190591ef2019c0b380d90172013475f8297039601fc96593591a0a3b941108259010b04f49bd407f865200dc0338167017201348248253017e4aec3d792b716ce029c1ad838b071a198c26984d5020e21bc14c82d905a1015e0c1845720ca059c06c80b9009a0a5c07a8057020e145436582c080af04ec82c8f7900ce062c2b5854d02ba4c74824831d00ad01ee0c5823680d7062c7788f7c809f062c7be827f0825010e04f8043009e010c14980cb1765) (ReplayFast.packedGroup 6 0x111442d415f82b60d0400c802b004e09fc0af81b110b6195494484450ec1057e19f802d04fe0abc42d86f702be087c14a915682b7056c055839a82b711240ad82cb001a0c4a1c2c54d0b2d056e70d827f0c960e6c1cf805d01560e140ad85fd0be628e21c2c39b015625d422482cb0a2e192c02e839f1c3609fc16484bd0c1505a61c2864d1a8e194415683350a4e4ac409581690d0619ea224c815073e1d840d88e1b04fe478c2f985fd18ae2f345509312888b1b2c2fd863e838349440e0437386e608fa01cc66b007212c2217d2b3153110ae1888a2f02e5108e8f089ad1915108635886b3159108fe390850d047e333a20fc5590aba2b4220dca23033629aa20acccb0dd6140a1bdc6c716dd0d261e3892685f70bec0fa8201211d0bee78b90d6850b0cfc1a38616847b08f46fa41299ffa016c31f40b585be03d405a87ff0eba226443f892f1212251c44140b581de04a424c84a3097a23dc06b837b1d9a31ec46680b4840f371c0d38f0704e23eca094c36d1aa21efc077836d1aa203d44f380f7126e0b7c2b0812911ee0a145c9837b08124eb433f8ecd0fd645b46e186b5040e4d1c17d8a8c82530db46a8856101ea279c16f802d025231ec20a86bf17264eb433f8ecd11c6370c1488df312ce4d1a094c36d072a04a41a4441586da354414a88e287f72edc40d8753104221849d943f9854e4fba1fbc6cd01ba295401743e18a161b4a1e1c6cb0ff50b8e1e180088467136c31c422f804600ac5808e5083a708bc63d8211045e31ec79786cb059609fc0e9891c845f08cc5438b7d014e21143c48dad16fa0bdc11983e10036072c053883b0f0a09fc1748205188e317453a82690df608ba119c80f18e231e432e880f04660fdc5be82e3139d0fde07a80a718ba30ac41d84ff14610f861198a6316fa029c13f83e118e208cc41d82f7229614d429c8c2b01ea273a1f0c8450f1220ec3c28a6f18aa09a417b8cff039a199417e8ce7045d08ce05386cf046603d450f8c5d01ea20e48c9861517f24e82119c0a704fe08cc4f48cf918a908ce0538b7d04fe08cc32e89ef05c70be41b8853918b908ce62d8cf913d908c61408f7a832b0654118800f014e21143c48505046632344f242338a5a267a118c0f5032a088411882f705e60b8c1198b27137e2822171c9991122264a119c22102f908c600780a9100619948024195839a003c05482fb0cca13ec29f88d910762114408878921ea2ddc0a2c1452635048617181cb0242003c33180a9032a08c417d88ac8463065417181cb0242003c054823113320bdc13480a7046620ea118c2e30396198c00780a904fe14f42ce894f05ee1adc05387a90d26376c4cb41958242003c367819512ba029c29e88430eee046411489a30af10656007866305c6072c2a2859d1db60be405388430eee3d345474121881a2f945f6812112be289c0ca875b081a1abc19287a5148e1cc2090c667081a2fb45f282e303961abc38087310f1220ec090899b1afe029c4b941218d5e340411882051d8209a45b58b7315f20484053894487ab1bdc23343cb85be18e21c7c02f051e4bf20ddcda5037600ba087c987021e0e3a16dc00300da01c403782db1b0222021e3c7db02f905ee715905500424eba021c17b008506ee0dd81b925ba47ba1cec39d103d0f060f58034875f0f64763439d88d6213431991d4871f37ec0898f18871b174c4814303885227fc1e042e1938629941e183b720e907a61cf802d03d1071e181809d0d9e43241c6838f05c2071c07a880f0a0a268c3308b5085c30b84864839d003603d440781d3052637cc4a742e189be43241ce8303013a4014170836d199e1294407862327110e761c684f318890e361c6838f89e6312a1c6c5a70cba432426f809d071a1adc8d481cb01ea1e7c0c691871db20a344d7438d8cba0dc4181d0c901ea13cc18189d28717274c2a18c0c803f23b40b280350a121fc493e91d1003d0df616583fd0129017e8f9819300bd0d9606d8af5029a01321adc1d7052d0d66287880886af09a453e434593aa08420f9ca7d04d22de20f7c34503de3e6c0fe8fa283df07cc0f78fb4868b3e3c7c681f71f310466496811912a10ce635885ac86634914633414585ee19943c2814521b10ca63649236864f18d438c42bb866a00e413842b98a9209ce3f4827284cb198c2a083530969097e0e7824c84af075c797424ba51e4592041c6610105090632e837084731c842868238847f1a7411cc8090de108d6078893684230b2c4e841f1833620b2094d3970251042e361810a8207151408140cb8a6e032a071c0e304c9061629a885282c316dc65141398a6a3d52072c18501c904d610886a8825347a422e41038cce1082065c65f083d031e15389a08093012450840bb8ffe39e205bc6ef05961d5404a40b18cba1282057c7591739029e05488d8810f1b2c1658958810b04e4043407d8cbe34d203bc1f5007500ce1b484850a16125c2fb883f252a38a2018c59108c90036140800d00660b3436680770c8201f437b8cef01be16bc163807d001a0a5403b8641003600cc37b82cd050233bc01887351e0e111c1ab81030a2e4dac79b8e771a2a2c1203ec00d052a01dc320801b00661bdc166828119de03d481684c1097a12fc23a92a30e12309203bc033001a0a54166803105021ffc37b830f03c6))))) (q (q (q (ReplayFast.packedGroup 6 0x58411180c10b6a03244b48893183a145a064c601061d030636686830c190216366804f00620174023806302620a54165827f001a02148ba8516810b213c2db85b50b5e19bc389821f0202384c122406380620a5416580230022018c3209029003619ac7838271111d017601880230596013c0088a910afe0174060829520521c24386884f010a39ba060c023002215fc548804f00620b2c14a90290e121c344278b1d010b190400d926f1e0d0176011801100620b2c02e857f15220a5401c90290c820cbc335801b1e0e2c74738405d804600442bf8a9100620b2c1d683a9052a00e48148641065e19ac00d8f071ced013e38280310596008c00886090bd20eac8288520808f00c4165851900620b2c023826b0c8d011e01882cb009e011c0d3826b06c60172023c04f00460044018804715220b2c246857f0c821744576405d804600443714047809e008c0088a9100620b2c02780230022011c2bf404f80620b2c28c4047891a00e60ea86408063008c00888750ef600e40188cdc80732144022802300221dec43a81b1008e29fc405804f00722f3c44b403990a206c4011801110ea1dec0238a7f00ba022c01c405d808a202c246804f8b1e04c41218cf4808f013c0238023002221d40d8877b10a2013c4278a25007201d40c5854d02ba01bc2c080eb01ea011422d827f1de2145c36589c5010e084468f8221039e250c1fb85f91b16095422c80611d0237b40b18e84809f00e407a80230022144c3bd403986c600e4023c023002221d497180468073004401180390d96271411c8084808f06c4011801110ea1dec42881310ba22d4c4e287b5002900e63208fe116a5008e011801104fe00e436680470b5e013c16582ad0562460c02e85d319de1f0c00d800d20721304473802102d1013e2d786cd04fe06c4677827f0f86278c26088e710a224642e987ff000e358c16d404780721b34011827f009e03040d8804701b23acc26086ad0eae1952060c0c1009d017635092c126020172060c2cb0c81013e01c80c100221b34011827f1fc230543e1804f0562184406492e30851032601c827f01821b3460a87c31ad10306366827f05960c748e781b10e5e12ec43d86ac807300e410880390c762efc2908023002209fc06082bd05621f0c027d0fd1d1a35a402740c1807218ec5df8011018243f474683b7203a18da060c023007218ec5df8521002209fc15a82950f863acc6b4935b01ea10a4218883501921c8c24084890bb20c3a01cc023007203e408282b1052a0302082c0110072008c07c801521fa3a341db901d222103e600882cb138a227406c8984807318fc2e98f2e8047008c165815b0c7e056c08280230596004413f86cd01f2057c98881e30bea09fc3208ed9161200e406e82c682bf0b2c36682ab001a190491f85af0d06185a07cc271004604140ad80f901d609fc07a80470d9a0b2c0af87c31d66006c006816982ee040493484b282bf09fc35186f70d1e057c98840f9808e1b34165827102d235b486380f9003616bc06e8f07057505a602386cd04fe03bc26085cf02be0b24003868f0ca9057e366827f03c6085c2fa891f22ae1ab208ccdc7023206544ef415b820a004413f815b0d9a05840af85210f86011c7c180f5098e307404d80a30346043a0afc01102b60584082802304fe000c0af904d008e05a46c68d6d085203bc26080c903c219520b4c047209a0584366827f01ea03ac4a18825123e3bfc947805c82bf02a40ad86cd020a008c1658fe104e23c1c81785af066a19a472c415b82b6131c0ad815f0045056e08280230596004413f842902b60abc15581c9037a03d4003804701de24dc19e86a102d106f607a80c92372380c64f86ac82b70044214810500460b2c13f815b05921a6434d81bd0852070c0e4c4470392186c73a41c9803631ec33f8ecd0c4a45e20e1c0f50bd62c244d7861b021e2e2441b830e837b009401681bd039203d40b48ef3001a49a20b4c61b26b610c442b810e82b70044214802304fe0acc0f38025005a070c0de84c10d5a46e402e4105852a008e13f81b100461b3498982c303c6001c14b8cd702b604142c6838d0b9a0c2c4e288ce82b7078c36681b1002209fc66b8105071a111c28b8ff52221041613f84d9045d008e13f802305860afc925932681a3071c8884023804618fc13f80d0804709fc01180d18d960b149258f2e804709fc0118296809f0edc8884023801a09fc9258011252e48fc01182751189008e44e81b106b6375430d804f0e1e43f474683b72222163c28c40158152307a008c15b01a2041400a8337002205a470d827f008e265200ac337002205a470d834b04fe008c00a926113fe4e6440f923f05920b0c3018acf0c160b2c6ff849906fe111c28b904d184602a49d78c2915fe32e461941699c3609fc0d8824b059248fc0b4410582b6036408240d182b600a40688105a4c202ac082415f8596145a068d26100220cdc70d827f247e0b240f1839e80230cdc13f8313002203440af401180224984236833701f60e7a0dec029002e09249ed4011866e1ffc37b8e1b001a3cbc0de80110fd90d060e789cc86270cdc00687ff04fe0b2c12b8c75160235b20afc7ff008e00ba0adc15b005a00ac13f80270682006419f815f00ba19541d081e701564f4405088a502b609fc19f815f00ba) (ReplayFast.packedGroup 6 0x2407a80b10d920ff46288c1918764bec6698d6083db15ac52e8229083613b421c41d38cca29ca0d1cc3b105a2c8a08dc08b0cda44ec24284008163318c0d1880f18b202c4631800f014e20ec04e811a8163318c35b81a3001e029c41d88211022027400380b118bd068e9d88c63001e029c422878910761e14408809d16de317c53982f706f64c2467f871f18b20bf4591825d003505061788140832b03cc1f0411b800e2fa407a8265183100460eb8b9f01d60a048f080111816016c10a93c1018e07aa008c0090022068208bc6350d960ff206bc61f18b902ce16589d1007b09fc16581d50a1e1fda003c1d3000e00f43aa80b313b62b745b78c511f4230ea01ecb6f016600f462e8add0c3e07b2059c1d301ae08440e982cb000e1d540d383630ac221e47e1403d81ae3162003c03d0012005400389dd16e20b340308191037a385c1408546800f001c00a800901ae02cc4eb8ad716d6304c0c8806109fa046c3b28a528167001c00a800900c202cc4cb8b59155e0d4427e8d290fce1d8c08b80ff16b902ce004800700c20054059897112de2b140c8835109fa2f72059c0b30322276a059c007001202cc27e84f1180502ce117830706421e9c3af936d0011001e003800904e20dec04a829e800f001c06b80b3002a00245df86c923f2069c04a8561032a21e46b840b3800e148405981a717121dcc39085490a1a0b7472540b3802a02cc0cac0ef020d02ce6448359021d001e00a80090c32065404d80a3000e1ffc68e88d310ee068c0598061032236d43a4419581ae065438287090cda18ec40486c910f608e43788561034e00540048413124212f43568281062235c410789171bc60d3c1844195802a06540e78c1d08fa08ac2628eee845700540ca81cf183a11f414a829304561c2c36c8e388457005438784130a92069c49d4195812a0a5c3528283183a06540d486e5201d065614b828323c208aa04ac0150129035e06b81d70cd6354c0ca8c1105be356c5c980bd002a03dc2c18b0909822c042048247059a0f5437081c483db0b4462f419581ae074c12b89db183230ec56e819516dd074e01e8c6281af00f463180d7045e18d436b81d3272e26749d88803183230ec62f8c5d10f21acc36088c283a7035c36b822f13b64ea460c81ed1875035e06b900301ae00541388a7317d2276c56e8b6f0d8e4ea403c83070d12420c66440d7807a318c06b835506e61cfa06bcb6f007a074c631801514e62b7460c867701ae143443c41d3802a074c1838adc83a729cc35993b10d1100f600780a7108a1e2401e8b2316de404c4ed4145802a121433684410d9a09fc28582b910f648f41b481e30d4609e41fa403d8492003c05388450f1220ec4108811002a0e9405482810d6e08bc0e98ec1040a051411690f50482320c01e841708aa37cc2548eca828b29c44ec814516d9074e124800f014e20e48c9883b1042092c0e98c5f036b19740da424b8492003c053883b1022005405487ff045e092c62f90f50482072c801873f139a142c4d7424b98be092411783550481092662c815f0502203c04e88d91072464c41d8821045e4ec44ed8c5f06e24ecc7fb939718b9090e02781d2845f276c17c8b6e844718e4722422192aa26da090c121152d085e0dc818c83c302d400a41d5947e00520e4c3bb0011070e178826e837b002400a8061154a0c4473f4195832235ec6d98a52831f1bdc5c1817c82ef1bdc65b41698ffe0a048f0887b1286011411e8ac281030c1c0404163838e053a0afc015001d014e0298a1682b714e439841058f86110a07dc369087903e6272926281bb13347b640d9887e311c064c0c90a3d034631a83fc81932f2428340c58e42202439b407f85f601fa061c5a9031d02f61b38258810b236c031c1d11399014e3308b2e809f006c00a8295006d011e3348db6806f21442d78631009e175c382803700061b340298395008d0176075802e80a718c44fb87b4809f1b3442881b106c200dc00185af008f037447b403790a218c40238037009e118c18b404f8b5e18c40238eff21fa00dc1f5805307cd011e6428037806e18c49cb85af0d9a183c3da80fb0806011c1eb83d1239e3464909860525aa33dc6c08e611515011e318910b0b5e183c9cb8403009e0f4c023404f8c6244149cb85af2426175c8798cf70e12103c730873717fd011e2d786311b12473c1f68a61008d00de02780370b5e006c3188eff21fa071c88889f700a718c474683dd0baa442c029910508d21e42029c0bd089618c402983a50bc2489495b805d050e0a248ac82b700de427c87480c51f1101761b686311b1216bc36682c71b120372023c0dd121500de3189397072e0e54023910b038e0e942dd911107a643cc7468405006e02f412d9104809f16bc3189397074a16ec36691190c1e1ed41cb8395008e3a34885844f038e44441e9921321e633dc20280371cc21f1c882404787ae034201cc8790ac23f9a018c55b0d8214cc29583a30871008e075895a802b0024008c011004600c41658047009e017414a80630262163c04280150072213c0618bc30319030e33f863f1d9a030a01cc84f086e10945d891a5007200340648217061d032633f863d12d22a22042c04f0062017402380630262213c2c782950596008c0088085090210dc2128bb1234a00e400692691fc2)) (q (ReplayFast.packedGroup 6 0x50c9c993b30bde37e417e865f11920604174404f804e045c619804f004e30ac1438c33013a029c41d883917f220848c9814327660bf491982e9215608141f79150804f075c3e48085017e236c0f380b319b20a1c37b86cb0dae4d34004862717660c3c2e486eb004d02ce33580bd010a1bdc8e1884f25860c6405986d700120384450926f0a92158443c8363082a219a070c7210ac221e443986e710cd02fe3358287017d007e639801f185d02fe0e8821504ce4f0200fc01f010a19ac37b80b30dae334463c8c4b00120e1c14386f70d96189c5fe86c518d61234208853d0ab613a487b857705fa0f0a059ccd9010b1f2414386f7010a33ba04fc4c1116901b614083651b7101a670485251d4100ce54883e50011009e17088ed02ca101c4c083a90b15007e00a800586d2009c0198da30a1e128c07a841300da44ec0d3800506521c2403483110166009c01986d70a1e03d4036913b06d2368c251800506521c2403480bf0826001c04f801e817f0c440d38de313be25147e5409f8b82281407f8d3c803f001c2ac80330a1e01b489d80070a661ac41b480f5000a18cc8e78295003e069c01384131b46128c194870900d2349c18881890a9e40ac24c91ad07de244421d401f834e21e41b18fd4800b00cc287806d2276009c1b4841301ee03d40038da309461aac34e84990dae027c034865b0e1219b400286ed0c320d5443c80bf0d620384399872d235a007c3ba877723260fbc8cf811d100e0bb441f82fd01f611cc2bd92290bbd03864b1857d07f6258205fc1a713be1d6c7d9401f804e00cc36b850f01ea01b489d83691b46128c209809f00d2196c33686ab05421a7438486ed06aa21e407b823d000a3dec24c80070d9e12a41d286b1235a0fbc403883f075e007a04fc007017e156418881a7013e0b5c30e819309da3f9a04fc1a7013d02fe18881a70167130c169409f86c63f2a036c03301ea143c2a7856103661c842428cb28067009c007803301ea01b2019c0330e1219b424b40338a9e0da48158d510d56142c0d480f5004e161c019408987260f9a036c0270ac21efc1668dc7034e3f0a034c0f70a9e40ac60e828d044d00fe4028f4d13e900e67a88fcb021a3a62013c0f500d200fc0598027090a00fc07a808900d204640d3840b00da071c01c40898ac205da036c0ef01ee15841f184bd00da136c00180e080db158494280e080d3009c034829500d901ce7cb8f730a4a3e4a036c36924ca0f8c6244069a72e009c1b4854f026a0f8c26582a924c900fe013848501ea00fc023c2df0a1e0754108403f834e1c8c80783630815009e013866d06d2153c01f82ff02360f9c28783ca807f009c33687830112153c1b4902b07ea24c49cb8145008e143c01f4047a3d20f9201fc56101de09fc00384bd0caa4bd40d885e9025614743248295034e1efc6f193190aca102c05385bf027e056c41d4027804e153c01f804700962c340508069008203d404640698cd21d741b4854f09222c94727403f804e068c01f810b06d201a403991e9161a0f9c31c812501ea04642058c1b183901a601381a306d2153c21d80fb0e0a01b40b380690212042c13880f5034e0464074801703c6023405f809f0b0a3842074c06d01d102fe36680be821301b4671406986d203ec01381a30c720f9c18c80a10331009e0e992950216009c33480bd052a03d42b0925910f225d46b8402783a64a5425180190056009c0d1803f06d2153c1d281ed08760fbc8f4834707ce18e42f086cd050a33dc10382a705621ab497a8779012e17a41f8810900d21932103c1b109b507b671e81d309460064015802d03460da4382842d03da18e41f382070d3e0a5c1598398840f1c1413f8d3083db0064015802709d619520e9c4a3003200ac01381a306d2153c3c18047087a1c148f4823307cd068e36b850f06d20fb43198210807f0da42a7803f1b46143c36586a30d56329c21d8709065219fa01fc03f06d2153c0d18783008e10f4382863908d2295458641a38b3e066607a883e807f0da41f683e7097a47a411280fb086601b401f85ff09b619fa0bbc7bf040d02fe01f808d24b225d405f4167807e244a08dc3690a9e0f5c348410b948600ca070c8791fd5035e53a800681a309a452440b78d961bba058d0fd03f23a0a00ec8750011001e5b7801d000e3162043c6c90e4202da003c0b101a2031400380f5010e0c1c36188030656035c0f68a6a81af21e433b4087810e2b72062c755018903460438add18ba077c0688a73021619cc62f40d181620344003808702ce1c6419381eb0dd6002407a8061183213f472940d1803a3162043c0b10d960074003801518b20c9c068800718a2066c0be81a2803b317c00380b101ae1b2c13f801d1e5e038407a80150596046c60c8be903960b2c2dd819909be07544e8401d803a2b7400380b10b76021a08dc5530cda022c08d81051b3e31d206bcadd003b05dc17b801d06f608a40e986b1000e035c9a84229803a29cc35880b1003a001c07a81d3060e19dc6bf8689183215543d288032276204442f800882ef29cc00ec00701620c1c14c801d17d205dc62880f51832066c2708c3a82ef19b42a9872102ee0c4408f91c6803b103400e800701af03d439c401d800e03d406b8c1906a6317c6d088170ece007461d40d7800e0c1c30c862b01ae) (q (ReplayFast.packedGroup 6 0x1060009054804f00041a5835318ee075c60585b3173e04a200fc001079e4e5463b401b80022baa00cc0011519004e37b82870d59003e1348ab88003006400980010cb619a400f809d200a200c07a8bf0800300040098019003614c4407800f2712238400fc0130032203c6ac8013101e1e7a00dc531101e057c00780a710761abc0028553000e380407e80a927710006009880f02be003c05388450f1220ec36780190d5e000400d800510061c8c6d3894f0e6203f43a18053231e1c7c4b2401b8002004c40780190d9e003c39193891b4e253c0cb40018032007c009880f02fa1b3c00080a1252e1c8c41840018032007c00980f5101e006c29d805901220064401817d0276003c053883b0fea1b3c357872304e24e243878731000e0cd404b877f0a4604545048d210002047a00fc01301ea057c00c809d0d9e007c576852123160f8c323401f801e029c41d880f02fa1abc07a88031042057c9cb836b124a0fbc00f8731108a1e24013874300822c9c6468a148083027438f8301140d009e0af9397101e05f43678661004e29e45148eeb1425009e9cb867313962bb200fc6fd14562fd457d4019813a1adc00f802700324e2480180648033009c009801f0cd2152c00c815f06d606ac242804b000a010404680a100cd01963cf91b2804f203c009401f8026203c04e88d901ea007c5448c2f004e4e245fe8541200a0bcc597828101ae312a013c013003e03d40af90ab272e001c1f782a5004d007e00980f502be027446c883b1042001c00f90ab272e0fbc013855d188e33f45334027813a236441d87f5004e06145fc401f81ea02749c48739200a004c04e88d91072464c41d8821001e2bfc13f93b30485006600d801382be02f4032801f0032004c04e8005148e2a0480240bd803e00640098be480cb007c00c801317ca2ea40e3809d19d2004c0328543184d019600989ea803f0064032801313d6003c00f873b1889019600c809d002602f40e3806506021df44f5406580262dea00cc01300321d6c007827f1752029c42287891072464c41d88210f0a004c5bd8c7315064c3417b8cff017a0bf49d9830505d631c49f7812d0d9a314a00cc00f0026027436780e10cda022c2b6815f01e22dec0a080bd00ba019400c40e181c203d40098bd1000e003c053827f14ea004c62240e19c66003c053883d00261abc07a8bd10e4a004c05e82f116f502f60098b28815313dc64c883b0fbe494a02cc1db0035004e00780a9014e20ec408801301f606340e590f5107a02f40748007094a128c35580e10d5e03dc0dd898900b103ee07a80bc81d3003c0708663017a004c2dd86cf0152029c41d881102be09fc07a818d0396170c66f85c70b460d2c6a880fb01d2069c2ef86391f8903ee05e80f500260a540c640e98d9a06c435640e180262ff404e88d91076204405e801321ea072c16c40bd801e029c41d80bd0fbe13fc69f8006817b004c5ea8013014e02f414380070e7229d460640bda26e029c41e86af00b2001a032c35d000a37145ad8295036229541114019803200ac016800500ca282c4278726802702f400780a9014e20ec40890f50396004c32e86af02be00144108da10696034440187310fbe001c070918b1a7d038600780a9014e20ec40890f50396208432e80130b4e36841a5865702be001479040d18cda152c242843b09de212205ec15f000a003c05e80a680bb343402e40bd838e20ec3ef80071a7e30ba009c00f014e20ec40880bd0c520344009810926122cba068c0bd001e029c41d88110c524c245c040bd817a03440af800514b2003c07480e1000d02f605e800f01ea029c4228789107618a407d8b5904ca2d2207dc629002603ec1328b1481f734ac58740e98b762ea205ec00f01a2057c0748005017a4a1c053883b0d5e056c00340bd82be03a400285bb017a198c11040bd8d5e034400780a9014e20f441d881101d2057c002810b031a072c00985c701f602f4180897c8217287407d89908213029c0b688448027003c05485bb01a2004c5d490048027004c0be88030212003c053883b102202a40c68127095d004e0b18012821300140af401381d216ec0af80131d82001410b40fba196001a074c0e9001e029c422878901f604242a1896482132d64085895681f7003c05388450f12034408480fb16b2042e10e88be8213003c0548d4d200903ee053883b0fbe11c2074c00f014e20ec068914b001e029c41d87df102202a41c5930913e235ec61740e18a6a2382068caff001e09fc06885bb01c21fdc07d80e912c103ee37e800f014e20ec13f8839232620847b040e9801e02a4053883b0dfe034451084ff0dee1f7c36689c70706168c5b2820314cd038606886cf029e29a43e540d18b76057c00280d101ea0482068c5bb01a2004e0af850b000a0ae400980f503ba0632068c15f000a16ec00b80f5031a37d4760894e817b18a42dd820b01a2291c0708529017903865ac900501ea0cb2068c20b0c5216ec5238b4901a202f423d84ad12f502f6068831e81670014006408585ee269c280404f908e34ea018c4ed0061011e0238014804f0274563401f803e009c6138015188a00145fb804718ee029c41d87f51a8a001a013c01f050e009c00a83a5009e30846058c2b0b52095c619809d014e1ae441d884110722fe441087532326) (ReplayFast.packedGroup 6 0x22447b408185020004008806504e2068411885d1059a231203ec03702b5019600380f5009614d4359814100ca1cb48c98081017a006c3b780e080cb01f40324081850e020417582fd01ea012c003806501160bdc29a8b650aba1b0420e871c8117050407a804b0d66001c29a828701020bac17e8011017a04648db4081800e03d402585350d660004032808b010200541b085dd039602f417b81410a01022e09787ff046a0002040c12f050e001c07a804b0ffe00040468141002a23dc51e924d0fc61f74057813a80f3011411e405d80f2166a000c001016602f4008800700ca012c29a805c80fb0bdc05e4001800e053c03286650d62000405382f7039a140429a80f50151000603e8537029e1ac4032801100022d9203ec08d07e614dc0a785a70d6202fc962827b0ff21d6403e8205148901e61308568803f1c24008801e80cb004400c405d829e313c000c1cd0001004600882fd00ca001c08e805d0ffe01e4070892b0139004607a8065000e047402e87ff0022053c14082e9011a08142d3810b00f20204413877523420272032cebf00ba1ffc03280f301da0e3c01681950019019602e87ff00f200440a781270022001c0a78065050e0bbc102808d0b4e020441187e10272012a032c0650629020603e809c80cb01740cf830d00ba15340ae828105de08ec0d0405d800e00440a7808d00ba025c0328067013a0fcc040801b050e0bbc1028c83104e1dd40634081813a0fcc008814f0b4e1ac4040869504f6365c175877505fa218c819406580ca019a040c09d07e602fc07040658ab201943fa880501ea02f448d804a80cb0204299811d00ca0232040c09d0e4641ea032c3f319424b1406b405d8ffe0a0437b866d0aa6022c38880f101d6343402e855f020a019423f8487017602b409688d5120a2e5a032c0150e461b6c36e810708ca24ea02cc021029e1ac405e805302420164033819b000e339408485330fdd0166029813f024203ec03292db0102073c045866d00b10206069852f1b5e2e5a03cc08b0cda03ac0788d0d005e427400640658f46022c33680bd01f6014c9868ce504c6066c434825f00ce01660808295213a050a028c05900f20192001c0f50192014404083d10c32000c971887b24a9032606484610c32014404086c923f24702064cdd90c32014404086c923f2069c064861900a2020436491f906c5032606580072372032408181bd1fb214947ba41039bfa149470f40cb8c32014404086c923f2429c73140c99c4a06f47ef405180a20dbc0c6405181960db400a80c90c320b3402840cb8192020400186191fc20f4406587e90292058416640cb800a02740a7847306961f3400c81cd019603d404840cb8c32040c03c87d10f0223d4131820111a2086c6e540c983ce053c239834b1fc202340028007260e032c1f987cf0fe6031e033917d01c101462638050810302040dd836d2509020604081e7018e06cc0d58c70818f02040f380c70532158c30c8005101a2c2c18a820318e22dec18381eb0191080e14c880d062a0a6442781eb0c3e184c1838b7c83cf0db449a40c7818e02040d9800507ba0db430f880d146a31146328b7b09da066c8dd8de31fcd031e57380810c32311c063850f0029031e36586f318d22df40cd84ed105a2cb4063884f00fd02060f383dd06da080c942861907fa1a6404082070c3e2df2103c61907fa1a64040820705f203d430f89ee840f18641fe869901020c1c358861907fa1ad439080050a92187c75c8bfb01ea303c2a289ee81031c84002854917ee31145bd80f5060e32dc4f5865b05f2206434580808407079c1b68619250a0ff436581ed95ce187c57141e78c3206ec4048652837706cc09d418d86ee3f82028c051031a3a240de8dd921f10636028818d03763764741405180a23a34263911103a2376487e4051a2163a340c981d3222243f402889fe83c3074c8854051898e145c390851700a21bba04bc5330a6e025a074c3a501d100261d3800883bb0ec400441db875a00220e9c3b3001107461db8008838f0efc00441bd877200220ddc3b50011018603080088367189400441ab8c5600220d4c3bd0011068e1d5800883330f140044197875200220c9c3c9001106361e68008831313c400440bf8d82127a01ec03d0029018e03180be80231ffc00841698b5e05a20c2c3d71115027e19d809e816b1b5c05a41838dd6060a0c0c7fb1b2505ee2998ab482ef00543ce416d97321e9445f415f82ee05ec0b68005002a057a0bdc0b302d905de04e8545012105b602585430121059e89784d11ea5037606e816d02ce0a720b6c5e309ad037606e829d099e458a0b3c62d099e17948b04165860600220b1cfb51e223e6c2f38c4682bf0b340a1415b822a4f62042c1910f8900060008084829f000463b4145800207820a1c001037900fe000803e816b000405a4141800205ea09fc00105c904ee0008c7a826b0004997412b80020bd2094c0011951049e0008c8e82430004579411b80022aaa08cc0011e0d045e0008a4a822b0004766410b800213d2084c0011c5503ee000894a81d3000428440e18002313206bc001188502f60008b84815300045eb40a780022d2a04ec0011801025e0008bf2812300044fa408d800231f2033c00118dd01960008b1080b3000450c405380022cc2025c0011865)))) (q (q (ReplayFast.packedGroup 6 0x74488d403f8002014401f87d9062228bc010851100a624ea02cc0010042144414080510e4216642d04053850209b201fc00100a200743909251036200fc029850d0526000433c86df1cfe0e3486e81db038e437c0c290e280a7000437886c91cfe43940e882e321be27fc86e403f8002014401f8511268a4b94670405180021c849168511002900fe00e825324a200ea00ec0010e4200742888f08803b00048f08721002a06c402886c90e6e1bc4286801d152a251403080571c5e3a040e68379234a24f200ec001002a1c8402886c90de21434043873723c20c44776803f0bfa0794427887d0039014600a91e100a206740308e8303d20e849618bb280a300548f0831122bd00fe73f901703f642b2013c71902f900860288027004200541188295007602c4462884f007d014604a91e0804f02540008281052e0114010801504621ffc01386c9074202840b988c4804f1bdc42d86271d9e4e640558fef1af100860008281004e1bac14b80450dee1b7c01087ff002a014402c80530d5a478c43d8169003a2e1c09890a727d9016600080510c5e009c37586f705020a5c372801501ea016438780790cb1014600080270dd60a0414b86e50dee014407a876d00b315342894051804e014431d40538d4e12f446f405180020a043758297008a1b7c37286f70ba2172c6d386ad0972237a013c281002a32d404a802700a2000404f8281052e1ffc37b863b238a1b2443d838c80a30004013805105020054118803b0dee3c0402981f51d0207240cb8e8326ce117c31d86c91d9d009e14082970ba6009c49d40539cd60b8c857405185020a5c00a842b0845009e000801500da03d411f81a68043131c1c6401180023e9c16592b3145e0c44118876b0c6600047d384950ed638547d786eb03263ec2006c0010e16153c2a48551000e0064376869d0d921b2c2b08011001a11cc0138a4706c600840d3879f0aba0144692817b16f101462ae8d25243605ec56f402196ca311c6208ad5060e03e2006c70b0032003426483ec8033000438580210de21b2c2a485510031010606a81a706c607cc27685571fcd008600084c90aa215240d380210e160ca42a78707097e0a540088271008200cc406897524d60862020c0010dc21c2c01083290e0e0104071897501562f8a020c0010a9e154401084bf0022420c13886e10e0e0a542a481a70e160ca4797829101de03dc5f18d3101564acc0e2813305d61712010c0950002152438585510041004626484cb0e1a333c3c98edd0022384c020884f00970a54126404180021c2c010402780021b5c24640118002132c3858ccf1dba0044010c6f100021b2c00cc1a70d79004614a800109961c2c00886ed0d920fb40b240118002132c3858011012a3c22008c00109961e4c76e87070e160ca400c808f014200cc18c83430022000200cc00109961c2c194870716aa4b0c01983190686004678482910dc21ab2006c0010dda1b240b24001800200440068d53016a356c2c1809506b500360008011016a051408c8271001a0b340bb8f3e8023000407a8019004202f4008809100a604ac08d814f0d62057c3808789202500660108019017a045c094815f029e024435880508043057c0a78001000a00840948019011a169c0d586748043008400080051fc100860108001000a1902010c0110002001400a879d06220254874401b89ce26e418d4001808200040af804b017a0244359801b0022018c029401b808200040258091017a04d40b64001809602f407d801b0082005400080530042027402c8019004e072c0e684ab029d009e041808c80430004029813f024202f435980fb0a824c2c09a86b30a821ccc3b380eb004e019200dc01b00fa014a00dc0bd00360084033809d0a82012a033c27d05e20b3c188879d00820b346be87310f8a1e3c0c586c31a66083a010c2cf06221e74020802100ce0464138885480cf0b3c02c4021859e0c443ce880300ce19b4010856d059a31d46e286411fc243a2033c11900321e5404640658272001a031c1910385014638087810e621e940e6871f1b22140402840418082042404686610df61be402580e100320504048801100a604fc36080630e36190c08a939703ae0054913801b069609f411b406390ba1f7c6bd405b8aba311a01fc03f037a0774743403f83c23a32008c05b021202340a786b10022057c04880bd05f21ca439687310e4a1c043ac91930fc21dc403181b5027603ec0468011002a0d0403280f70e2a038401f806680cb0054143801101220be4358815f00ca019c040834b024e4bfc068807504764d7c0a54081809629b425b406380b60424008815f029e1ac405e809105f2006c183808480b70a041ad82cd0ffe004400a8c0b0276045402d82fd012202f417c81911065016e0eb80151816018c75f80db00b61a6c0c0407d8002003200fc281003d01961408f0b195a0a2a00fc8d502660bba009c4dd111a00ba000c007000200443ff8081023209c403e80b5050203c400f8ebf01d64dac1578937005a129c009401f9de2022400080b502161ffc14080f1025e24dc08e80650102007c37b808b19de1b3431880c110b6129a045c08d02760454061809c811304bc0008065010200443ff811904e201f41fc817d09060224318867f022a053473e8f3b021a3eda044c30f0baa) (q (ReplayFast.packedGroup 6 0x3a00ac3570645004605380110029029e7519149037a44e2050c46b010f003418c88010946132a000c0870001027e0c78000813b0e7400040998652000204bc359000102561be80008123060c000408f835a0002046d1470001022e8fe8000811347fc000408587fa0002041c7550001020692e800080fb4954000407b8cfa000203cc511000101de376800080eb1b9c000406d8e420002033c6e10001019636e800080c31b2c000405b8d92000202bc50f00010156319800080a31bac000404d8dd20002024c50d0001011e0138230808b0a54007403f851e0854174403d8002143c01dc095001d00de5c482dc80570004390850f001a1b5c00287ff1b4e2bbc33782150cb1009e00082cb001d008e8a5837480333abc75485251c1500460cc81a31d550026004807b0352077474f400980223a9c0048eb0802b456c0ed8ebc8023071c0e9913e801f003c00c8023100600540088c21188234e436087dd23261c7400ec55d000d0056428801c8023000400e83450002007400a827f0d9600643198011058643a473f897504024d1485640118002007400a8633016e1c2401381b7006e48242b68045036209fc36580110f36335c01783f7072a27dc55b4011803a009c0db81b104fe003c01580db01d6037c0d38607002248bc10f923f252e001c58682770b7a00ec1008fa723ea42da01dc001003a003c00a81a70c66398484b8fc48023000400e800f002a069c319827f11ae0d8c7e280110402385a013c001003a09fc36589148047000400e801501ea011c36b803d04210076013801d23c20c4200ec001004e008c928801d0c6610ac462401d807e494401d80270046007400792b3062a4854215868502f223140b883e3066242cc0fa8054807f009c3ec831502f224ea013c03f0032009c2098f3c804f0004013801d188e008c00c84ed01fe43942878cd5159500fe013801d001e31a2013c0010046006431981c10cf1008e0e0803f003239fc01d802321ba094c42792c321c649840134023804600fc00c8e7f03b6071c0cc90df21c643a442785fd00ee42b2011c019007e39fc024802321bd01260f5803b007e006473f81d321c6213c129402393fe4a2401190dc803b007401f85e103d600ec00c804921d61794874863b1dda02e412940498bc2012423686848093006473f85e121be074c58590e2803b178400c804d00a2007434292b308de11b43a8401d80a2013400c800f00920074217846b16fe43947dc81131cfd00762f0804d00a201248fb8019003a33ac3ec8f8521c2439c2928006803b013402880490bc2006400e90e51e7a133c873401d83d600ec8fb800f062a05fc0bc8007003a443c8818fc3022616e2024c5e103d600ec00c800f23921f64217804880a301342f081eb001e35ac209805100ae05ac2b085e103d600ec40e85ed03ea093c21590b080a300ec00c8057239101366b584130bc207ac01d8019001e013402d806121d63d246e8805080c300ec2f285ed00c23d04028c16b021a0142030c019001e37441ed90e880b717840f5803b0032003c2178c4121d647242f2846b21d22dfc1ec8c16809b17840f5803b001e013402b8c4100b601842f28065221e44542ba83d9221101962b8857322220f648834061a22615c488b405b80320184875805b1f8d01862f081eb007600642f2806107b201948738dd721c90196517831504ee05e485981f51c2d018600c90e91f8a016e0bc831480af00ec1ed80570076016c2f28fc52386231202dc05b2231015e02b85e500b707e4747405783163222026c5e103d600ec00c800f035e495c62091c9009a0f8c0b580510ae643dc2f6910c80a301447de91c31f1501462f68fc7238605c2026c03b013215c418a81791f7a17b47e340498076026492b84cf262900fe0108310804f074c86f4023838e438a00ec05b03be107a00cc00105fa003c00c86cb04fe005416082c3003a07540f186330a1e02dc79787fd008a25d4075816f02021e6c055839501810076000801904fe0bf436582c300020844000801504fe1b2c01b86350dae02dc3848d7700461ff200cc0190c3a0074183932c803b006400784c3157207c4551401980020bf400786f71d7e322c8f082810ffe008406d91fb037201140178019196a143c026836502a605540968027084608f441586db0dca216c49f8dbf054600740f68be0803b007498740278002008431a8026803300048f0804505fa322c0dc8ebf01b600843ff8019121618d449b93cd0de900661408cb500020bf464591fb00764784022823d227a1bdc3ff8ebf01b606e401780190e160a0401f86d9020a24fc42d80210c6619fc211800f00663c04689804902e207d438b90b6809337b4741816b09a2311a01fc2fd1916108c569401d807607dc6c1401980020bf464591e10372011411e87ff1d7e036c01786f51b4e00640aa8a0a801f0004390801d007e0bf400785111ece18d4378869900923afc64587ff01b606e40228715005e08f45c18a0a809300040078051003a1d54787803f128200ec0ef82d51571003e000803f00a2007439080210c3a06c40c480611d12143454a800f128a06ac02b8e8d1d0201248d286d4801f000401f80510042018400e81d7018a09c449e8f0f128239ac0ec800e80c7018c0328e9305c6448a032c19703b63a5a031d11d1d22) (ReplayFast.packedGroup 6 0x398c00b8057002201dc03092b31d7e000a000c00100ae004400b80770d3e01840028003101a4fb2000c01900ae0034265835f0022005c03b80612542001405a8001000601bc06d802f101a124c0998a2f0049000600180110002007400a804900ae049403583a1098e002200ac01d0aa2006400a401d8032007400f80158996005401d401f8092069a00ec549034d006600880170d3a00f403b40178076005c01f80f509820d7c00186f70ffe307407781c5003d005e019800d099600ec00280b5000600440228da7008e1ffc07b8b1b0cdd000e01380030ad6008c001856b0ac2000c68b803b0622000c02b8413007218742768fe71ed2066c07a805e800700ec00c84c3003a005c0248011005201dc34e84131aa2000c087402980321874008807b0986152400e80170092029c020868d01ca01749a28034803b006426180490a9218740088001084e00ec00a84cb0d3a1a8c35584a300ee011412891c3187a0f0200cc03b00522d9400880b500f6001462380190062005c5938c3f15a22f6c17886b10cc61b0c00e851b10b100c601b8c408033015c0068029002201ec6238005062212a401883df07b21a3462080070946104c24592e705a605d42c48045238607ac58591350bb603a43f8927d187204440348e4900320e4474e403180ae003400880770d3a132c2098015000604f2014c311005200c401d8413000a015c02583d91a2610fa025c057001a004403b869d09960f440018167224d00c61888549009200c405380410096000c02983df0075014e02491270826059a025c0490a920c4401880a70082104c427804b006b07ac01a404b8092004403d8062808301240088dd9013a128c6674031809200042c48427087e117c0434029805200c401bc049000215240088597014200ec00a80ae806300a4188803d084e00040928561010e10fa014c311007a104c16940178022152402485a080274cb455c4011807601d4016801707d200b403680750076001400b80290e0600dc1b7835f0022022c07784c100261ab2014cd1307d5004e2db879b23be026c24983ea8023009c009803b0e0600dc260802d00ea03d400a8413002e01b464a800704e2010400880ad0051004e018803b06be0dbc07a80050e0600dc384804501de13040094031802e00ec03a802d07d100a60b18faa802f01d40168017010e009c96181eb0099005e01d802700ea01b40008397002e026c05180f51a5e24cc1b1876a802f00ec1cb839500020014013870300ea01b401b802d002e09c443d803100520a0c35680070ac2101426080f50126011402991fb008e04dc1b18073009607f47d48fad1dae4a447d2404b8ac23fac20c804a80a709c4000836303dd00c601d870b005a09ca00bc03b072a00140138075006e1c2407a887b183a005c0e7824723f6039a010c05100a600845738ab901062b7c56a819b0062001a029c05115ce2ae4551803b01062b7c0f88ad480a30074339802715d1007600e92f2806b011401a404d808a0c3a00ec1df060e19cc00e821301fe312a00ec73d10ca19cc7e7801d1895010e038800102461a1c1ff804316162e240368384809715644fd401586be000400a83190ac621340468124801f023c007403f80ce003a01bc065001d00ce028800e805b0134007402b804e00aa00ac03b000a0d7c05a80151b7a00140168061237a03347e880010cfe014c0f5803e805b021451a401587be03d40d38037011900060008055007500463278435041a159a000c027000200442c8846507ae049410481e50d0616dc03e40018066004426f818b0002069c025802d0a6215442a9800702a2009c0448ebf15fe291c040805b0e6201fc24e87a5098600545a38ddd16e5020635886b30d160ce4210875b12a6013c603407f948e15646b2402d804e00b202dcb59043a4e3a016c00f009600440008125034e013426f805b012e367c044807f008e07949288017005a16dc6a382e70e1e196c24c88030112343c0a38a9515fe326a03fc001024a069c6cf868300b6250c307404b801e004404b800f002200040d381250066013402d80270112012c03f808101160e040ab86830666003c00081a700b6049407891c30d06056414a80eb1b3e040412281bf1af1022e148800e8103016c202833f15ca36fa03fc1a507a9012e49892c10d0100ce00880330002049401d800f004e16bc02d80910e1a1a0c6cf86bb010249441e98baa8067003c02d8095034d0046007801100b601dc0368709034e470c0ab804a8023004402d807700da008e07a81a6802300445ac805b00ee01b404580331a1e009c0448a2d15722dec27c81cd00fe4cb46789251203d004602d807700da022c401818b0022296417b8023184d004602d807700da00cc0138803031602a4687808909f20bdc178807f002224f485f407f846201fa054c05b00ee01b404580a914021eac53340a984d20c943d2914b1bc602a2045c00f0e120a54045403380b601dc03680271006062c61086b300662b7c53e805b00ee01b407e89fc8067016c03b806d16f100461348a168013003c019805100120042057c00f006601441f340ad96ca47cc4da40a98eb62b8c9208b7a814f01b42cd409f96f20c1c56f4089945e2b6a01fc31101b2250430e80dd212900960168025002e00fc04f83c70cde1224044407580ea))) (q (ReplayFast.packedGroup 3 0xbf41748047000e009c02689ad2386213c45b80590336027a004c003004e0a0465a80470dee013496193450f1a1964964838923864fb4067800d05a601640168a3706c5000e0138311000a000c9a282630076001c8e18027000a0c44006800900f24b94169400d9c323f3402281ff1f210026013800503362b7c59382f104fa013c62040078002009c55c8b5916ca006c0034005830e004a001c045028d0006008800100f600ea000c03b000200ac00140018076006400b80030022015c006807709964a84030835f0002001482040018032015c00684cb06be004400b807700c24a840018001000b029405592b30692) (q (ReplayFast.packedGroup 2 0xa002c0050066000a002c03b000e001474b802725661a1476280510076001c0028e97004e2b9c56c8df701fe311a002c2fd000a009c1408047191632d47298df7053600ec013800700423b148f880430da223b2003c00701310006000800e8013000454a400780ea000a002c0270009000e00182810012) (ReplayFast.packedGroup 1 0x800b000d0006013800d062200140018001069a0022000c11f0001003637b80078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37584 : (runProg 6 (evenMask 217) (s37584,get4 s37584 0) p37584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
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
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h68 h74 h76 h84 h87 h90 h94 h96 h107 h109 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37584 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7503,(R u1 Z5 1)⟩,⟨(R u20 Z989 20),(R (R Z5219 u56 56) u120 120),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1898,(R (R Z5750 u56 56) u120 120),Z1898,Z1898⟩,⟨Z2652,(R Z6766 u68 68),Z2652,Z2652⟩⟩,⟨⟨Z271,Z4200,Z7615,Z271⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5299 u117 117),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2058,Z5878,Z2058,Z2058⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z6840 u28 28) u68 68),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z519,(R Z4522 u109 109),(R Z7755 u28 28),Z519⟩,⟨(R u63 Z1557 63),(R Z5519 u96 96),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2259,(R Z6256 u28 28),Z2259,Z2259⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7012,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4970 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,(R (R (R (R Z5647 u56 56) u96 96) u117 117) u120 120),Z1763,Z1763⟩,⟨Z2485,(R Z6544 u28 28),Z2485,Z2485⟩,⟨Z3519,Z7329,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,Z7536,(R u65 Z27 65)⟩,⟨Z1076,(R (R Z5238 u96 96) u107 107),Z1076,Z1076⟩,⟨Z1950,(R (R Z5771 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2674,(R Z6788 u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z322 71),Z4322,Z7656,(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R Z5427 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2105,(R Z5976 u68 68),Z2105,Z2105⟩,⟨(R u121 Z2958 121),(R Z6857 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z609,(R (R (R Z4610 u56 56) u107 107) u120 120),Z7774,Z609⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5562 u109 109) u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2304,Z6328,Z2304,Z2304⟩,⟨(R u126 Z3302 126),Z7211,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z799,(R (R (R Z4988 u56 56) u96 96) u120 120),Z799,Z799⟩,⟨(R Z1816 u107 107),(R (R Z5669 u56 56) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2506,Z6628,Z2506,Z2506⟩,⟨Z3613,Z7420,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,Z7571,(R u65 Z67 65)⟩,⟨Z1115,(R Z5260 u109 109),Z1115,Z1115⟩,⟨Z1974,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1974,Z1974⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6805 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4408 u117 117),Z7703,(R u7 Z343 7)⟩,⟨Z1389,(R (R Z5451 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u74 Z2171 74),Z6044,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6878 u68 68),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z656,(R (R Z4700 u56 56) u120 120),Z7804,Z656⟩,⟨(R u65 Z1700 65),(R Z5598 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2365 62),Z6408,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,(R Z7250 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z851 65),Z5014,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,(R (R Z5695 u56 56) u120 120),Z1832,Z1832⟩,⟨Z2581,Z6704,Z2581,Z2581⟩,⟨Z3658,(R Z7449 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3884,(R Z7592 u28 28),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1149 7),(R Z5279 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R (R Z5833 u109 109) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2781 62),(R Z6821 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4463 u96 96),(R Z7735 u28 28),(R u65 Z424 65)⟩,⟨(R Z1470 u61 61),Z5494,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2243,Z6184,Z2243,Z2243⟩,⟨Z3106,Z6957,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z707 7),Z4932,Z7828,(R u7 Z707 7)⟩,⟨Z1741,(R (R Z5619 u96 96) u107 107),Z1741,Z1741⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6488,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3437,Z7275,Z3437,Z3437⟩⟩,⟨⟨Z943,Z5037,Z943,Z943⟩,⟨Z1858,(R Z5723 u107 107),Z1858,Z1858⟩,⟨Z2613,(R Z6730 u68 68),Z2613,Z2613⟩,⟨Z3710,Z7477,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R Z7512 u28 28),(R u1 Z15 1)⟩,⟨Z1038,Z5225,Z1038,Z1038⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5756 u107 107),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2658,(R Z6771 u68 68),Z2658,Z2658⟩⟩,⟨⟨Z292,Z4214,Z7625,Z292⟩,⟨(R u121 Z1276 121),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2071,Z5906,Z2071,Z2071⟩,⟨(R u57 Z2936 57),(R (R Z6844 u28 28) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4548,(R Z7760 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨(R u63 Z1566 63),(R Z5534 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2263,Z6272,Z2263,Z2263⟩,⟨(R u126 Z3201 126),Z7175,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z754,(R Z4975 u117 117),Z754,Z754⟩,⟨Z1779,(R Z5654 u107 107),Z1779,Z1779⟩,⟨Z2489,(R Z6564 u28 28),Z2489,Z2489⟩,⟨Z3534,(R Z7360 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7541,(R u65 Z31 65)⟩,⟨Z1080,(R Z5242 u96 96),Z1080,Z1080⟩,⟨Z1956,Z5777,Z1956,Z1956⟩,⟨(R u20 Z2681 20),(R Z6793 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4340 u109 109),Z7671,(R u71 Z329 71)⟩,⟨Z1370,(R Z5432 u96 96),Z1370,Z1370⟩,⟨Z2136,(R (R Z5992 u28 28) u68 68),Z2136,Z2136⟩,⟨(R u121 Z2962 121),(R Z6863 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z623,(R (R Z4636 u109 109) u117 117),Z7781,Z623⟩,⟨(R u1 Z1663 1),(R (R Z5574 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2316 u61 61),Z6348,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3319,Z7223,Z3319,Z3319⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4993 u107 107),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1820,(R Z5674 u107 107),Z1820,Z1820⟩,⟨(R u57 Z2518 57),Z6644,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,Z7436,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R Z7578 u28 28),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),(R (R Z5265 u56 56) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5809 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2729,(R Z6809 u68 68),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z364 71),(R Z4422 u96 96),Z7708,(R u71 Z364 71)⟩,⟨Z1393,Z5467,Z1393,Z1393⟩,⟨(R u74 Z2180 74),Z6057,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u121 Z3046 121),(R Z6883 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z676,(R (R Z4722 u56 56) u120 120),Z7810,Z676⟩,⟨Z1706,(R (R (R Z5605 u56 56) u96 96) u120 120),Z1706,Z1706⟩,⟨(R u126 Z2386 126),Z6424,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,(R Z7256 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z859,(R (R Z5021 u107 107) u109 109),Z859,Z859⟩,⟨Z1836,(R Z5703 u117 117),Z1836,Z1836⟩,⟨Z2589,(R Z6714 u68 68),Z2589,Z2589⟩,⟨Z3666,Z7457,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4062,(R Z7596 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1193 20),(R Z5283 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2019 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2815 126),(R Z6828 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4474,(R Z7739 u28 28),(R u65 Z431 65)⟩,⟨(R Z1495 u94 94),(R (R (R Z5503 u56 56) u117 117) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2247,Z6200,Z2247,Z2247⟩,⟨Z3116,Z6969,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z716 7),Z4952,Z7832,(R u7 Z716 7)⟩,⟨Z1749,(R (R Z5625 u96 96) u109 109),Z1749,Z1749⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6500,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3446,Z7287,Z3446,Z3446⟩⟩,⟨⟨(R Z967 u84 84),Z5042,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1868 u68 68),(R (R (R Z5729 u56 56) u109 109) u120 120),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2629,(R Z6751 u68 68),Z2629,Z2629⟩,⟨Z3716,Z7484,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,Z7518,(R u65 Z19 65)⟩,⟨Z1047,Z5229,Z1047,Z1047⟩,⟨Z1926,(R Z5761 u109 109),Z1926,Z1926⟩,⟨Z2662,(R Z6779 u68 68),Z2662,Z2662⟩⟩,⟨⟨Z296,Z4228,Z7629,Z296⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5419,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R Z2079 u120 120),Z5930,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2941 57),(R Z6848 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4566,(R Z7764 u28 28),(R u12 Z555 12)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5540,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨Z2285,Z6296,Z2285,Z2285⟩,⟨(R u63 Z3228 63),Z7191,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u12 Z770 12),(R Z4980 u96 96),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1791,(R (R Z5660 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2498,Z6584,Z2498,Z2498⟩,⟨Z3575,Z7402,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3835,Z7559,Z35⟩,⟨Z1101,Z5247,Z1101,Z1101⟩,⟨Z1962,(R Z5784 u117 117),Z1962,Z1962⟩,⟨Z2695,(R Z6797 u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z335 7),Z4364,(R Z7690 u28 28),(R u7 Z335 7)⟩,⟨Z1375,(R Z5436 u96 96),Z1375,Z1375⟩,⟨(R Z2159 u10 10),(R Z6008 u68 68),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6867 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z646,Z4654,Z7793,Z646⟩,⟨(R u1 Z1674 1),(R (R Z5584 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2348,(R Z6364 u28 28),Z2348,Z2348⟩,⟨Z3325,(R Z7238 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z823 1),(R Z4998 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1824,(R Z5680 u109 109),Z1824,Z1824⟩,⟨(R u121 Z2541 121),Z6664,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,Z7440,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,Z7583,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z5270,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2738,(R Z6813 u68 68),Z2738,Z2738⟩⟩,⟨⟨Z387,(R (R Z4436 u96 96) u107 107),Z7719,Z387⟩,⟨Z1449,(R Z5474 u107 107),Z1449,Z1449⟩,⟨Z2198,Z6076,Z2198,Z2198⟩,⟨(R Z3092 u64 64),Z6913,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z682,(R Z4924 u96 96),Z7819,Z682⟩,⟨Z1726,(R Z5610 u96 96),Z1726,Z1726⟩,⟨(R u126 Z2393 126),Z6448,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z7262,Z3385,Z3385⟩⟩,⟨⟨Z897,(R (R Z5025 u107 107) u117 117),Z897,Z897⟩,⟨Z1845,Z5711,Z1845,Z1845⟩,⟨Z2599,(R Z6720 u68 68),Z2599,Z2599⟩,⟨Z3679,Z7463,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4079,Z7603,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),(R (R Z5288 u109 109) u117 117),(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z2024,(R (R Z5854 u56 56) u120 120),Z2024,Z2024⟩,⟨Z2825,(R Z6832 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4490,(R Z7744 u28 28),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u62 Z1504 62),(R Z5511 u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u12 Z2251 12),Z6216,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3120 u122 122),Z6983,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4958 u109 109),Z7844,(R u7 Z723 7)⟩,⟨Z1754,(R (R Z5630 u96 96) u109 109),Z1754,Z1754⟩,⟨Z2461,Z6512,Z2461,Z2461⟩,⟨Z3458,Z7291,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z973 20),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1876,(R (R Z5735 u56 56) u120 120),Z1876,Z1876⟩,⟨Z2635,(R Z6756 u68 68),Z2635,Z2635⟩,⟨Z3725,(R Z7491 u28 28),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R Z7524 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5233,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1931,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1931,Z1931⟩,⟨Z2666,(R Z6784 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z317 7),Z4248,Z7634,(R u7 Z317 7)⟩,⟨Z1341,(R Z5423 u109 109),Z1341,Z1341⟩,⟨Z2083,(R Z5956 u68 68),Z2083,Z2083⟩,⟨(R u121 Z2954 121),(R Z6853 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4590 u107 107) u109 109),(R Z7768 u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1608,(R Z5552 u107 107),Z1608,Z1608⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6312 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7200,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z776 12),(R Z4984 u96 96),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1803,Z5665,Z1803,Z1803⟩,⟨Z2502,Z6600,Z2502,Z2502⟩,⟨Z3593,Z7409,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,Z7564,(R u1 Z41 1)⟩,⟨Z1106,(R Z5254 u117 117),Z1106,Z1106⟩,⟨Z1969,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1969,Z1969⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6801 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4392 u109 109),(R Z7695 u28 28),(R u7 Z339 7)⟩,⟨Z1384,(R (R (R Z5440 u56 56) u96 96) u120 120),Z1384,Z1384⟩,⟨Z2163,(R Z6024 u68 68),Z2163,Z2163⟩,⟨(R u57 Z3020 57),(R Z6874 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4682 u56 56) u120 120),Z7798,(R Z651 u109 109)⟩,⟨(R u65 Z1692 65),(R (R Z5590 u96 96) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2358 62),Z6384,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3333,Z7245,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z843 65),(R Z5008 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,(R Z5689 u117 117),Z1828,Z1828⟩,⟨(R Z2556 u117 117),Z6688,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3644,(R Z7444 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R Z7588 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5274 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2745 u61 61),(R Z6817 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4456 u96 96) u117 117),Z7729,(R u74 (R u65 Z415 65) 74)⟩,⟨Z1459,(R Z5483 u109 109),Z1459,Z1459⟩,⟨Z2210,Z6100,Z2210,Z2210⟩,⟨Z3102,Z6942,Z3102,Z3102⟩⟩,⟨⟨(R u74 Z691 74),(R Z4928 u107 107),Z7824,(R u74 Z691 74)⟩,⟨Z1735,(R (R (R Z5614 u56 56) u96 96) u120 120),Z1735,Z1735⟩,⟨(R u63 Z2404 63),Z6468,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3425,Z7268,Z3425,Z3425⟩⟩,⟨⟨Z909,(R (R Z5032 u109 109) u117 117),Z909,Z909⟩,⟨Z1850,(R (R Z5717 u107 107) u109 109),Z1850,Z1850⟩,⟨(R Z2608 u122 122),(R Z6724 u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3696,Z7468,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4110 u56 56) u120 120),Z7608,Z267⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5293,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2053 u56 56),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u63 Z2842 63),(R Z6836 u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4504 u56 56) u120 120),(R Z7750 u28 28),(R (R u74 Z488 74) u76 76)⟩,⟨(R u62 Z1516 62),(R Z5515 u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u12 Z2255 12),Z6240,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u62 Z3188 62),(R Z6994 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4966 u96 96),Z7851,(R u71 Z739 71)⟩,⟨Z1759,(R (R (R Z5635 u56 56) u96 96) u120 120),Z1759,Z1759⟩,⟨(R Z2477 u64 64),Z6528,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3503,(R Z7322 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u20 Z980 20),(R Z5209 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1893,Z5741,Z1893,Z1893⟩,⟨Z2646,(R Z6761 u68 68),Z2646,Z2646⟩,⟨Z3738,Z7497,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,Z7508,(R u1 Z6 1)⟩,⟨(R (R u20 Z996 20) u28 28),Z5220,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1919 u109 109),(R (R Z5753 u107 107) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2655,(R Z6768 u68 68),Z2655,Z2655⟩⟩,⟨⟨Z287,(R Z4204 u96 96),Z7617,Z287⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5300 u56 56) u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2061,Z5886,Z2061,Z2061⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z6841 u28 28) u68 68),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z540 u76 76),Z4530,(R Z7756 u28 28),(R Z540 u76 76)⟩,⟨Z1558,(R Z5524 u109 109),Z1558,Z1558⟩,⟨(R u12 Z2260 12),Z6260,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3195 126),Z7014,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4971 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1764,(R (R Z5648 u96 96) u117 117),Z1764,Z1764⟩,⟨Z2486,(R Z6548 u28 28),Z2486,Z2486⟩,⟨Z3524,Z7349,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,Z7537,(R u65 Z28 65)⟩,⟨Z1077,(R (R Z5239 u96 96) u109 109),Z1077,Z1077⟩,⟨Z1951,Z5772,Z1951,Z1951⟩,⟨(R u20 Z2675 20),(R Z6789 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z324 71),Z4330,Z7659,(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R (R Z5428 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2117 121),(R Z5980 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),(R Z6858 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z615,(R Z4614 u107 107),Z7778,Z615⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5563 u56 56) u109 109) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2306,Z6332,Z2306,Z2306⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7216,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4989 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1817 u107 107),Z5670,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2507,Z6632,Z2507,Z2507⟩,⟨Z3614,Z7421,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,Z7572,(R u65 Z68 65)⟩,⟨Z1121,Z5261,Z1121,Z1121⟩,⟨Z1975,(R Z5800 u107 107),Z1975,Z1975⟩,⟨Z2720,(R Z6806 u68 68),Z2720,Z2720⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4410 u56 56) u120 120),Z7704,(R u7 Z344 7)⟩,⟨Z1390,(R (R Z5461 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2173,Z6048,Z2173,Z2173⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6879 u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z661,(R (R (R Z4710 u56 56) u117 117) u120 120),Z7806,Z661⟩,⟨(R u65 Z1701 65),(R (R Z5599 u96 96) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2367 62),(R Z6412 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,(R Z7253 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z853 65),Z5015,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z5696,Z1833,Z1833⟩,⟨Z2582,Z6705,Z2582,Z2582⟩,⟨Z3661,(R Z7450 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,Z3885,(R Z7593 u28 28),Z194⟩,⟨Z1182,(R Z5280 u107 107),Z1182,Z1182⟩,⟨(R u71 Z2013 71),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2789 62),(R Z6822 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4464 u96 96),(R Z7736 u28 28),(R u65 Z427 65)⟩,⟨(R Z1471 u61 61),(R (R Z5496 u56 56) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2244,Z6188,Z2244,Z2244⟩,⟨Z3107,Z6960,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z710 7),(R Z4933 u117 117),Z7829,(R u7 Z710 7)⟩,⟨Z1743,(R (R (R Z5621 u96 96) u107 107) u117 117),Z1743,Z1743⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6492,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3439,Z7276,Z3439,Z3439⟩⟩,⟨⟨Z958,(R Z5038 u117 117),Z958,Z958⟩,⟨Z1861,(R Z5725 u109 109),Z1861,Z1861⟩,⟨Z2619,(R Z6748 u68 68),Z2619,Z2619⟩,⟨Z3712,Z7479,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,Z7513,(R u1 Z16 1)⟩,⟨Z1041,(R Z5226 u107 107),Z1041,Z1041⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5757 u107 107) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2659,(R Z6772 u68 68),Z2659,Z2659⟩⟩,⟨⟨Z293,Z4216,Z7626,Z293⟩,⟨(R u121 Z1277 121),(R Z5308 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2074,Z5910,Z2074,Z2074⟩,⟨(R u57 Z2937 57),(R (R Z6845 u28 28) u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4554 u107 107),(R Z7761 u28 28),(R Z545 u107 107)⟩,⟨Z1574,Z5537,Z1574,Z1574⟩,⟨Z2279,Z6276,Z2279,Z2279⟩,⟨(R u126 Z3202 126),Z7179,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z758,(R (R Z4976 u56 56) u120 120),Z758,Z758⟩,⟨Z1787,(R Z5655 u109 109),Z1787,Z1787⟩,⟨Z2491,Z6572,Z2491,Z2491⟩,⟨Z3550,Z7367,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,Z7547,(R u65 Z32 65)⟩,⟨Z1082,(R (R Z5243 u96 96) u117 117),Z1082,Z1082⟩,⟨Z1957,(R (R Z5780 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u20 Z2682 20),(R Z6794 u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z331 71),Z4342,Z7672,(R u71 Z331 71)⟩,⟨Z1372,(R Z5433 u96 96),Z1372,Z1372⟩,⟨Z2141,(R Z5996 u68 68),Z2141,Z2141⟩,⟨(R u121 Z2963 121),(R Z6864 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,(R (R (R Z4638 u56 56) u109 109) u120 120),Z7783,Z625⟩,⟨(R u1 Z1666 1),(R Z5577 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2318 u61 61),Z6352,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3320,Z7224,Z3320,Z3320⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4994 u109 109),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1821,(R (R Z5676 u107 107) u117 117),Z1821,Z1821⟩,⟨(R u57 Z2521 57),Z6652,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3619,Z7437,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z7579,Z88⟩,⟨(R Z1127 u94 94),Z5266,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1984 7),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2731,(R Z6810 u68 68),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z368 71),(R Z4429 u96 96),Z7713,(R u71 Z368 71)⟩,⟨(R u90 Z1424 90),Z5468,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2183 u122 122),Z6060,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3048 121),Z6903,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z677 u10 10),(R (R Z4724 u56 56) u120 120),Z7812,(R Z677 u10 10)⟩,⟨Z1712,(R Z5606 u96 96),Z1712,Z1712⟩,⟨(R u126 Z2388 126),Z6428,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,Z7258,Z3380,Z3380⟩⟩,⟨⟨Z864,(R Z5022 u107 107),Z864,Z864⟩,⟨Z1837,(R (R Z5705 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2590,(R Z6717 u68 68),Z2590,Z2590⟩,⟨Z3668,Z7458,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4074,Z7598,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1199 20),(R Z5285 u109 109),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2021 71),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2816 126),(R (R Z6829 u28 28) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4478 u107 107),(R Z7740 u28 28),(R u90 (R u74 Z472 74) 90)⟩,⟨(R Z1496 u94 94),(R (R Z5506 u56 56) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2248,Z6204,Z2248,Z2248⟩,⟨Z3117,Z6976,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z719 7),(R Z4953 u96 96),Z7839,(R u7 Z719 7)⟩,⟨Z1750,(R (R Z5626 u96 96) u109 109),Z1750,Z1750⟩,⟨Z2454,Z6504,Z2454,Z2454⟩,⟨Z3447,Z7288,Z3447,Z3447⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5044 u56 56) u120 120),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1869 u68 68),(R Z5730 u109 109),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2630,(R Z6753 u68 68),Z2630,Z2630⟩,⟨Z3718,Z7486,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,Z7520,(R u65 Z20 65)⟩,⟨Z1049,Z5230,Z1049,Z1049⟩,⟨Z1927,(R Z5762 u109 109),Z1927,Z1927⟩,⟨Z2663,(R Z6780 u68 68),Z2663,Z2663⟩⟩,⟨⟨Z297,(R Z4240 u117 117),Z7630,Z297⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5420,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R Z2080 u120 120),Z5934,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2945 57),(R Z6849 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z564 12),Z4570,(R Z7765 u28 28),(R u12 Z564 12)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z5545,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6300,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u63 Z3229 63),(R Z7192 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4981 u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1792,Z5661,Z1792,Z1792⟩,⟨Z2499,Z6588,Z2499,Z2499⟩,⟨Z3579,Z7405,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3837,Z7561,(R u1 Z36 1)⟩,⟨Z1102,Z5248,Z1102,Z1102⟩,⟨Z1963,(R (R Z5786 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2700,(R Z6798 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z336 7),(R Z4372 u96 96),(R Z7692 u28 28),(R u7 Z336 7)⟩,⟨Z1376,(R Z5437 u96 96),Z1376,Z1376⟩,⟨(R Z2160 u10 10),(R Z6012 u68 68),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6868 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4662 u56 56) u120 120),Z7794,(R Z647 u109 109)⟩,⟨(R u1 Z1677 1),(R Z5587 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2351 62),Z6368,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3326,Z7239,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4999 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1825,(R (R Z5683 u109 109) u117 117),Z1825,Z1825⟩,⟨(R u121 Z2542 121),Z6672,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,Z7441,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,Z7584,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z5271,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z5821 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2740 u61 61),(R Z6814 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4440 u96 96) u109 109),Z7723,(R u1 Z398 1)⟩,⟨Z1450,(R (R Z5477 u107 107) u117 117),Z1450,Z1450⟩,⟨Z2200,Z6080,Z2200,Z2200⟩,⟨(R (R Z3093 u28 28) u64 64),Z6919,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u74 Z683 74),Z4925,Z7821,(R u74 Z683 74)⟩,⟨Z1729,(R Z5611 u96 96),Z1729,Z1729⟩,⟨(R u126 Z2394 126),Z6452,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3386,Z7263,Z3386,Z3386⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1846,(R Z5713 u117 117),Z1846,Z1846⟩,⟨Z2602,(R (R Z6721 u28 28) u68 68),Z2602,Z2602⟩,⟨Z3689,Z7464,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4086 u107 107),Z7604,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z5289 u56 56) u109 109) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2030,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2030,Z2030⟩,⟨(R u63 Z2836 63),(R Z6833 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u74 Z484 74),Z4494,(R Z7746 u28 28),(R u74 Z484 74)⟩,⟨(R u62 Z1509 62),(R (R Z5512 u96 96) u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2252 12),Z6224,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3121 u122 122),Z6988,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z725 7),Z4960,Z7845,(R u7 Z725 7)⟩,⟨Z1755,(R Z5632 u96 96),Z1755,Z1755⟩,⟨Z2463,Z6516,Z2463,Z2463⟩,⟨Z3469,Z7293,Z3469,Z3469⟩⟩,⟨⟨(R u20 Z974 20),(R Z5052 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1879,Z5736,Z1879,Z1879⟩,⟨Z2642,(R Z6757 u68 68),Z2642,Z2642⟩,⟨Z3733,Z7494,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3786,(R Z7526 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5235 u96 96),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1937,(R Z5766 u109 109),Z1937,Z1937⟩,⟨Z2668,(R Z6785 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z318 71),Z4316,Z7639,(R u71 Z318 71)⟩,⟨Z1358,Z5424,Z1358,Z1358⟩,⟨(R u57 Z2086 57),(R Z5964 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R Z6854 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),(R Z4594 u107 107),Z7769,(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨Z1609,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1609,Z1609⟩,⟨(R Z2294 u76 76),Z6316,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7202,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z777 12),(R Z4985 u96 96),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1813 u107 107),Z5666,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2503,Z6604,Z2503,Z2503⟩,⟨Z3609,Z7412,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,Z7566,(R u1 Z42 1)⟩,⟨Z1108,(R (R Z5255 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1971,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z1971,Z1971⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6802 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4400,(R Z7696 u28 28),(R u7 Z340 7)⟩,⟨Z1385,(R Z5441 u96 96),Z1385,Z1385⟩,⟨Z2164,(R Z6028 u68 68),Z2164,Z2164⟩,⟨(R u57 Z3021 57),(R Z6875 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z652,(R (R Z4684 u56 56) u120 120),Z7799,Z652⟩,⟨(R u65 Z1694 65),(R Z5591 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2360 62),Z6392,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3337,Z7247,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5009 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,(R (R Z5690 u56 56) u120 120),Z1829,Z1829⟩,⟨Z2560,Z6689,Z2560,Z2560⟩,⟨Z3645,(R Z7445 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3881,(R Z7589 u28 28),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u7 Z1145 7),Z5275,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2772,(R Z6818 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z4458 u56 56) u96 96) u120 120),Z7732,(R u74 (R u65 Z418 65) 74)⟩,⟨Z1461,(R (R Z5484 u109 109) u117 117),Z1461,Z1461⟩,⟨Z2212,Z6172,Z2212,Z2212⟩,⟨Z3103,Z6944,Z3103,Z3103⟩⟩,⟨⟨(R u74 Z696 74),(R Z4929 u109 109),Z7825,(R u74 Z696 74)⟩,⟨Z1736,(R Z5615 u96 96),Z1736,Z1736⟩,⟨(R u63 Z2407 63),Z6472,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3427,Z7269,Z3427,Z3427⟩⟩,⟨⟨(R u90 Z910 90),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1852,(R Z5718 u107 107),Z1852,Z1852⟩,⟨(R Z2610 u122 122),(R Z6726 u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3706,Z7469,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4111 u56 56) u120 120),Z7612,Z268⟩,⟨Z1235,(R Z5294 u117 117),Z1235,Z1235⟩,⟨(R Z2054 u56 56),(R (R Z5866 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z2848 u56 56),(R Z6837 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z493,Z4506,(R Z7751 u28 28),Z493⟩,⟨(R u62 Z1520 62),(R Z5516 u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2256,Z6244,Z2256,Z2256⟩,⟨(R u62 Z3191 62),(R Z6997 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4967,Z7852,(R u71 Z740 71)⟩,⟨Z1760,(R (R (R Z5640 u56 56) u96 96) u120 120),Z1760,Z1760⟩,⟨(R Z2478 u64 64),Z6532,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3512,Z7323,Z3512,Z3512⟩⟩,⟨⟨(R u20 Z982 20),Z5211,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1894,(R (R Z5744 u56 56) u120 120),Z1894,Z1894⟩,⟨Z2647,(R Z6762 u68 68),Z2647,Z2647⟩,⟨Z3739,Z7498,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,Z7510,(R u1 Z7 1)⟩,⟨Z1023,(R Z5222 u96 96),Z1023,Z1023⟩,⟨(R Z1920 u117 117),(R Z5754 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2656,(R (R Z6769 u28 28) u68 68),Z2656,Z2656⟩⟩,⟨⟨Z289,Z4206,Z7622,Z289⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5301,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2067,Z5898,Z2067,Z2067⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z6842 u28 28) u68 68),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4542 u56 56) u120 120),(R Z7757 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1559,Z5527,Z1559,Z1559⟩,⟨(R u12 Z2261 12),Z6264,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3197 126),Z7018,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4972,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R (R (R Z5650 u56 56) u96 96) u120 120),Z1765,Z1765⟩,⟨Z2487,(R Z6552 u28 28),Z2487,Z2487⟩,⟨Z3528,(R Z7353 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,Z7538,(R u65 Z29 65)⟩,⟨Z1078,(R Z5240 u96 96),Z1078,Z1078⟩,⟨Z1953,(R Z5775 u117 117),Z1953,Z1953⟩,⟨(R u20 Z2676 20),(R Z6790 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4334 u107 107),Z7663,(R u71 Z326 71)⟩,⟨(R Z1366 u28 28),Z5429,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2119 121),(R Z5984 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),(R Z6859 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z620,(R Z4624 u109 109),Z7779,Z620⟩,⟨(R (R Z1632 u28 28) u64 64),Z5566,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2310,Z6337,Z2310,Z2310⟩,⟨Z3317,(R Z7217 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z806 u76 76),Z4991,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1818,(R (R Z5672 u107 107) u109 109),Z1818,Z1818⟩,⟨(R u57 Z2509 57),Z6636,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z7423,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3864,Z7575,(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1123 u94 94),Z5262,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1976,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1976,Z1976⟩,⟨Z2722,(R Z6807 u68 68),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4412 u56 56) u120 120),Z7705,(R u71 Z362 71)⟩,⟨Z1391,(R Z5465 u109 109),Z1391,Z1391⟩,⟨(R u74 Z2175 74),Z6052,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u57 Z3032 57),(R Z6880 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z667,(R (R (R Z4712 u56 56) u117 117) u120 120),Z7808,Z667⟩,⟨(R u65 Z1703 65),(R (R Z5600 u96 96) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2368 62),Z6416,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3375,(R Z7254 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),(R Z5017 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R (R Z5699 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2585,Z6708,Z2585,Z2585⟩,⟨Z3663,(R Z7451 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R Z7594 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1183 20),(R (R Z5281 u107 107) u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2016 71),(R (R Z5840 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2790 62),(R Z6825 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4470,(R Z7737 u28 28),(R u65 Z428 65)⟩,⟨Z1487,(R Z5499 u117 117),Z1487,Z1487⟩,⟨Z2245,Z6192,Z2245,Z2245⟩,⟨Z3114,(R Z6961 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4934 u56 56) u120 120),Z7830,(R u7 Z713 7)⟩,⟨Z1744,(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120),Z1744,Z1744⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6496 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3441,Z7277,Z3441,Z3441⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5039 u56 56) u120 120),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1866 u68 68),(R Z5726 u109 109),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2620,(R Z6749 u68 68),Z2620,Z2620⟩,⟨Z3713,Z7480,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3764,Z7515,(R u1 Z17 1)⟩,⟨Z1044,(R Z5227 u109 109),Z1044,Z1044⟩,⟨Z1924,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1924,Z1924⟩,⟨Z2660,(R Z6775 u68 68),Z2660,Z2660⟩⟩,⟨⟨Z294,(R Z4218 u107 107),Z7627,Z294⟩,⟨(R u121 Z1279 121),(R (R Z5310 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2077 u120 120),Z5918,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2939 57),(R (R Z6846 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4558 u109 109),(R Z7762 u28 28),(R u12 Z551 12)⟩,⟨Z1591,(R Z5538 u117 117),Z1591,Z1591⟩,⟨Z2280,Z6284,Z2280,Z2280⟩,⟨(R u126 Z3207 126),Z7185,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z764 12),Z4977,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1788,Z5656,Z1788,Z1788⟩,⟨Z2495,Z6576,Z2495,Z2495⟩,⟨Z3572,Z7398,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,Z7548,(R u65 Z33 65)⟩,⟨Z1088,(R (R (R Z5244 u56 56) u96 96) u120 120),Z1088,Z1088⟩,⟨Z1960,Z5781,Z1960,Z1960⟩,⟨(R u20 Z2686 20),(R Z6795 u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4350,(R Z7688 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨Z1373,(R (R Z5434 u96 96) u107 107),Z1373,Z1373⟩,⟨Z2147,(R Z6000 u68 68),Z2147,Z2147⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6865 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z628,(R (R (R Z4640 u56 56) u109 109) u120 120),Z7791,Z628⟩,⟨(R u1 Z1668 1),(R (R Z5578 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2319 u61 61),Z6356,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3322,Z7225,Z3322,Z3322⟩⟩,⟨⟨Z811,Z4995,Z811,Z811⟩,⟨Z1822,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1822,Z1822⟩,⟨(R u57 Z2522 57),Z6656,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3620,Z7438,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,Z7581,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5268 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1986 7),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2732,(R Z6811 u68 68),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z369 71),(R Z4430 u96 96),Z7714,(R u71 Z369 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5470 u56 56) u120 120),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2194,Z6068,Z2194,Z2194⟩,⟨(R u121 Z3059 121),Z6905,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z679 74),Z4922,Z7813,(R u74 Z679 74)⟩,⟨Z1723,(R (R Z5608 u96 96) u107 107),Z1723,Z1723⟩,⟨(R u126 Z2390 126),Z6432,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,Z7259,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z877 20),(R Z5023 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1838,(R Z5709 u109 109),Z1838,Z1838⟩,⟨Z2596,(R Z6718 u68 68),Z2596,Z2596⟩,⟨Z3670,Z7459,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4076,Z7601,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5286 u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2022 71),(R Z5848 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2818 126),(R Z6830 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4484 u109 109),(R Z7741 u28 28),(R u74 Z473 74)⟩,⟨(R Z1497 u94 94),(R Z5509 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u12 Z2249 12),Z6208,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3118 u122 122),Z6978,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z720 7),Z4954,Z7841,(R u7 Z720 7)⟩,⟨Z1752,(R (R (R Z5628 u96 96) u109 109) u117 117),Z1752,Z1752⟩,⟨Z2458,Z6508,Z2458,Z2458⟩,⟨Z3452,Z7289,Z3452,Z3452⟩⟩,⟨⟨(R Z969 u87 87),(R Z5047 u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1870 u68 68),Z5732,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2632,(R (R Z6754 u28 28) u68 68),Z2632,Z2632⟩,⟨Z3719,Z7487,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z7521,(R u65 Z21 65)⟩,⟨Z1054,(R Z5231 u117 117),Z1054,Z1054⟩,⟨Z1928,(R Z5763 u109 109),Z1928,Z1928⟩,⟨Z2664,(R Z6782 u68 68),Z2664,Z2664⟩⟩,⟨⟨Z298,(R (R Z4242 u56 56) u120 120),Z7631,Z298⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5421,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R Z2081 u120 120),Z5942,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2947 57),(R Z6850 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R Z4578 u56 56) u120 120),(R Z7766 u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R Z5548 u56 56) u120 120),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6304,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u63 Z3230 63),Z7193,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z774,(R (R Z4982 u96 96) u107 107),Z774,Z774⟩,⟨Z1794,(R Z5663 u107 107),Z1794,Z1794⟩,⟨Z2500,Z6592,Z2500,Z2500⟩,⟨Z3589,Z7407,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3840,Z7562,(R u1 Z38 1)⟩,⟨Z1103,(R Z5250 u109 109),Z1103,Z1103⟩,⟨Z1965,(R (R Z5789 u107 107) u109 109),Z1965,Z1965⟩,⟨Z2706,(R Z6799 u68 68),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z337 7),Z4376,(R Z7693 u28 28),(R u7 Z337 7)⟩,⟨Z1377,(R Z5438 u96 96),Z1377,Z1377⟩,⟨(R Z2161 u10 10),(R Z6016 u68 68),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3018,(R Z6870 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4663 u56 56) u120 120),Z7795,(R Z649 u109 109)⟩,⟨(R u1 Z1678 1),(R Z5588 u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2354 62),Z6376,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3327,Z7241,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z830 1),(R Z5003 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1826,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1826,Z1826⟩,⟨(R u121 Z2547 121),Z6680,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,Z7442,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3878,Z7585,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),Z5272,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z5823 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2741 u61 61),(R Z6815 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4448 u96 96),Z7727,(R u1 Z404 1)⟩,⟨Z1455,(R (R (R Z5478 u56 56) u107 107) u120 120),Z1455,Z1455⟩,⟨Z2206,Z6084,Z2206,Z2206⟩,⟨(R (R Z3094 u28 28) u64 64),Z6920,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u74 Z685 74),Z4926,Z7822,(R u74 Z685 74)⟩,⟨Z1731,(R Z5612 u96 96),Z1731,Z1731⟩,⟨Z2401,(R Z6456 u28 28),Z2401,Z2401⟩,⟨Z3388,Z7265,Z3388,Z3388⟩⟩,⟨⟨(R u90 Z907 90),(R Z5029 u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1847,(R (R Z5714 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2605,(R Z6722 u68 68),Z2605,Z2605⟩,⟨Z3690,Z7465,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z247,(R Z4088 u107 107),Z7605,Z247⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z5290 u109 109),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2041,(R Z5858 u117 117),Z2041,Z2041⟩,⟨(R u63 Z2839 63),(R Z6834 u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4500 u117 117),(R Z7747 u28 28),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u62 Z1510 62),(R (R Z5513 u96 96) u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2253,Z6232,Z2253,Z2253⟩,⟨(R Z3123 u122 122),Z6990,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4962 u117 117),Z7846,(R u71 Z733 71)⟩,⟨Z1757,(R Z5633 u96 96),Z1757,Z1757⟩,⟨Z2472,Z6521,Z2472,Z2472⟩,⟨Z3500,Z7300,Z3500,Z3500⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z5054 u56 56) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1885,(R Z5739 u117 117),Z1885,Z1885⟩,⟨Z2643,(R Z6759 u68 68),Z2643,Z2643⟩,⟨Z3735,Z7495,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R Z7530 u28 28),(R u65 Z25 65)⟩,⟨(R Z1074 u117 117),(R Z5236 u96 96),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1942,Z5769,Z1942,Z1942⟩,⟨Z2669,(R Z6786 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z319 71),(R Z4318 u96 96),Z7641,(R u71 Z319 71)⟩,⟨(R Z1362 u28 28),Z5425,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2089 57),(R Z5968 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R Z6855 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,(R Z4598 u107 107),Z7772,Z599⟩,⟨Z1614,(R Z5559 u109 109),Z1614,Z1614⟩,⟨Z2297,Z6320,Z2297,Z2297⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7203,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z782,(R Z4986 u96 96),Z782,Z782⟩,⟨Z1814,Z5667,Z1814,Z1814⟩,⟨Z2504,Z6616,Z2504,Z2504⟩,⟨Z3610,(R Z7413 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R Z7568 u28 28),(R u1 Z45 1)⟩,⟨Z1109,Z5258,Z1109,Z1109⟩,⟨Z1972,(R (R Z5794 u107 107) u109 109),Z1972,Z1972⟩,⟨(R Z2716 u84 84),(R Z6803 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z341 7),Z4402,Z7698,(R u7 Z341 7)⟩,⟨Z1387,Z5443,Z1387,Z1387⟩,⟨(R u74 Z2166 74),Z6036,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u57 Z3022 57),(R Z6876 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z654,(R Z4696 u117 117),Z7800,Z654⟩,⟨(R u65 Z1695 65),(R (R Z5594 u96 96) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2362 62),Z6400,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3339,(R Z7248 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z847 65),Z5010,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,Z5691,Z1830,Z1830⟩,⟨Z2576,Z6692,Z2576,Z2576⟩,⟨Z3647,(R Z7446 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3882,(R Z7590 u28 28),(R u20 Z157 20)⟩,⟨(R u7 Z1146 7),(R (R Z5277 u107 107) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2777 62),(R (R Z6819 u28 28) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z4460 u56 56) u96 96) u120 120),(R Z7733 u28 28),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1464,(R (R (R Z5485 u56 56) u109 109) u120 120),Z1464,Z1464⟩,⟨Z2213,Z6176,Z2213,Z2213⟩,⟨Z3104,Z6950,Z3104,Z3104⟩⟩,⟨⟨(R Z702 u94 94),Z4930,Z7826,(R Z702 u94 94)⟩,⟨Z1739,(R (R (R Z5617 u96 96) u107 107) u109 109),Z1739,Z1739⟩,⟨(R u63 Z2413 63),Z6476,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3430,Z7270,Z3430,Z3430⟩⟩,⟨⟨(R Z913 u84 84),(R Z5034 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1855,(R Z5719 u107 107),Z1855,Z1855⟩,⟨(R Z2611 u122 122),(R Z6727 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3707,Z7470,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4112 u56 56) u120 120),Z7613,Z269⟩,⟨(R u57 Z1248 57),(R (R Z5295 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2055 u56 56),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6838 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z500 12),Z4514,(R Z7752 u28 28),(R u12 Z500 12)⟩,⟨Z1553,(R (R Z5517 u96 96) u117 117),Z1553,Z1553⟩,⟨(R u12 Z2257 12),Z6248,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u62 Z3192 62),(R Z6999 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4968,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1761,(R (R (R Z5644 u56 56) u96 96) u120 120),Z1761,Z1761⟩,⟨(R Z2480 u64 64),(R Z6533 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3515,Z7325,Z3515,Z3515⟩⟩,⟨⟨(R u20 Z983 20),(R Z5214 u109 109),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1895,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1895,Z1895⟩,⟨Z2649,(R Z6764 u68 68),Z2649,Z2649⟩,⟨Z3742,Z7499,Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3760,Z7511,(R u1 Z11 1)⟩,⟨Z1032,Z5224,Z1032,Z1032⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5755 u107 107),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2657,(R Z6770 u68 68),Z2657,Z2657⟩⟩,⟨⟨Z291,Z4208,Z7623,Z291⟩,⟨(R u121 Z1274 121),(R (R Z5304 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2069,Z5902,Z2069,Z2069⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z6843 u28 28) u68 68),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4544 u56 56) u120 120),(R Z7759 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨(R u63 Z1560 63),(R (R Z5529 u56 56) u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u12 Z2262 12),Z6268,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3198 126),Z7031,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4973,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,Z5653,Z1773,Z1773⟩,⟨Z2488,(R Z6560 u28 28),Z2488,Z2488⟩,⟨Z3531,(R Z7358 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,Z7539,(R u65 Z30 65)⟩,⟨Z1079,(R Z5241 u96 96),Z1079,Z1079⟩,⟨Z1954,(R (R Z5776 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2680,(R Z6791 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),(R Z4338 u109 109),Z7665,(R u71 Z327 71)⟩,⟨Z1369,(R Z5431 u96 96),Z1369,Z1369⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5988 u68 68),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u121 Z2961 121),(R Z6861 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,(R Z4630 u109 109),Z7780,Z621⟩,⟨Z1659,(R (R Z5569 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2313,Z6340,Z2313,Z2313⟩,⟨Z3318,Z7220,Z3318,Z3318⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4992,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1819,(R Z5673 u107 107),Z1819,Z1819⟩,⟨(R u57 Z2512 57),Z6640,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,(R Z7434 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3866,Z7577,(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1124 u94 94),(R Z5264 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1977,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1977,Z1977⟩,⟨Z2723,(R (R Z6808 u28 28) u68 68),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z363 71),Z4416,Z7707,(R u71 Z363 71)⟩,⟨Z1392,Z5466,Z1392,Z1392⟩,⟨(R u74 Z2177 74),Z6056,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z3034 57),(R Z6881 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z675 u10 10),(R Z4716 u117 117),Z7809,(R Z675 u10 10)⟩,⟨(R u65 Z1704 65),(R Z5601 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2370,Z6420,Z2370,Z2370⟩,⟨Z3376,(R Z7255 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5018 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1835,Z1835⟩,⟨Z2586,Z6712,Z2586,Z2586⟩,⟨Z3665,(R Z7452 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3966,(R Z7595 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1187 20),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u71 Z2018 71),(R Z5843 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2792 62),(R Z6827 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4472,(R Z7738 u28 28),(R u65 Z430 65)⟩,⟨Z1490,(R (R Z5500 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u12 Z2246 12),(R Z6196 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3115,Z6964,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z714 7),Z4935,Z7831,(R u7 Z714 7)⟩,⟨Z1746,(R (R Z5623 u96 96) u107 107),Z1746,Z1746⟩,⟨(R (R Z2452 u107 107) u127 127),Z6497,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3443,Z7284,Z3443,Z3443⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5040,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1867 u68 68),(R (R Z5728 u109 109) u117 117),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2623,(R Z6750 u68 68),Z2623,Z2623⟩,⟨Z3715,Z7483,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,Z7516,(R u1 Z18 1)⟩,⟨Z1046,Z5228,Z1046,Z1046⟩,⟨Z1925,(R Z5759 u107 107),Z1925,Z1925⟩,⟨Z2661,(R Z6777 u68 68),Z2661,Z2661⟩⟩,⟨⟨Z295,(R Z4220 u107 107),Z7628,Z295⟩,⟨(R u121 Z1280 121),(R Z5418 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,Z5926,Z2078,Z2078⟩,⟨(R u57 Z2940 57),(R (R Z6847 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4562,(R Z7763 u28 28),(R u12 Z553 12)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5539 u56 56) u120 120),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2282,Z6292,Z2282,Z2282⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7189,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u12 Z765 12),(R Z4979 u96 96),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1790,(R Z5659 u117 117),Z1790,Z1790⟩,⟨Z2497,Z6580,Z2497,Z2497⟩,⟨Z3574,Z7400,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,Z7557,(R u65 Z34 65)⟩,⟨Z1098,(R Z5245 u96 96),Z1098,Z1098⟩,⟨Z1961,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1961,Z1961⟩,⟨Z2694,(R (R Z6796 u28 28) u68 68),Z2694,Z2694⟩⟩,⟨⟨Z334,(R (R Z4358 u56 56) u120 120),(R Z7689 u28 28),Z334⟩,⟨Z1374,(R (R Z5435 u96 96) u109 109),Z1374,Z1374⟩,⟨Z2157,(R Z6004 u68 68),Z2157,Z2157⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6866 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z631,(R Z4644 u109 109),Z7792,Z631⟩,⟨(R u1 Z1672 1),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2320 u61 61),Z6360,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3324,Z7227,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z817 1),Z4996,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,(R Z5678 u107 107),Z1823,Z1823⟩,⟨(R u121 Z2535 121),Z6661,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,Z7439,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,Z7582,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5269 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z5818 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2735,(R Z6812 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4434 u96 96) u107 107),Z7715,(R u71 Z370 71)⟩,⟨Z1447,(R (R Z5473 u107 107) u109 109),Z1447,Z1447⟩,⟨Z2196,Z6072,Z2196,Z2196⟩,⟨Z3071,Z6906,Z3071,Z3071⟩⟩,⟨⟨Z680,Z4923,Z7817,Z680⟩,⟨Z1724,(R (R Z5609 u96 96) u109 109),Z1724,Z1724⟩,⟨(R u126 Z2391 126),Z6440,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,Z7261,Z3384,Z3384⟩⟩,⟨⟨(R u90 Z895 90),(R Z5024 u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1844,Z5710,Z1844,Z1844⟩,⟨Z2598,(R Z6719 u68 68),Z2598,Z2598⟩,⟨Z3671,Z7461,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4077,Z7602,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5287 u109 109),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u71 Z2023 71),(R (R Z5850 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6831 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4486,(R Z7743 u28 28),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1498 u94 94),(R Z5510 u96 96),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2250,Z6212,Z2250,Z2250⟩,⟨(R Z3119 u122 122),Z6980,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z722 7),Z4956,Z7843,(R u7 Z722 7)⟩,⟨Z1753,(R (R (R (R Z5629 u56 56) u96 96) u109 109) u120 120),Z1753,Z1753⟩,⟨Z2459,Z6509,Z2459,Z2459⟩,⟨Z3456,Z7290,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z5048 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1871,(R Z5734 u117 117),Z1871,Z1871⟩,⟨Z2634,(R Z6755 u68 68),Z2634,Z2634⟩,⟨Z3722,Z7490,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R Z7522 u28 28),(R u65 Z22 65)⟩,⟨(R Z1070 u87 87),(R (R Z5232 u56 56) u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1929,(R (R Z5764 u109 109) u117 117),Z1929,Z1929⟩,⟨Z2665,(R (R Z6783 u28 28) u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4244 u56 56) u120 120),Z7632,(R u7 Z305 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5422 u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2082 u120 120),Z5950,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6852 u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R Z4580 u56 56) u120 120),(R Z7767 u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5551 u107 107) u109 109),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6308,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u63 Z3231 63),Z7199,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z4983 u96 96) u109 109),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1797,(R Z5664 u109 109),Z1797,Z1797⟩,⟨Z2501,Z6596,Z2501,Z2501⟩,⟨Z3591,Z7408,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7563,(R u1 Z39 1)⟩,⟨Z1105,Z5251,Z1105,Z1105⟩,⟨Z1966,(R (R Z5790 u107 107) u109 109),Z1966,Z1966⟩,⟨(R Z2713 u120 120),(R Z6800 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4386 u107 107),(R Z7694 u28 28),(R u7 Z338 7)⟩,⟨Z1378,(R (R Z5439 u96 96) u117 117),Z1378,Z1378⟩,⟨(R Z2162 u10 10),(R Z6020 u68 68),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6872 u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4664 u56 56) u120 120),Z7796,(R Z650 u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z5589 u96 96) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2356 62),Z6380,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3328,Z7244,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z840 65),Z5006,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R Z5685 u109 109),Z1827,Z1827⟩,⟨(R u121 Z2548 121),Z6685,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,Z7443,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,Z7586,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5273 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R (R Z5824 u109 109) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2744 u61 61),(R Z6816 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4450 u96 96),Z7728,(R u1 Z405 1)⟩,⟨Z1458,(R Z5482 u109 109),Z1458,Z1458⟩,⟨Z2207,Z6092,Z2207,Z2207⟩,⟨(R (R Z3097 u28 28) u64 64),Z6935,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u74 Z689 74),Z4927,Z7823,(R u74 Z689 74)⟩,⟨Z1734,(R (R Z5613 u96 96) u117 117),Z1734,Z1734⟩,⟨Z2402,Z6460,Z2402,Z2402⟩,⟨Z3390,Z7267,Z3390,Z3390⟩⟩,⟨⟨(R u90 Z908 90),(R Z5030 u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1849,Z5715,Z1849,Z1849⟩,⟨(R Z2607 u122 122),(R Z6723 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3691,Z7466,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z265,(R Z4092 u109 109),Z7607,Z265⟩,⟨(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),Z5292,(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z2052,(R (R Z5860 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u63 Z2840 63),(R Z6835 u68 68),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4502 u56 56) u120 120),(R Z7749 u28 28),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u62 Z1515 62),(R Z5514 u96 96),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2254,Z6236,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6993 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4963 u56 56) u120 120),Z7849,(R u71 Z736 71)⟩,⟨Z1758,(R (R Z5634 u96 96) u117 117),Z1758,Z1758⟩,⟨(R Z2475 u64 64),Z6524,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3501,Z7320,Z3501,Z3501⟩⟩,⟨⟨(R u20 Z977 20),Z5208,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1888,(R (R Z5740 u56 56) u120 120),Z1888,Z1888⟩,⟨Z2645,(R Z6760 u68 68),Z2645,Z2645⟩,⟨Z3737,Z7496,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3801,Z7535,(R u65 Z26 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5237 u96 96),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1945,(R Z5770 u117 117),Z1945,Z1945⟩,⟨(R u20 Z2670 20),(R Z6787 u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4319 u96 96),(R Z7650 u28 28),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),Z5426,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2095 57),(R Z5972 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z6856 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z606,(R Z4602 u107 107),Z7773,Z606⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5561 u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2302,Z6324,Z2302,Z2302⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7204,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z788,(R (R Z4987 u96 96) u117 117),Z788,Z788⟩,⟨(R Z1815 u107 107),(R Z5668 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2505,Z6620,Z2505,Z2505⟩,⟨Z3611,Z7419,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3861,Z7569,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1114,(R Z5259 u107 107),Z1114,Z1114⟩,⟨Z1973,(R Z5796 u107 107),Z1973,Z1973⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6804 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4405 u117 117),Z7701,(R u7 Z342 7)⟩,⟨Z1388,(R Z5445 u107 107),Z1388,Z1388⟩,⟨(R u74 Z2169 74),Z6040,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6877 u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z655,(R (R Z4698 u56 56) u120 120),Z7801,Z655⟩,⟨(R u65 Z1698 65),(R (R (R Z5595 u56 56) u96 96) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2364 62),Z6404,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3341,(R Z7249 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z849 65),(R Z5012 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z5693,Z1831,Z1831⟩,⟨Z2579,Z6700,Z2579,Z2579⟩,⟨Z3651,(R Z7448 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3883,(R Z7591 u28 28),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u7 Z1148 7),(R Z5278 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2780 62),(R Z6820 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4461 u96 96),(R Z7734 u28 28),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1469 u61 61),(R (R Z5491 u56 56) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2242,Z6180,Z2242,Z2242⟩,⟨Z3105,Z6955,Z3105,Z3105⟩⟩,⟨⟨Z705,Z4931,Z7827,Z705⟩,⟨Z1740,(R (R Z5618 u96 96) u107 107),Z1740,Z1740⟩,⟨(R u63 Z2415 63),Z6484,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3434,Z7274,Z3434,Z3434⟩⟩,⟨⟨(R u20 Z926 20),Z5036,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1856,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1856,Z1856⟩,⟨(R Z2612 u122 122),(R Z6729 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3708,Z7471,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z270,Z4116,Z7614,Z270⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5296,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2057,(R Z5874 u68 68),Z2057,Z2057⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z6839 u28 28) u68 68),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4518 u107 107),(R Z7753 u28 28),(R u12 Z503 12)⟩,⟨Z1554,(R (R (R Z5518 u56 56) u96 96) u120 120),Z1554,Z1554⟩,⟨(R u12 Z2258 12),Z6252,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u62 Z3193 62),Z7005,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4969,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1762,(R Z5645 u96 96),Z1762,Z1762⟩,⟨Z2482,(R Z6536 u28 28),Z2482,Z2482⟩,⟨Z3517,Z7326,Z3517,Z3517⟩⟩,⟨⟨(R u20 Z986 20),(R Z5218 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1897,(R Z5748 u117 117),Z1897,Z1897⟩,⟨Z2651,(R Z6765 u68 68),Z2651,Z2651⟩,⟨Z3743,Z7500,Z3743,Z3743⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37584 ok37584)
