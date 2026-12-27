import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s17763 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 101165002031112) (lf 286739) (lf 286739)) (node (lf 65424633159703) (lf 7453367393773962166294) (lf 65424633159703) (lf 65424633159703)) (lf 14832804045) (lf 3391859)) (node (node (lf 1433735) (lf 972874282441244680) (lf 1433735) (lf 1433735)) (node (lf 127007486173379) (lf 7305703376888051138596) (lf 127007486173379) (lf 127007486173379)) (lf 13208400242012121219142) (lf 15436144742)) (node (node (lf 18143888236557) (lf 7231799293808627335180) (lf 18143888236557) (lf 18143888236557)) (node (lf 130305886822541) (lf 7674737344151785357360) (lf 130305886822541) (lf 130305886822541)) (lf 8121147495) (lf 704566)) (node (node (lf 2617548809) (lf 7305649324896429572116) (lf 2617548809) (lf 2617548809)) (lf 120960574849172) (lf 3359031) (lf 8265060189303468556360))) (node (node (node (lf 13221601413) (lf 936831191234035720) (lf 13221601413) (lf 13221601413)) (node (lf 12819218590) (lf 1071984264730230806) (lf 12819218590) (lf 12819218590)) (lf 53332690018385) (lf 3506557)) (node (node (lf 10805715085) (lf 999903577189629960) (lf 10805715085) (lf 10805715085)) (node (lf 48933703852041) (lf 1044953871812329508) (lf 48933703852041) (lf 48933703852041)) (lf 136355080077512) (lf 116557292945492)) (node (node (lf 990879889489035404) (lf 7453205258689818394636) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7449731143) (lf 972886383511928902) (lf 7449731143) (lf 7449731143)) (lf 136904835801273) (lf 14630469690)) (node (node (lf 26941055082509) (lf 8191210134026410508308) (lf 26941055082509) (lf 26941055082509)) (lf 5973401673) (lf 3195211) (lf 1008922871206690900))) (node (node (node (lf 1138699) (lf 936836688792256520) (lf 1138699) (lf 1138699)) (node (lf 55531042054213) (lf 6125057710773940551712) (lf 55531042054213) (lf 55531042054213)) (lf 123709890961617) (lf 11543863340)) (node (node (lf 116558702747780) (lf 972888576092618760) (lf 116558702747780) (lf 116558702747780)) (node (lf 58829174317131) (lf 7969849215037097885734) (lf 58829174317131) (lf 58829174317131)) (lf 7315497005) (lf 1116978477548388380)) (node (node (lf 14966579355) (lf 7969786150348663422988) (lf 14966579355) (lf 14966579355)) (node (lf 5436448785) (lf 7969876249829001691198) (lf 5436448785) (lf 5436448785)) (lf 17249018081) (lf 125358016593996)) (node (node (lf 1433647) (lf 7010483406417541988374) (lf 1433647) (lf 1433647)) (lf 136354006204616) (lf 3391835) (lf 118755108257800))) (node (node (node (lf 112710479093893) (lf 891803990382395400) (lf 112710479093893) (lf 112710479093893)) (node (lf 117111747289221) (lf 8191210140623480274976) (lf 117111747289221) (lf 117111747289221)) (lf 1876069) (lf 136348770959418)) (node (node (lf 2214764553) (lf 6124985642184786214924) (lf 2214764553) (lf 2214764553)) (node (lf 44535388872717) (lf 127555698245674) (lf 44535388872717) (lf 44535388872717)) (lf 131407076245678) (lf 109962706092076)) (node (node (lf 1351717) (lf 8781623033578455236620) (lf 1351717) (lf 1351717)) (node (lf 1744981) (lf 1044953873959813188) (lf 1744981) (lf 1744981)) (lf 3162383) (lf 16643981398)) (node (node (lf 12819226791) (lf 7674638250666331865110) (lf 12819226791) (lf 12819226791)) (lf 6241869909) (lf 3359079) (lf 765688905285599240)))) (node (node (node (node (lf 1597573) (lf 936830091722391560) (lf 1597573) (lf 1597573)) (node (lf 2031801) (lf 7674737329858134196246) (lf 2031801) (lf 2031801)) (lf 53332690034775) (lf 3424633)) (node (node (lf 1695919) (lf 107764488110088) (lf 1695919) (lf 1695919)) (node (lf 1035941177416278150) (lf 891813892295540772) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 128108608413863) (lf 16644104312)) (node (node (lf 51129505521685) (lf 8781325796003048243212) (lf 51129505521685) (lf 51129505521685)) (node (lf 8707854109071898132620) (lf 7969930285327948841008) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974935) (lf 15435874358)) (node (node (lf 58827831877675) (lf 7305658332095684329492) (lf 58827831877675) (lf 58827831877675)) (lf 48934106488855) (lf 3391803) (lf 1008916274136924232))) (node (node (node (lf 882795696851353733) (lf 720660604922314760) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 5033730115) (lf 7305676349792728727578) (lf 5033730115) (lf 5033730115)) (lf 12986944728738600517712) (lf 3441023)) (node (node (lf 14027071633) (lf 909834881834975240) (lf 14027071633) (lf 14027071633)) (node (lf 128106595147973) (lf 7305703377987562766374) (lf 128106595147973) (lf 128106595147973)) (lf 13355938164705535279146) (lf 125353386082390)) (node (node (lf 6375612447) (lf 7453232280287582666764) (lf 6375612447) (lf 6375612447)) (node (lf 16040730831) (lf 999910180299456586) (lf 16040730831) (lf 16040730831)) (lf 893021) (lf 868410)) (node (node (lf 130304007577771) (lf 7674728321559367811092) (lf 130304007577771) (lf 130304007577771)) (lf 6510288981) (lf 3490125) (lf 1035944469642133588))) (node (node (node (lf 614411) (lf 765702099425329160) (lf 614411) (lf 614411)) (node (lf 112713432342723) (lf 7453250305681208459296) (lf 112713432342723) (lf 112713432342723)) (lf 123709622460577) (lf 1008900883591462956)) (node (node (lf 5838725143) (lf 999913472794427400) (lf 5838725143) (lf 5838725143)) (node (lf 99740291233317385788735498) (lf 7674728331454972461094) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 130307430383788) (lf 10469687324)) (node (node (lf 1318945) (lf 7453340366678639755276) (lf 1318945) (lf 1318945)) (node (lf 1008921229322191048) (lf 7969930293024530235454) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3227907) (lf 14227783764)) (node (node (lf 3154468903) (lf 8191075027137100775446) (lf 3154468903) (lf 3154468903)) (lf 52232909840411) (lf 3318163) (lf 936836691275677728))) (node (node (node (lf 7526974222789667537028) (lf 127554489204744) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7822338331541218279556) (lf 7969876233336327274528) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 130307766132933) (lf 13690830859)) (node (node (lf 1261056276323024916) (lf 7010429357724455305228) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 121510062301387) (lf 855785096081817648) (lf 121510062301387) (lf 121510062301387)) (lf 202317522370640) (lf 119858310889516)) (node (node (lf 11611185285) (lf 7010438369321756573716) (lf 11611185285) (lf 11611185285)) (node (lf 102762974726248130400632900) (lf 1044949476047454278) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293455) (lf 136354072559706)) (node (node (lf 401453) (lf 855785094336987158) (lf 401453) (lf 401453)) (lf 6510321741) (lf 3359083) (lf 891789696731021320)))) (node (node (node (node (lf 2483101701) (lf 720658405899026440) (lf 2483101701) (lf 2483101701)) (node (lf 1414164371881811994) (lf 7674755344256643710998) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 105784551419033653416149022) (lf 3539321)) (node (node (lf 3288473613) (lf 118759604551688) (lf 3288473613) (lf 3288473613)) (node (lf 48933166964805) (lf 1071957877390688292) (lf 48933166964805) (lf 48933166964805)) (lf 130857387475110) (lf 954873077803057163)) (node (node (lf 121506572230805) (lf 6493947545257412608012) (lf 121506572230805) (lf 121506572230805)) (node (lf 5436465227) (lf 909831590682116158) (lf 5436465227) (lf 5436465227)) (lf 7986667575) (lf 1008918473160097846)) (node (node (lf 95669055742090) (lf 7674638249566820237332) (lf 95669055742090) (lf 95669055742090)) (lf 1777753) (lf 3547567) (lf 8486457149184428113996))) (node (node (node (lf 319495) (lf 909811792090447880) (lf 319495) (lf 319495)) (node (lf 6644359235) (lf 8781415875692177211418) (lf 6644359235) (lf 6644359235)) (lf 123710025212121) (lf 9060401163)) (node (node (lf 1812127763) (lf 127556502716424) (lf 1812127763) (lf 1812127763)) (node (lf 128107132035269) (lf 882806693175001126) (lf 128107132035269) (lf 128107132035269)) (lf 7315742821) (lf 1117012563684425818)) (node (node (lf 6375596055) (lf 7305676342096147333132) (lf 6375596055) (lf 6375596055)) (node (lf 14966972615) (lf 1071971072872398928) (lf 14966972615) (lf 14966972615)) (lf 2105581) (lf 13422477384)) (node (node (lf 130304007577765) (lf 1044943975133790228) (lf 130304007577765) (lf 130304007577765)) (lf 6510288969) (lf 3375445) (lf 136347495776342))) (node (node (node (lf 1663115) (lf 936838887815544840) (lf 1663115) (lf 1663115)) (node (lf 125907840311491) (lf 882806692772347936) (lf 125907840311491) (lf 125907840311491)) (lf 8302034753247350751392) (lf 442379)) (node (node (lf 1237126) (lf 127557845057544) (lf 1237126) (lf 1237126)) (node (lf 927853687049044106) (lf 8191246172719034187814) (lf 927853687049044106) (lf 927853687049044106)) (lf 7449960527) (lf 126454307012636)) (node (node (lf 123705863938193) (lf 7969885229540465754124) (lf 123705863938193) (lf 123705863938193)) (node (lf 1008921229322158224) (lf 7969885260326791331908) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3482023) (lf 126458065109076)) (node (node (lf 7449468967) (lf 828753600967917590) (lf 7449468967) (lf 7449468967)) (lf 122610245001371) (lf 3490145) (lf 999910175803162698))) (node (node (node (lf 1187979) (lf 909820588183601160) (lf 1187979) (lf 1187979)) (node (lf 8412670172896167501956) (lf 8191327234213792120864) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 129757943210180) (lf 704519)) (node (node (lf 85231410240267290920763402) (lf 7674512144379207122956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 130305886871749) (lf 999900284157935664) (lf 130305886871749) (lf 130305886871749)) (lf 974947) (lf 136350985551916)) (node (node (lf 125355869642884) (lf 6272586620770541846548) (lf 125355869642884) (lf 125355869642884)) (node (lf 102762974726248130400518164) (lf 8781623065464292442182) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3522841) (lf 136354475212896)) (node (node (lf 11879694480) (lf 999900282413105174) (lf 11879694480) (lf 11879694480)) (lf 6241755165) (lf 3506539) (lf 999876089398525960)))) (node (node (node (node (lf 4630618117) (lf 101165136265224) (lf 4630618117) (lf 4630618117)) (node (lf 1564735) (lf 8191327228716233981974) (lf 1564735) (lf 1564735)) (lf 1008928926708908190) (lf 3391869)) (node (node (lf 5435957257) (lf 882809985133166600) (lf 5435957257) (lf 5435957257)) (node (lf 48933166964745) (lf 7674728330355460833316) (lf 48933166964745) (lf 48933166964745)) (lf 136904835899593) (lf 112159246434380)) (node (node (lf 720662262378037388) (lf 7969687071156861091852) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5302214727) (lf 127556101013566) (lf 5302214727) (lf 5302214727)) (lf 206716307144792) (lf 13422362682)) (node (node (lf 26941055131685) (lf 936849887495585812) (lf 26941055131685) (lf 26941055131685)) (lf 5973401685) (lf 3211591) (lf 8486511192379956658252))) (node (node (node (lf 1630343) (lf 101165807435784) (lf 1630343) (lf 1630343)) (node (lf 111063963566275) (lf 972878684917268506) (lf 111063963566275) (lf 111063963566275)) (lf 123710025179297) (lf 1116978478823964700)) (node (node (lf 10537312389) (lf 999907975236206600) (lf 10537312389) (lf 10537312389)) (node (lf 1044949476249747652) (lf 972878685722574886) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 893005) (lf 94568469331996)) (node (node (lf 12819112095) (lf 8191120057635816423436) (lf 12819112095) (lf 12819112095)) (node (lf 53331750412365) (lf 127558248497246) (lf 53331750412365) (lf 53331750412365)) (lf 7449862207) (lf 136352864600136)) (node (node (lf 1062946280693907620) (lf 6272586621870053474326) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 136904298930389) (lf 3539285) (lf 1117019159479009382))) (node (node (node (lf 81000833945388945089052676) (lf 765703198936973320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125908377215173) (lf 999900283084193824) (lf 125908377215173) (lf 125908377215173)) (lf 9445746396616225063072) (lf 123154362794038)) (node (node (lf 5972877333) (lf 5534689831825006821388) (lf 5972877333) (lf 5972877333)) (node (lf 1679437) (lf 1044953871946547238) (lf 1679437) (lf 1679437)) (lf 16040902862) (lf 9150593952646429409308)) (node (node (lf 123156108132496) (lf 7969903243938975268876) (lf 123156108132496) (lf 123156108132496)) (node (lf 5704933395) (lf 7969930296323065118788) (lf 5704933395) (lf 5704933395)) (lf 3195149) (lf 15033172054)) (node (node (lf 16040468655) (lf 8191102048734865047574) (lf 16040468655) (lf 16040468655)) (lf 120960977551514) (lf 3424613) (lf 666609712007053320))) (node (node (node (lf 1695889) (lf 882802288551657480) (lf 1695889) (lf 1695889)) (node (lf 98531217785703672605851654) (lf 7969741127546529169444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1062977070777794724) (lf 15033491552)) (node (node (lf 119857237680266) (lf 8781316788803793485836) (lf 119857237680266) (lf 119857237680266)) (node (lf 121510062301381) (lf 1044939578966261808) (lf 121510062301381) (lf 121510062301381)) (lf 991349) (lf 475190)) (node (node (lf 11678310534) (lf 7969714097152671875092) (lf 11678310534) (lf 11678310534)) (node (lf 121510330671253) (lf 1044953874765119568) (lf 121510330671253) (lf 121510330671253)) (lf 3195179) (lf 15435907174)) (node (node (lf 1351829) (lf 7969849206241004863510) (lf 1351829) (lf 1351829)) (lf 14832853149) (lf 3441009) (lf 720657306387382280))))) (node (node (node (node (node (lf 548883) (lf 855765297221763080) (lf 548883) (lf 548883)) (node (lf 1396180759832092710) (lf 7674728322658879438870) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 14832803997) (lf 3252619)) (node (node (lf 1695879) (lf 999895880608120840) (lf 1695879) (lf 1695879)) (node (lf 927851487757353094) (lf 7969786163542802956324) (lf 927851487757353094) (lf 927851487757353094)) (lf 13208400242012121219110) (lf 15435874315)) (node (node (lf 15944730714125) (lf 7305586270103599759372) (lf 15944730714125) (lf 15944730714125)) (node (lf 8707854109071898132676) (lf 7969885249331675054128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8121147479) (lf 14630469686)) (node (node (lf 3288653833) (lf 7674584206371291693076) (lf 3288653833) (lf 3288653833)) (lf 990910679573102740) (lf 3424567) (lf 954873077937373256))) (node (node (node (lf 11074183301) (lf 972859988789870600) (lf 11074183301) (lf 11074183301)) (node (lf 12819218590) (lf 828753601236353050) (lf 12819218590) (lf 12819218590)) (lf 53332690018337) (lf 3359103)) (node (node (lf 11879456909) (lf 127556100014088) (lf 11879456909) (lf 11879456909)) (node (lf 12101460473106039078920) (lf 1071984265669754916) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 61030076604459) (lf 1008922873824018516)) (node (node (lf 1302559) (lf 7453223273088327909388) (lf 1302559) (lf 1302559)) (node (lf 14027448523) (lf 999907981276201030) (lf 14027448523) (lf 14027448523)) (lf 140754200363224) (lf 15033172026)) (node (node (lf 90673421238059478307651620) (lf 1044939577087213588) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8120901719) (lf 3244363) (lf 8412724220483030745172))) (node (node (node (lf 106507) (lf 972865486348091400) (lf 106507) (lf 106507)) (node (lf 55531042086981) (lf 6493992592248802672672) (lf 55531042086981) (lf 55531042086981)) (lf 123709890961569) (lf 918828891043889196)) (node (node (lf 3691175955) (lf 999910174259494920) (lf 3691175955) (lf 3691175955)) (node (lf 58829979623499) (lf 1044939578295173158) (lf 58829979623499) (lf 58829979623499)) (lf 15906676941) (lf 109961632350236)) (node (node (lf 12819095703) (lf 972878683977744396) (lf 12819095703) (lf 12819095703)) (node (lf 6510223433) (lf 7674737351848366751806) (lf 6510223433) (lf 6510223433)) (lf 17249009888) (lf 126457528238156)) (node (node (lf 3288719403) (lf 7231844335302459260950) (lf 3288719403) (lf 3288719403)) (lf 136354476007624) (lf 3473755) (lf 15570214920))) (node (node (node (lf 112711552835717) (lf 936839987327189000) (lf 112711552835717) (lf 112711552835717)) (node (lf 125907840311429) (lf 1044939577892519968) (lf 125907840311429) (lf 125907840311429)) (lf 13134604257418382426180) (lf 13422878792)) (node (node (lf 5972959253) (lf 6272559594774731063308) (lf 5972959253) (lf 5972959253)) (node (lf 100344827939109294114947084) (lf 7969876238833885413418) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449976913) (lf 112161729380396)) (node (node (lf 6778298403) (lf 8781650055176219508748) (lf 6778298403) (lf 6778298403)) (node (lf 48933972369477) (lf 7969903275824812474438) (lf 48933972369477) (lf 48933972369477)) (lf 3211535) (lf 123159932829786)) (node (node (lf 16040452263) (lf 7969786155846221561878) (lf 16040452263) (lf 16040452263)) (lf 6241869901) (lf 3408231) (lf 792710503452475400)))) (node (node (node (node (lf 1597575) (lf 972858889278226440) (lf 1597575) (lf 1597575)) (node (lf 34638710399019) (lf 7969885235038023893014) (lf 34638710399019) (lf 34638710399019)) (lf 6510338139) (lf 3449251)) (node (node (lf 7600842271574581133446) (lf 108863999754248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1035941177349128326) (lf 936849888569327652) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 130857454854342) (lf 16643981323)) (node (node (lf 88521223397525) (lf 6051225687487578062860) (lf 88521223397525) (lf 88521223397525)) (node (lf 8707854107422429315212) (lf 8191327243009885143088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974903) (lf 868406)) (node (node (lf 90068884478223274941366282) (lf 7674593213570546450452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 52232641372183) (lf 3473723) (lf 8265123239698251857992))) (node (node (node (lf 1105927) (lf 765696601867108360) (lf 1105927) (lf 1105927)) (node (lf 5570601027) (lf 7453250302382673575962) (lf 5570601027) (lf 5570601027)) (lf 12986944728738600517664) (lf 3473791)) (node (node (lf 14027202705) (lf 936856480001851400) (lf 14027202705) (lf 14027202705)) (node (lf 119311039013063) (lf 7969786164642314584102) (lf 119311039013063) (lf 119311039013063)) (lf 13355929156955920744490) (lf 125351037157387)) (node (node (lf 2080595991) (lf 7969741114352389636108) (lf 2080595991) (lf 2080595991)) (node (lf 13893198023) (lf 972891881070067792) (lf 13893198023) (lf 13893198023)) (lf 892989) (lf 16643981370)) (node (node (lf 130303739125925) (lf 7969876226739257507860) (lf 130303739125925) (lf 130303739125925)) (lf 66526426865737) (lf 3178833) (lf 1117012562409111638))) (node (node (node (lf 1155211) (lf 101166075904008) (lf 1155211) (lf 1155211)) (node (lf 117111478853827) (lf 828759099197227040) (lf 117111478853827) (lf 117111478853827)) (lf 141302345441441) (lf 1026915282100977708)) (node (node (lf 5838921751) (lf 127557308121096) (lf 5838921751) (lf 5838921751)) (node (lf 113813212455107) (lf 7969876236634862157862) (lf 113813212455107) (lf 113813212455107)) (lf 1957999) (lf 119857237147676)) (node (node (lf 6509830173) (lf 7453367388276404027404) (lf 6509830173) (lf 6509830173)) (node (lf 8265082710607389065360) (lf 8191327250706466537534) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3326211) (lf 119860995244116)) (node (node (lf 4228243499) (lf 1044923084546768918) (lf 4228243499) (lf 4228243499)) (lf 12765570287955625001034) (lf 3375457) (lf 999887086058979360))) (node (node (node (lf 7527046280383705464964) (lf 792726996127137800) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8412634141899923931268) (lf 8191237162221244547104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307766132901) (lf 14228185172)) (node (node (lf 1261056275651919880) (lf 7231790286609372577804) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 130306155323595) (lf 891813893100847152) (lf 130306155323595) (lf 130306155323595)) (lf 202317522370608) (lf 123156845821996)) (node (node (lf 15369347237) (lf 7674521155976508391444) (lf 15369347237) (lf 15369347237)) (node (lf 102762974726248130400632852) (lf 8781587036667273412678) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326223) (lf 125359358771296)) (node (node (lf 97318457409680) (lf 891813891356016662) (lf 97318457409680) (lf 97318457409680)) (lf 6510321693) (lf 3391851) (lf 909804095508938760)))) (node (node (node (node (lf 4630585349) (lf 738672804676943880) (lf 4630585349) (lf 4630585349)) (node (lf 4094124077) (lf 7969930271034297679894) (lf 4094124077) (lf 4094124077)) (lf 123710025195679) (lf 3187075)) (node (node (lf 5435957261) (lf 122058139484168) (lf 5435957261) (lf 5435957261)) (node (lf 40136939708425) (lf 7969849213937586257956) (lf 40136939708425) (lf 40136939708425)) (lf 136904835916005) (lf 109960223178824)) (node (node (lf 88521223348365) (lf 7010456379322219577356) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436465223) (lf 936853188446388286) (lf 5436465223) (lf 5436465223)) (lf 2039929) (lf 1008922871206674486)) (node (node (lf 11544125578) (lf 1044931880505704468) (lf 11544125578) (lf 11544125578)) (lf 53332287348821) (lf 3178821) (lf 954875278302806092))) (node (node (node (lf 581639) (lf 738678302235164680) (lf 581639) (lf 581639)) (node (lf 13356277955) (lf 855785094605422618) (lf 13356277955) (lf 13356277955)) (lf 123710025212113) (lf 10469212171)) (node (node (lf 5570224147) (lf 909835981346619400) (lf 5570224147) (lf 5570224147)) (node (lf 128107668906181) (lf 891813892429758502) (lf 128107668906181) (lf 128107668906181)) (lf 7315742797) (lf 1035951068658057312)) (node (node (lf 6375858207) (lf 7453250294686092181516) (lf 6375858207) (lf 6375858207)) (node (lf 16040714439) (lf 999917876880851032) (lf 16040714439) (lf 16040714439)) (lf 2105565) (lf 125357748158536)) (node (node (lf 130304007577741) (lf 7674755343157132083220) (lf 130304007577741) (lf 130304007577741)) (lf 8120967257) (lf 3391829) (lf 9150593986731289870426))) (node (node (node (lf 1155085) (lf 972867685371379720) (lf 1155085) (lf 1155085)) (node (lf 125908377182403) (lf 891813892027105312) (lf 125908377182403) (lf 125908377182403)) (lf 9445746397716005191840) (lf 1138742)) (node (node (lf 10604437638) (lf 1071975465952673800) (lf 10604437638) (lf 10604437638)) (node (lf 981897982156300426) (lf 1044943976341749798) (lf 981897982156300426) (lf 981897982156300426)) (lf 7449960495) (lf 136349911810076)) (node (node (lf 88521290514576) (lf 8191246158425383026700) (lf 88521290514576) (lf 88521290514576)) (node (lf 1008921229187940496) (lf 8191246189211708604484) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3514795) (lf 14227947604)) (node (node (lf 11879702699) (lf 7305658333195195957270) (lf 11879702699) (lf 11879702699)) (lf 122060556427466) (lf 3514795) (lf 999913474338046032))) (node (node (node (lf 1187975) (lf 999892582073188360) (lf 1187975) (lf 1187975)) (node (lf 1630279) (lf 1044957170078826528) (lf 1630279) (lf 1630279)) (lf 129757943210148) (lf 1106006)) (node (node (lf 120407194837147) (lf 7969660049559096819724) (lf 120407194837147) (lf 120407194837147)) (node (lf 112713566560397) (lf 127555698294832) (lf 112713566560397) (lf 112713566560397)) (lf 974931) (lf 9150503889449974857772)) (node (node (lf 1368103) (lf 7453178241490100633620) (lf 1368103) (lf 1368103)) (node (lf 121510599237829) (lf 1044957172628963398) (lf 121510599237829) (lf 121510599237829)) (lf 3195163) (lf 126459138850916)) (node (node (lf 11879678096) (lf 127555698081814) (lf 11879678096) (lf 11879678096)) (lf 15101305051) (lf 3285391) (lf 127552744161288)))) (node (node (node (node (lf 4630814725) (lf 855766396733407240) (lf 4630814725) (lf 4630814725)) (node (lf 4228341815) (lf 1044953870872805398) (lf 4228341815) (lf 4228341815)) (lf 123160269275294) (lf 3416479)) (node (node (lf 3288604689) (lf 891817184522125320) (lf 3288604689) (lf 3288604689)) (node (lf 48933703852101) (lf 7674737337554715590692) (lf 48933703852101) (lf 48933703852101)) (lf 136355080093924) (lf 112155958018059)) (node (node (lf 990879889489084564) (lf 8191048000041778364428) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6375989323) (lf 1071961177267748926) (lf 6375989323) (lf 6375989323)) (lf 141303956185305) (lf 13690830906)) (node (node (lf 26941055131661) (lf 972878684514615316) (lf 26941055131661) (lf 26941055131661)) (lf 53332287348809) (lf 3227975) (lf 1008918473831350348))) (node (node (node (lf 73733) (lf 855771894291628040) (lf 73733) (lf 73733)) (node (lf 1613893) (lf 127555698114586) (lf 1613893) (lf 1613893)) (lf 141302345490641) (lf 94567328596012)) (node (node (lf 117108525670533) (lf 127556636950536) (lf 117108525670533) (lf 117108525670533)) (node (lf 1044953874766045382) (lf 999900283486847014) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 892973) (lf 9150359765465805717532)) (node (node (lf 14966595743) (lf 7231916387398939181068) (lf 14966595743) (lf 14966595743)) (node (lf 53331750395977) (lf 1071978769453793374) (lf 53331750395977) (lf 53331750395977)) (lf 210014640652382) (lf 116561923440716)) (node (node (lf 1062946280693907596) (lf 6125039690877872898070) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 136903762026697) (lf 3359063) (lf 82471224000520))) (node (node (node (lf 81000834017446539126980612) (lf 792724797103849480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 117111478853765) (lf 127555698163744) (lf 117111478853765) (lf 117111478853765)) (lf 6913040483) (lf 475147)) (node (node (lf 2214780937) (lf 5682263784414951669772) (lf 2214780937) (lf 2214780937)) (node (lf 44535388921925) (lf 1071984265803972646) (lf 44535388921925) (lf 44535388921925)) (lf 16040902830) (lf 11543167020)) (node (node (lf 123156108116112) (lf 8191264172823892541452) (lf 123156108116112) (lf 123156108116112)) (node (lf 6107619411) (lf 8191291225207982391364) (lf 6107619411) (lf 6107619411)) (lf 3244301) (lf 15301640278)) (node (node (lf 11745452199) (lf 1044926383081701398) (lf 11745452199) (lf 11745452199)) (lf 122060489179290) (lf 3457381) (lf 675616911396012040))) (node (node (node (lf 1302667) (lf 891809487940616200) (lf 1302667) (lf 1302667)) (node (lf 98531217821735768226848774) (lf 1044926384021225508) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1892455) (lf 15033171979)) (node (node (lf 119857371897994) (lf 5682272791614206427148) (lf 119857371897994) (lf 119857371897994)) (node (lf 130306155323589) (lf 8781505959779352690736) (lf 130306155323589) (lf 130306155323589)) (lf 958565) (lf 13422362678)) (node (node (lf 15436406918) (lf 1044923084412551188) (lf 15436406918) (lf 15436406918)) (node (lf 120960776315076) (lf 1071984269159415896) (lf 120960776315076) (lf 120960776315076)) (lf 3309867) (lf 136354877866086)) (node (node (lf 12416491669) (lf 8191210135125922136086) (lf 12416491669) (lf 12416491669)) (lf 15101305045) (lf 3457393) (lf 738671705165299720))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 882786895388639240) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1396180759832092694) (lf 7969876227838769135638) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 14832738461) (lf 3375481)) (node (node (lf 1433759) (lf 127555160375304) (lf 1433759) (lf 1433759)) (node (lf 8486430125394151096454) (lf 1044931881579446308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407277777095) (lf 1106026)) (node (node (lf 18143888187405) (lf 7453160222693544607756) (lf 18143888187405) (lf 18143888187405)) (node (lf 8117504253868195217548) (lf 8191246178216592326704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121147447) (lf 15033172022)) (node (node (lf 3288637449) (lf 6494001592850987663380) (lf 3288637449) (lf 3288637449)) (lf 52232775721031) (lf 3522871) (lf 8265096218100487585864))) (node (node (node (lf 13221666949) (lf 999881586956746760) (lf 13221666949) (lf 13221666949)) (node (lf 12819218590) (lf 828755800259641370) (lf 12819218590) (lf 12819218590)) (lf 53332689952801) (lf 3383707)) (node (node (lf 14026940557) (lf 1071961172301299720) (lf 14026940557) (lf 14026940557)) (node (lf 114912455614661) (lf 828755801064947750) (lf 114912455614661) (lf 114912455614661)) (lf 13355938164705535475786) (lf 119855827861590)) (node (node (lf 2214846487) (lf 7969732107153134878732) (lf 2214846487) (lf 2214846487)) (node (lf 14027448519) (lf 127556637884486) (lf 14027448519) (lf 14027448519)) (lf 140754200363192) (lf 15301640250)) (node (node (lf 90673421238059478307651596) (lf 7305793440084505690132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 53332287332425) (lf 3342667) (lf 8486511196778003169364))) (node (node (node (lf 221195) (lf 999887084514967560) (lf 221195) (lf 221195)) (node (lf 97926090784102505085681668) (lf 6494001599448057430048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 123709890896033) (lf 954857688062918700)) (node (node (lf 5838659603) (lf 127556905418760) (lf 5838659603) (lf 5838659603)) (node (lf 99739700883462732043010058) (lf 8781505954281794551846) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906676909) (lf 112160655638556)) (node (node (lf 14966579351) (lf 127555697999884) (lf 14966579351) (lf 14966579351)) (node (lf 101553310987325458780586000) (lf 7969885257028256448574) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162371) (lf 13691076684)) (node (node (lf 3288719399) (lf 7305631311597431685142) (lf 3288719399) (lf 3288719399)) (lf 1117015867454554312) (lf 3490139) (lf 936830094205911060))) (node (node (node (lf 112711552966797) (lf 972868784883023880) (lf 112711552966797) (lf 112711552966797)) (node (lf 125908377182341) (lf 7305793446681575456800) (lf 125908377182341) (lf 125908377182341)) (lf 13134604257418382426148) (lf 13422362635)) (node (node (lf 5972860937) (lf 6493920523659648335884) (lf 5972860937) (lf 5972860937)) (node (lf 100344827939107644646129676) (lf 7969885246033140170794) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7449747505) (lf 116559775957036)) (node (node (lf 6778363941) (lf 5903633724897170210836) (lf 6778363941) (lf 6778363941)) (node (lf 51132995625029) (lf 7969930297422576746566) (lf 51132995625029) (lf 51132995625029)) (lf 3244303) (lf 125358956118106)) (node (node (lf 8781505959783715651750) (lf 8191147084731138834454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241869853) (lf 3424615) (lf 101164465094664)))) (node (node (node (node (lf 106661890015364) (lf 999880487445102600) (lf 106661890015364) (lf 106661890015364)) (node (lf 34638576050203) (lf 8191246163922941165590) (lf 34638576050203) (lf 34638576050203)) (lf 6510338135) (lf 3473785)) (node (node (lf 1140957193) (lf 111063023042568) (lf 1140957193) (lf 1140957193)) (node (lf 1646665) (lf 972878685588357156) (lf 1646665) (lf 1646665)) (lf 130857454854310) (lf 16644137080)) (node (node (lf 88521223397517) (lf 6125012663782550487052) (lf 88521223397517) (lf 88521223397517)) (node (lf 8707854109071898083468) (lf 882809992917844030) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986798679) (lf 16643981366)) (node (node (lf 90068884532267569981440010) (lf 1044926382947483668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 103367511432038939215151174) (lf 3522875) (lf 1035937872572366920))) (node (node (node (lf 73735) (lf 101165404733448) (lf 73735) (lf 73735)) (node (lf 5033746499) (lf 7674611231267590848538) (lf 5033746499) (lf 5033746499)) (lf 12986944728738600452128) (lf 3506559)) (node (node (lf 1543675923) (lf 972885277557686280) (lf 1543675923) (lf 1543675923)) (node (lf 128107132035271) (lf 1044931881713664038) (lf 128107132035271) (lf 128107132035271)) (lf 1941613) (lf 7114244107)) (node (node (lf 4228112411) (lf 8191102043237306908684) (lf 4228112411) (lf 4228112411)) (node (lf 14966972619) (lf 999913478834339920) (lf 14966972619) (lf 14966972619)) (lf 761917) (lf 112163608428616)) (node (node (lf 130303739125901) (lf 7674737328758622568468) (lf 130303739125901) (lf 130303739125901)) (lf 5973385289) (lf 3211601) (lf 1117015860944044118))) (node (node (node (lf 1269899) (lf 882795691481792520) (lf 1269899) (lf 1269899)) (node (lf 125907571876035) (lf 8191147090228696973344) (lf 125907571876035) (lf 125907571876035)) (lf 141302345375905) (lf 1116987274916986924)) (node (node (lf 84023517546408279781031942) (lf 1071971067906097160) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 120410282221763) (lf 7674737338654227218470) (lf 120410282221763) (lf 120410282221763)) (lf 7449960551) (lf 123155772080156)) (node (node (lf 6509830161) (lf 7969876222341210996748) (lf 6509830161) (lf 6509830161)) (node (lf 941365585509941392) (lf 8781623061066245931070) (lf 941365585509941392) (lf 941365585509941392)) (lf 3350935) (lf 123159530176596)) (node (node (lf 7449468971) (lf 7674584207470803320854) (lf 7449468971) (lf 7449468971)) (lf 12765570287955625000986) (lf 3408225) (lf 118759604789336))) (node (node (node (lf 7527046286980976582794) (lf 882798990016725000) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8412670170696942895236) (lf 8191246169420499304480) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108474179749) (lf 14227767307)) (node (node (lf 1261056276323024904) (lf 7305577262904345001996) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 114912724082829) (lf 936849889374634032) (lf 114912724082829) (lf 114912724082829)) (lf 1657385143260282928) (lf 125355869110316)) (node (node (lf 125905692565637) (lf 7969669061156398088212) (lf 125905692565637) (lf 125905692565637)) (node (lf 102762974708232082422267924) (lf 8191327255104513048646) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3227927) (lf 126458870415456)) (node (node (lf 11879694508) (lf 936849887629803542) (lf 11879694508) (lf 11879694508)) (lf 6241820749) (lf 3441003) (lf 936825693675814920)))) (node (node (node (node (lf 1409392645) (lf 747680004065902600) (lf 1409392645) (lf 1409392645)) (node (lf 4094124061) (lf 8191291199919214952470) (lf 4094124061) (lf 4094124061)) (lf 123160269373646) (lf 3219847)) (node (node (lf 2214731785) (lf 15570763784) (lf 2214731785) (lf 2214731785)) (node (lf 48933703852103) (lf 1044939578160955428) (lf 48933703852103) (lf 48933703852103)) (lf 128108608659657) (lf 1008916276754251848)) (node (node (lf 121506840682645) (lf 7231817308207136849932) (lf 121506840682645) (lf 121506840682645)) (node (lf 6376005711) (lf 972881985465417790) (lf 6376005711) (lf 6376005711)) (lf 1693419988264583256) (lf 1035944469373550646)) (node (node (lf 11678343306) (lf 855785094202769428) (lf 11678343306) (lf 11678343306)) (lf 48934106603593) (lf 3227973) (lf 9150539935839179931724))) (node (node (node (lf 1237127) (lf 747685501624123400) (lf 1237127) (lf 1237127)) (node (lf 13624713411) (lf 909828290133966874) (lf 13624713411) (lf 13624713411)) (lf 123710025179345) (lf 10470121500)) (node (node (lf 1220629) (lf 936857579513495560) (lf 1220629) (lf 1220629)) (node (lf 128107668971721) (lf 909828290939273254) (lf 128107668971721) (lf 128107668971721)) (lf 7315742765) (lf 1117015861950873696)) (node (node (lf 10805829787) (lf 7674611223571009454092) (lf 10805829787) (lf 10805829787)) (node (lf 16040845519) (lf 127557845844056) (lf 16040845519) (lf 16040845519)) (lf 1941725) (lf 126457259802696)) (node (node (lf 130303739076749) (lf 1044949472692011028) (lf 130303739076749) (lf 130303739076749)) (lf 8120901705) (lf 3424597) (lf 1117015860944126048))) (node (node (node (lf 42334217805837) (lf 999889283538255880) (lf 42334217805837) (lf 42334217805837)) (node (lf 117111747322053) (lf 936849888300892192) (lf 117111747322053) (lf 117111747322053)) (lf 9445746397716005126304) (lf 109960223064118)) (node (node (lf 2214780949) (lf 127558247759880) (lf 2214780949) (lf 2214780949)) (node (lf 981896882577490058) (lf 7969930279830390702118) (lf 981896882577490058) (lf 981896882577490058)) (lf 909415) (lf 9150503880653881835548)) (node (node (lf 1008894837821505680) (lf 8781541968785162420236) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5839167571) (lf 1044943978355015748) (lf 5839167571) (lf 5839167571)) (lf 3547567) (lf 136353669906516)) (node (node (lf 11879702695) (lf 7674593214670058078230) (lf 11879702695) (lf 11879702695)) (lf 122060556427418) (lf 3375461) (lf 1071971068376105040))) (node (node (node (lf 1302673) (lf 127554757672968) (lf 1302673) (lf 1302673)) (node (lf 56630687899719) (lf 828753601907441700) (lf 56630687899719) (lf 56630687899719)) (lf 127558718357668) (lf 704523)) (node (node (lf 86871888846986) (lf 8191020978444014092300) (lf 86871888846986) (lf 86871888846986)) (node (lf 121509793849485) (lf 1071957878195994672) (lf 121509793849485) (lf 121509793849485)) (lf 811091) (lf 1026915280154820652)) (node (node (lf 6912663591) (lf 828750302298767380) (lf 6912663591) (lf 6912663591)) (node (lf 121510599237781) (lf 1071984267951456326) (lf 121510599237781) (lf 121510599237781)) (lf 3277083) (lf 15301689444)) (node (node (lf 1515685) (lf 1071957876451164182) (lf 1515685) (lf 1515685)) (lf 14832853205) (lf 3375473) (lf 675621309442588680)))) (node (node (node (node (lf 10000375941) (lf 882787994900283400) (lf 10000375941) (lf 10000375941)) (node (lf 1564846) (lf 8781623039076013375510) (lf 1564846) (lf 1564846)) (lf 122610177917086) (lf 3441021)) (node (node (lf 5436088337) (lf 936853181466918920) (lf 5436088337) (lf 5436088337)) (node (lf 44535120437257) (lf 7969885242734605287460) (lf 44535120437257) (lf 44535120437257)) (lf 128108541542600) (lf 1008918475777507404)) (node (node (lf 990879889489084556) (lf 8781343810401557757964) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7449731147) (lf 936856486981271620) (lf 7449731147) (lf 7449731147)) (lf 141303956185273) (lf 14227767354)) (node (node (lf 24741897609229) (lf 127555698065428) (lf 24741897609229) (lf 24741897609229)) (lf 66526963769431) (lf 3342663) (lf 9150593979034708475980))) (node (node (node (lf 4899086345) (lf 882793492458504200) (lf 4899086345) (lf 4899086345)) (node (lf 46734412161093) (lf 7674737332057157451802) (lf 46734412161093) (lf 46734412161093)) (lf 123710025113761) (lf 11543830572)) (node (node (lf 14295474325) (lf 1071965570347876360) (lf 14295474325) (lf 14295474325)) (node (lf 1044953874766045380) (lf 127555698212902) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 7315693645) (lf 10469425180)) (node (node (lf 10671579287) (lf 7305703363693911605260) (lf 10671579287) (lf 10671579287)) (node (lf 5436448841) (lf 130857454469230) (lf 5436448841) (lf 5436448841)) (lf 210014640652350) (lf 13690912844)) (node (node (lf 1062944631225090188) (lf 6493974572352735019030) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 136904298930377) (lf 3490135) (lf 12348989448))) (node (node (node (lf 95118293082253) (lf 101166210138120) (lf 95118293082253) (lf 95118293082253)) (node (lf 125907571875973) (lf 1071957877122252832) (lf 125907571875973) (lf 125907571875973)) (lf 7181475939) (lf 112159514787898)) (node (node (lf 5972959255) (lf 5903624713299868942348) (lf 5972959255) (lf 5972959255)) (node (lf 44535388921869) (lf 7969786166841337839658) (lf 44535388921869) (lf 44535388921869)) (lf 16040706222) (lf 11543199788)) (node (node (lf 2617548835) (lf 1044946173620207628) (lf 2617548835) (lf 2617548835)) (node (lf 5839151171) (lf 1044949475913236548) (lf 5839151171) (lf 5839151171)) (lf 3260685) (lf 15435874390)) (node (node (lf 12819226795) (lf 828759098526138390) (lf 12819226795) (lf 12819226795)) (lf 1810525) (lf 3506533) (lf 693631310173929480))) (node (node (node (lf 1695883) (lf 909823886718533640) (lf 1695883) (lf 1695883)) (node (lf 98531217821735768159698950) (lf 7969759141945038684196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61029808365607) (lf 15301927012)) (node (node (lf 1286173) (lf 6124994649384040972300) (lf 1286173) (lf 1286173)) (node (lf 114912724033677) (lf 7305793455477668479024) (lf 114912724033677) (lf 114912724033677)) (lf 958549) (lf 13690830902)) (node (node (lf 126455515504774) (lf 6125057704176870785044) (lf 126455515504774) (lf 126455515504774)) (lf 120960776315028) (lf 3375405) (lf 16643981418)) (node (node (lf 12349374612) (lf 1044939577221431318) (lf 12349374612) (lf 12349374612)) (lf 15101305037) (lf 3482023) (lf 747678904554258440))))) (node (node (node (node (node (lf 1106053) (lf 891794094777597960) (lf 1106053) (lf 1106053)) (node (lf 1396180759362191382) (lf 8191237156723686408214) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 1826911) (lf 3408249)) (node (node (lf 1695903) (lf 104465953177608) (lf 1695903) (lf 1695903)) (node (lf 1035937878814244998) (lf 855785095276511268) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 131407277777063) (lf 868363)) (node (node (lf 33537319477269) (lf 7674521151578461880332) (lf 33537319477269) (lf 33537319477269)) (node (lf 8707800064226900869260) (lf 1044943977012838448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974951) (lf 15301640246)) (node (node (lf 1400875) (lf 828753600833699860) (lf 1400875) (lf 1400875)) (lf 52232775720983) (lf 3359035) (lf 981894675970048072))) (node (node (node (lf 13221798021) (lf 127553415331848) (lf 13221798021) (lf 13221798021)) (node (lf 4765294659) (lf 7231889373497756303386) (lf 4765294659) (lf 4765294659)) (lf 53332287299617) (lf 3408255)) (node (node (lf 11879587985) (lf 891820483057057800) (lf 11879587985) (lf 11879587985)) (node (lf 119310502125765) (lf 828759099599880230) (lf 119310502125765) (lf 119310502125765)) (lf 13355938164705535475754) (lf 123154362794070)) (node (node (lf 4228128799) (lf 828753600296828940) (lf 4228128799) (lf 4228128799)) (node (lf 14966989007) (lf 936859785516154954) (lf 14966989007) (lf 14966989007)) (lf 140754200232120) (lf 15435874362)) (node (node (lf 97318390292645) (lf 7453367392674450538516) (lf 97318390292645) (lf 97318390292645)) (lf 66526963769429) (lf 3375437) (lf 1008922871877861460))) (node (node (node (lf 352267) (lf 127554086502408) (lf 352267) (lf 352267)) (node (lf 97926681079912863791333380) (lf 828753601639006240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 141302345441489) (lf 94567060389932)) (node (node (lf 3691241495) (lf 972891874627551240) (lf 3691241495) (lf 3691241495)) (node (lf 99740291179273090748661770) (lf 7305793449980110340134) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906480301) (lf 116558702215196)) (node (node (lf 14966841503) (lf 7305766414088694906892) (lf 14966841503) (lf 14966841503)) (node (lf 123709085556937) (lf 8191246185913173721150) (lf 123709085556937) (lf 123709085556937)) (lf 3195139) (lf 136353133035596)) (node (node (lf 4228259887) (lf 7969714098252183502870) (lf 4228259887) (lf 4228259887)) (lf 1794139) (lf 3277151) (lf 792721503199559712))) (node (node (node (lf 6346382602072256233604) (lf 999890383049900040) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8412670172896167502018) (lf 7674728328156437577760) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13134604257418382180388) (lf 13691314252)) (node (node (lf 5972959241) (lf 828743704692031500) (lf 5972959241) (lf 5972959241)) (node (lf 114912724082885) (lf 7969903260431649685546) (lf 114912724082885) (lf 114912724082885)) (lf 7315529777) (lf 11543429164)) (node (node (lf 6778298373) (lf 828744804740546580) (lf 6778298373) (lf 6778298373)) (node (lf 48933972254741) (lf 8191291226307494019142) (lf 48933972254741) (lf 48933972254741)) (lf 3260687) (lf 126458467762266)) (node (node (lf 1450033) (lf 1044931880639922198) (lf 1450033) (lf 1450033)) (lf 6510321749) (lf 3457383) (lf 882782497342062600)))) (node (node (node (node (lf 872488965) (lf 127553281097736) (lf 872488965) (lf 872488965)) (node (lf 1414164371881812010) (lf 8781541974282720559126) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 6376087639) (lf 3506553)) (node (node (lf 2214731789) (lf 114361557975048) (lf 2214731789) (lf 2214731789)) (node (lf 44535120453701) (lf 127555698196516) (lf 44535120453701) (lf 44535120453701)) (lf 127558852591782) (lf 918844280247222283)) (node (node (lf 86322065875085) (lf 6272586616372495335436) (lf 86322065875085) (lf 86322065875085)) (node (lf 1695823) (lf 891817192172601406) (lf 1695823) (lf 1695823)) (lf 7986798647) (lf 954875276826345526)) (node (node (lf 95669055742090) (lf 828759098391920660) (lf 95669055742090) (lf 95669055742090)) (lf 103367511432038939215151126) (lf 3350935) (lf 8412670172889455689804))) (node (node (node (lf 188423) (lf 891797393312530440) (lf 188423) (lf 188423)) (node (lf 5570617411) (lf 7969759136447480545306) (lf 5570617411) (lf 5570617411)) (lf 12986944727638820388896) (lf 3539327)) (node (node (lf 1812111379) (lf 999906875724562440) (lf 1812111379) (lf 1812111379)) (node (lf 128107668906183) (lf 855785095410728998) (lf 128107668906183) (lf 128107668906183)) (lf 893035) (lf 136348502523990)) (node (node (lf 4228112407) (lf 7231889365801174908940) (lf 4228112407) (lf 4228112407)) (node (lf 16040714443) (lf 127557308973136) (lf 16040714443) (lf 16040714443)) (lf 1711431637323710524) (lf 116561655005256)) (node (node (lf 97318390243469) (lf 7969885233938512265236) (lf 97318390243469) (lf 97318390243469)) (lf 8120901717) (lf 3342673) (lf 126450951569494))) (node (node (node (lf 1400971) (lf 891802890870751240) (lf 1400971) (lf 1400971)) (node (lf 117111747289283) (lf 855785095008075808) (lf 117111747289283) (lf 117111747289283)) (lf 9445746397716005191888) (lf 1105974)) (node (node (lf 10604437638) (lf 999917870841004040) (lf 10604437638) (lf 10604437638)) (node (lf 8043708269824413548682) (lf 7969885243834116915238) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 909419) (lf 125354795368476)) (node (node (lf 123705863954589) (lf 7453376395475658784780) (lf 123705863954589) (lf 123705863954589)) (node (lf 1008921229322190992) (lf 7674737355146901635140) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3449251) (lf 125358553464916)) (node (node (lf 4228243495) (lf 7969732112650693017622) (lf 4228243495) (lf 4228243495)) (lf 12765570287405265141786) (lf 3440993) (lf 999907976779907142))) (node (node (node (lf 81605370723245044590002182) (lf 891806189405683720) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8412670172895966150788) (lf 8191291205416773091360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130307497435301) (lf 14228217940)) (node (node (lf 50031738724379) (lf 7453151215494289850380) (lf 50031738724379) (lf 50031738724379)) (node (lf 121509793849541) (lf 972878686393663536) (lf 121509793849541) (lf 121509793849541)) (lf 202317387923504) (lf 126455380754476)) (node (node (lf 15369281669) (lf 1044917586854330388) (lf 15369281669) (lf 15369281669)) (node (lf 102762974726246480931749908) (lf 1044953874094030918) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3490073) (lf 15033253984)) (node (node (lf 97318457409680) (lf 972878684648833046) (lf 97318457409680) (lf 97318457409680)) (lf 6241820701) (lf 3457387) (lf 972854491231649800)))) (node (node (node (node (lf 2483134469) (lf 792716001010696200) (lf 2483134469) (lf 2483134469)) (node (lf 4094009373) (lf 1044949472826228758) (lf 4094009373) (lf 4094009373)) (lf 123160269373598) (lf 3375485)) (node (node (lf 3288473609) (lf 130854232637448) (lf 3288473609) (lf 3288473609)) (node (lf 44535120453641) (lf 8781505953182282924068) (lf 44535120453641) (lf 44535120453641)) (lf 136904835915977) (lf 1026930672914726923)) (node (node (lf 121506840682637) (lf 7453178237092054122508) (lf 121506840682637) (lf 121506840682637)) (node (lf 7449747535) (lf 999903583229689918) (lf 7449747535) (lf 7449747535)) (lf 206716307161204) (lf 123151745466422)) (node (node (lf 1417261) (lf 891813891221798932) (lf 1417261) (lf 1417261)) (lf 66526426882133) (lf 3162439) (lf 8412724216084984234060))) (node (node (node (lf 1368199) (lf 792721498568917000) (lf 1368199) (lf 1368199)) (node (lf 13624729795) (lf 936849887898239002) (lf 13624729795) (lf 13624729795)) (lf 141302345490649) (lf 1008892087498440732)) (node (node (lf 5704491029) (lf 972886377069330440) (lf 5704491029) (lf 5704491029)) (node (lf 972891882211819716) (lf 936849888703545382) (lf 972891882211819716) (lf 972891882211819716)) (lf 893029) (lf 136348770959466)) (node (node (lf 10805829783) (lf 7969759128750899150860) (lf 10805829783) (lf 10805829783)) (node (lf 1712209) (lf 1071975470918910040) (lf 1712209) (lf 1712209)) (lf 17181802716) (lf 13422641224)) (node (node (lf 792728653582860428) (lf 1044953870738587668) (lf 792728653582860428) (lf 792728653582860428)) (lf 123709622493385) (lf 3490133) (lf 1117018059967381604))) (node (node (node (lf 80999653353768227677749252) (lf 127554354970632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125907840344261) (lf 972878685319921696) (lf 125907840344261) (lf 125907840344261)) (lf 9445746397715736690848) (lf 116557292929078)) (node (node (lf 1543675913) (lf 130857453862920) (lf 1543675913) (lf 1543675913)) (node (lf 981897982089117834) (lf 8191327237512327004198) (lf 981897982089117834) (lf 981897982089117834)) (lf 909391) (lf 9150539909450900865052)) (node (node (lf 123156108132508) (lf 7674755338759085572108) (lf 123156108132508) (lf 123156108132508)) (node (lf 6107603027) (lf 7969903274725300846660) (lf 6107603027) (lf 6107603027)) (lf 3178765) (lf 14630469718)) (node (node (lf 12819243183) (lf 7969741119849947774998) (lf 12819243183) (lf 12819243183)) (lf 999920078253801626) (lf 3391845) (lf 1071978764957499486))) (node (node (node (lf 1433745) (lf 101166881308680) (lf 1433745) (lf 1433745)) (node (lf 98530627489893313900199942) (lf 7305658340891777351716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 129757741613220) (lf 14630469643)) (node (node (lf 981871590655615114) (lf 1044916486805815308) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 130305886871693) (lf 7969849220534656024624) (lf 130305886871693) (lf 130305886871693)) (lf 1666396741098553426) (lf 1116987273641803820)) (node (node (lf 88859811120685952352403462) (lf 7305631310497920057364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311307415701) (lf 8191327260602071187536) (lf 119311307415701) (lf 119311307415701)) (lf 3227943) (lf 136354743648356)) (node (node (lf 1515669) (lf 7305766419586253045782) (lf 1515669) (lf 1515669)) (lf 14832853197) (lf 3408241) (lf 693635708220506120)))) (node (node (node (node (lf 11074117765) (lf 891795194289242120) (lf 11074117765) (lf 11074117765)) (node (lf 1564830) (lf 1044957169407737878) (lf 1564830) (lf 1564830)) (lf 1843297) (lf 3473789)) (node (node (lf 5436219409) (lf 972881979022753800) (lf 5436219409) (lf 5436219409)) (node (lf 48933166948361) (lf 7969930278730879074340) (lf 48933166948361) (lf 48933166948361)) (lf 136355080093896) (lf 1117004867103031372)) (node (node (lf 990878240020267148) (lf 828750301761896460) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6375989319) (lf 936857586492899398) (lf 6375989319) (lf 6375989319)) (lf 141303956054201) (lf 704570)) (node (node (lf 33538124898317) (lf 7969849205141493235732) (lf 33538124898317) (lf 33538124898317)) (lf 6510288983) (lf 3457353) (lf 1117004865827848268))) (node (node (node (lf 598025) (lf 891800691847462920) (lf 598025) (lf 598025)) (node (lf 55530505183301) (lf 7969903251635556663322) (lf 55530505183301) (lf 55530505183301)) (lf 141302345490593) (lf 11543085067)) (node (node (lf 14295408773) (lf 936859778536783880) (lf 14295408773) (lf 14295408773)) (node (lf 1663051) (lf 1071957877524906022) (lf 1663051) (lf 1663051)) (lf 7315693613) (lf 10469457948)) (node (node (lf 12819095707) (lf 7453277316283856453644) (lf 12819095707) (lf 12819095707)) (node (lf 6510223437) (lf 7305793463174249873470) (lf 6510223437) (lf 6510223437)) (lf 210014640521278) (lf 123158993305676)) (node (node (lf 1062946280693858444) (lf 828750302432985110) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 123159866671304) (lf 3359067) (lf 108859503460360))) (node (node (node (lf 95118293049477) (lf 882796790993436680) (lf 95118293049477) (lf 95118293049477)) (node (lf 125908377247941) (lf 7969849211738563002400) (lf 125908377247941) (lf 125908377247941)) (lf 7181492323) (lf 9329000506)) (node (node (lf 5972877321) (lf 6051198665889813790732) (lf 5972877321) (lf 5972877321)) (node (lf 42336231399437) (lf 972878685991010346) (lf 42336231399437) (lf 42336231399437)) (lf 131407076245678) (lf 1116987273641410604)) (node (node (lf 2886000675) (lf 8781559983183671934988) (lf 2886000675) (lf 2886000675)) (node (lf 5839151123) (lf 8191327254005001420868) (lf 5839151123) (lf 5839151123)) (lf 3326221) (lf 868438)) (node (node (lf 16040452267) (lf 7305703369191469744150) (lf 16040452267) (lf 16040452267)) (lf 6510321755) (lf 3539301) (lf 720652908340805640))) (node (node (node (lf 1302663) (lf 936845484885409800) (lf 1302663) (lf 1302663)) (node (lf 127007083520195) (lf 828759099465662500) (lf 127007083520195) (lf 127007083520195)) (lf 61029808136231) (lf 15301640203)) (node (node (lf 18143888236565) (lf 6272568601973985820684) (lf 18143888236565) (lf 18143888236565)) (node (lf 130306155323533) (lf 7969876242132420296752) (lf 130306155323533) (lf 130306155323533)) (lf 991351) (lf 14227767350)) (node (node (lf 3288653861) (lf 6493992585651732906004) (lf 3288653861) (lf 3288653861)) (lf 118761551593620) (lf 3522861) (lf 7822338331533634011208)) (node (node (lf 34638307581975) (lf 7305793441184017317910) (lf 34638307581975) (lf 34638307581975)) (lf 15101304989) (lf 3359091) (lf 792714901499052040))))))
set_option maxRecDepth 524288 in
private def p17763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97c23b44a9899e12a22d3c5e10b4d315e2b7836a844307741104c558c0e1452629c33f05c712e41714c518bc2185a1d3c3a706d60da405a823b02420c340a48337085d053e0a8814f01152f4e5e98514989f01240238c4d88ba12aa625c3f707b10a9e11982a70505312601080688ab315642cc4c4787fe048257ecaff16060a7c57e4aff85260a6457f4c45898e0c2a22bc07900ee1372228c4570a661142621c135021603d2620c09300320b8402d4c3f888e14da61ec147083530ee193841a98730f1c20e4c378096047a61ac4030a6d15ce02381cb0ae530ce0eb8c31815607c2617c331051530b61548284985710f40ac4c29810a054a613c1d7172930960428b949847100429b4c2183ae07c213bc22704ed307e198828898330b8402c4bfd88da148425041b5836a14da5fac52107852fc6119828a9783089c13c4ba7971e05625d0c4b70b212e2611982a904d91896236826c8c43029417e806a8c3f15ec0c5461d803e06d4180806a8c3714bc2e884288c33148424f461582263062309c0431781153618c854c8c1702645fe4603839e2fd22fec033171117ce2028ba68bdf010c5f845e585422e82078c04501e1016e021805a8317011c0c54279806609e202bc04300ad0b1e02482c684ef00cc13b427d806609f213dc03304f505de0188176858b01241624059808601621b6c4fd06d90dc627e837086df13f41b7436b89fa0daa0c6c04703190b2602482c88a2f13e428b451989f214621b4c4fd06d1119e27d846688c713ec231446589f611922ecc60b0bc9160e30585828ba7182c2ec45918c3618622a4c6030a91158630985608a8b184c2a2458d8b2216322bfc5910afd15c62c885708ba3174c2e845c58ba617122dbc5d30b6d16a62e985a88bd317f42f745e78bfa179a2cfc5fd0b3d176e2fe85da89ef189427b45e18c4a17a22d7c6250bc1163e2c785ae8b8f17cc2e345478c2a151a297c6210a5d186630c852e8c2f185c29745ff8c3e14ba2a5c61d0a5d13de2ff84f6800b152c00245498a9200122a3c547000915162a2800482f300dc0bc418f809e063a167c051059d01ae025806a85a3014416842d580a20b520bdc03702f505f601b817c832b013c0ca4191809e06420c9c04f03250a1601c828480d3012c034406d809601b207bc04d01ed03d602680f481f3013407c428780720a1a144c03905112e7611b8b9c983b130c29b4c1b826e034a068c03501a130660508152982f131c1814c158886304e2258536851700e41454c1181520d322d2c58f0b49303e03a8079083930360ef84e08acf0cc4248406f8ace01ba5e0cbc100b5302e0ec81f0981301e4603c08903e10ca61948bd88a9b00b4024854d17dd30162cc85a18c2a1682601c04f03a6022a169c05105a5300603c815897ff00dc0ea808a97fb0a741a24bf5825a01145fa4bfb80f202240f745eb8bd6186c5fcc6270a752fde193841c97eb02c40ff80cc97e701e40f84bf1801e016a5f7c311005a08b414b827897db0cbc26e4beb83be13722b5c56b00dd2fa61bb83c497cf01d45f2c08503d52f8e12884768ac3158403746018c36180427b4be1810e021426e4bdf88f613825eec087010a121c2704bdb80ea02140f84bbb832e07aa2e4c00500de2eec2a3457b8b9215ea067c035028a033a2cac6030b2916762c7859c97b3076426e4bc1978201ba2b1c56300dd15ce106806f0ae603c2204c3df06b610241e64bd189f22f422c4c61b0b112f5e0ea81f082f307540bc4bd58a2e2f4e29786070c3618625e8c4ff0a2d170630d85c08c13182c30445698ad201ba2dec5bd0ba618b22d9c61b0b652f3e394821b0e152f36284840d0a7d084610d821080cf02840334bcb865213725e4c32901152f1e09f82209713057c23f81768aef180c2bb456d8286034e01a80d2819b00bc037856d0199161e31285868ab318542ac46238a5e2e243114bc596fa17522bcc6150af12f0e03780591783158430985568a9b1674037854d0ad515962b2806e8b37180c2cd456d8ada180c2b240678096044c0334bbf806e05e22bac5f30ae92e0603a8b80977b0cb420e45978c26165a2b9c573177718542b14b9b80a22e6a5dcc61b0bd5019e00e80668bf718ac27585518aa217ea5c0c07704412dfe27f853d16fe145207dc04d01f5087e27f8b80843b087c042821c8b0b0954200837a8aab15542c2417382e6080a5dbc3bb176b125c2914bb387d6052c21545818c4a16025d8c5b30c3617322dac3f70a6d15be30585b48aa7154c2b745bf8c4a16fa2a7c54f0b0608125d7c5b10b7718942dd4bad8a220e7c065838e831f076c0c74bab8802130c12f830297530ee42a085228b9f14ec27486230c4a17d21a9c4290c12182c2e74349869201e41a94ba787fa055a5c8c23717210b5e028832b046e0b5a5d2c54109412e8e03c808702a92e8614a88ba850700e41414b9f8a5e1764305861c973b00e4195828297370cb416b4b99826e054a0adc3fd0611055e0ad807502ad2e5e2638536972b029c0f84b9383b2137a5c8c05106560b3a5c7c44d088a14da20bc43b086614da152c32500720a941198284882b105c0438414971b05bc0064b8b880a14da5c4c6250c2d2e1e27c851708ca2e1630385d78c36175a5c1c4c707fa14da5c0c5170a7a2dfe3028b7d8c4a188a28ac4f90a29) (ReplayFast.packedGroup 6 0x20c03986a700720d0c146808300e60a641a88b1e8d670a3415c8039078a0ddc66b86928d4f0d445954693963e0a4c58e46258016001c312465981b6299232bc4690a6d195601c8035138a035c4bb4511851a0ae41e1436d80fe2e2c07b4103806e219c42a817f110503fe07f87f90fb204043fb40ff81fe1f7c081882881ff041407f87dc857301fc03988c90d660ae4290836d0a22056432a8297051e22241bb80c68cab14846724511810201cc01c80370a222acc0f88cda8a230a340408073006e002c0038297051e2174444826d08da07c4671436d8d660ae42908663092e193c01b80350ce61a04065817513a10ae63598a710a221a4c06582b90776195215cc5110d26032c5b980d701b61acc1c888c9066e00e41df82b90476196432b835506da16cc2e683e708551a4e5b9851101ae036c53886b30722232419b80390d261a9c1dd82b90d4208ec1f3842b17620dc2288cb7314e201fc03981590d660e4446483370072193c4e4866301c20eec15c866b047619cc2888355197e0db24e4c08300fe00d420d89c896e72dcc01a807f0106106c4124b738c9e032c3394a7180fe2324041841b14e12cee01a8826934b00e413a88ba92eb0a744ff45c98072172414b829d1349172601c8807051e2012063c03512e9030e06380c30b912aa62ac805894e300e45b989bd852e23524ddc4c50a6d1ace59d807f00e605644dd86b3006a286406d8a7093771acc59d88ce86d30d541b446b393761acc0c180e701be01fc0398159010200d40f889bc8d6726ec464833700fe01cc01c803502b22aa440f8811052a109c33186b3092e0aea554c07f00e605644dd808119d6036406e87f903f620cc0bf81f1106d26ee03f8073006e00d40ac89bb102a037441a49bb806e00d406f80e7137529de01c803710c229dc0c28aa8961700e401b8295054221824ecc17f03022202464cb3b11911a5634a86a707621a4a34ac39f07421a52464c8c913b22ddc3398cef006e2b5c040818313cb30c458549d9919219cc01a8cf1142a33bc01a803713b202040c18c3113c91ace32c81750d6533c601c867307122d9c4648cef006e00e4568808103062c166188b0499df00e401a88cf104a0e2445c4ced806a00e4041807306a22ddc50a8b6705320e243494ceb810601fc01a8ceb19da037c20d89f099db020c03f841b166533ae041807f0836224a673c89101ba2062464cb3b119125d64ba8ce7100200d406a881899cf00d441c897592ea036c070896692eb25d406b89be9677020c03f841a94e7035c4f64a1f81b62962464cce71676339c04180730a4233a450f83511191287e50f80db14e5287e01a8a1e99d301fc039815899cf01fc041841b19ce00d450f807f0106106c67388d500fe01cc06d815914e5339e29082b516592cee66b8b2c96472c8c23f8b3a8b9731d42e541eb810201cc0f841a7834e07aa672c039006a27ac44580db14a5338e425817f10ed338601b885d154e061453a4a7f8306060453f4cdf898a05ac23b4cdd8072222c0c08a8899b700e44458cd983062baa66bc08300e60d4266ac40306f5168e2ca85a299a712240be4c01810e3002270c07900ee1382167c235059d33460e4817684df0094135826f06ee0aea2f5c4bd0bd5333e1dd8584999b0904665c45d08c533261ff84548bd708fc23143cb895e102c1e584f509e6170e2f584a48797102c25785c30795331e1208c5a8adf0f9c2b74271896e133c22e827109490f2e1ef840b07953316266845f094906ee26380650375330e126825d001933062e985f8928b2b844a2819b15e532fe2d885bb071d32f61f780b7195132ee24a847099730cf427449079972241c16d890099730b7416f8a028c370cfc30d4cb796fa14f265ac5b706d132ce20283088c23012c02784c50c210f5e025804d080602f408f407d80fa01ec028804d08360f5a5eac4f917a932c62a58caf8c121462656c35706d532ae028804d07ea0f62654c35507320daa5d7c3ef0a22032c1cc80b7071e2ebc1b54ca788ba1192652c5ff19471544274458b8bd2162a311c5ff0bb6118a308c16b0379161e311853c8aab084c2c342058a0a08122a7c54f0c51081610285150aaa1842650c5510bfd315e62b854a98c7318c1b44c9f89f22f4a64ec1db02f9326e0ea817c993300840354587896a062430b8587041d301620d8075069d0b2660282c8985b08cc6164c9788fe09ea64ac13f01e9324e283853c99230ff41788536991f029c09d808a991b0ccc1444c8b864a0d32644c1d3034e0642639c4b718e5321e5c28516990b0b7416d88ea990713ac640c5510c1931fe47980df11b131f62d280049207060c470412b88fe240a078c12b016203c2297c5d10a5d077602781dd011531ee09e80d2850b0cac14245c38b8a18b42e185e9099e1294278853a83e706cc051806a83db07cc03b81ec98f31014032812098ef13542754c7596fa14ea2fdc5fb0a7931ce22d846498e30d541c9836a98df120c2d7c5af0ba915be1aa856e98db10345e6842b18d71744316456f87262f341b5856f0c5131a61fd837a98cf133c29e4285846e0a12138c4630ba617b2133c267001209c2632c0a500d5318e2db852e98c30c8c6084c5f8a8214da62ec3f506f9313e2588c4e98b716cc2eb846309ea0da21e7c40f079d12a625784a898b3)) (q (ReplayFast.packedGroup 6 0x14fc3df87f708762c123fbc03903d62c041508b028f7f020414b82990f7e10ec0f58b088f7f27945bb453f806e14fc14b829903062b5c21d8ad48a7f00e401b818315a210ec4e2443583f62a721c6c001045e00e41c684350f7e27140fd884f03d614fa3f8c1a10c8f191c30947bf886a1efc0fd87f110a5191e06486468fe300dc43281eb02fe22023dfc435006e0a5443181fb10a207ac351c17f10fd1a4e005800713fd1526005800706f214461fe8268886b00e44458891052a223a1c6c23100020e3401a843d086a206444880dd107110d6146808300e60d34118822f00020e3421a81fb05b210f421d8433051a02040398039006a00ac28888b71046210c42988ad024a006c29b8a0d098e0bfc46081ef03221fbc18c88810386023c21886128a2307ec21d84330a22105c01c884f006e21840408073098e07bc29fc17f10f514460408073006e0a4442f884d0a6e131c0f7817f10f1070e01b81c50386216221ac2fb0462000420b838c8863066c0d08848871b33bc339415d8016001c17c837904d1040e29b809b85f60d32000c231045e0a342888001086a112422084471126211446a85210136220c3fb8536813700d441281250136020c039834d016622bc29b82d9006e219c0e28039117202040158a0d098e0bfc46181910fe20c644398019018b066c30940b386ee0312000c511045e000444981fb03d6040a000c22f04621444000828d087210c421b80b3051e002c003838d02ba281c444438d806e002c0038a0710bd0316062897682bb057429b8073000e031445885210942130c262846b00d6213400b87e682bb00d429b80c51162207441e8125013a148402dc313005605744368047039215842ab84a1010601cc005800709861314235806b05a221343f388a9033a0b7402d415d8102064426284a0818b0ddc50a40b3846210dc21885370a22223c4658521051a1a8c0008511045e223c465838d06ee22ac01a8821006e218c04180730016001c05983c7017a07ec03488510fda006c0ae80c505a222fa062c043044e00ac18c82df0d320b140628c7c88fb22fc16f87ec871b148414683c08003144401c88b50002144401c80b311710d761f08cac8167020c03f841c8003144401c888b1176148411888b9087220fc04e8035103e049401b88610f7e00ac349835d0d5e13fc5e886070c0a2df429f853b039e07fc18b80cd0aca000405985770c0211f40bb435d8a2200e444588bb0a421a242888039072208bc4458231117210e441f88bb0a420a341e08377114e140c28a860516fa16ec1c6835d007200dc430854903a214ea2a4c039006a207c062822f007222e4349809d0a760c5c2a446938072012402288b307a220ba2a4c039006a207c092803710c2222c015856503f6213c00d815d0a911446118822f0d261442506c08300e60bac1a6469385260a7411d8039006a1a4c21a8449141a036c5364693807200dc3498acd14cf07ec0c08a9a94cb0a3401c8037052e2c94559862519b91446117851104612856005800704da130c1344a0786ee27fe1368269098625da4c0c34d0d47130c25046598016001c1368c1d04d114461468039006a002c003851106ee09b413480c109862e2c2258447086e196406d8a0d052e285232cca6f052e29b2288c039006a144414b8b5313fe10e432c45118a222d6c501843901b6299a288c4350892281c06d8a6a8463144411843c3851a0f0a118c6a3051a020c03f8231052e106c6764231810601fc118841b119d1a9e28a8c750c091a8e01f822f0d461a9c15c8981007222ec4e4c28d0941260601c828d111622ec041807306a222d419e869d098621560fd88548d471a9c117803913020cdc3518377138a08c44e446a3866e0ae435a80390d460eac53289c9138929961468be8930308bc15c8983130108c635382b9046126061468039006e2c7c56688b517d226024e4c8b7164226060fd81811301271601c8037159e2c2c5664981953a0a8454d480d96d20a845b7422f845e00e401f88068d6711b40c08980845f00fc1174231876a1ad2117c80d051a08bc15c86950786202a117c0350fea200435987f901ba202c40782018a420822001c47f03a215942cd827d000608c411780cd0402145427b86048d6710e421e880b052a2022353c41f06861a9c359880913070a3466b46b3883e260c1a186a70d660a34041807306a207ec42849ad88ba12c42324983810601cc14686a706860d4444746b38d4e0a34041807306a21aca4bbc00717160302359c3430d660ec446348c988fe137c46646b38686058414682b917d2232c359887f0fee215623b84a08fef020403984a1098a07ba359c03702fe218a353c343051a1acc3fb86a710aa0a4c15c8be9010601cc01b835103022b2242ac08300e600e401b835103022b32353c6b3051a1a9c1a18855052607ec041807300720d4454d48558d661fdc14682b917d20d0c42a86b303f61a9a42ac08300e60d4454c482988b6118a3fbc7f705321acc3538343051a020c039803706a22b540fd8181153d1fde1d88343051a020c039803906a22d92359c343051a020c03986b306a226d2359c343051a020c03980390d660d444d646b386860a3415c829319ae26a42508037131611b40c089828d4f0d0c146808300e61a9c1a889988d4f0d0c3598343051a) (ReplayFast.packedGroup 6 0x10cc000808100fe00e401a802b0a92000c0478017114e20fc40f8807089204c445a8615062a1fa400c809305c22e5443d81c50c26065c0cd805b832221ba00bc6b3051a01fc01a8091100a207441e81310716112460988ab0c2a1a4c45887e70126016c00b884d08d61282048c0910892211c29084470d660a3429b840705450246113828f063e020c040807f00560be42e4884102620e2c30a87ed172a21fc048859d04fa11ec464409180860714048856a811f000c01f803d086600e4445888910720a3c224888e8007152401f803d0866000414680390252000c4458889063e0a3c113888f08820c6c04787bf0fc9023e2af808300e600ac021808f003215ac0e7834d110e0b6402c80fd02023254416431b8072222c01a881907160c7c04180810b3a09f423d847f09be225a001c549007e00f42198001051a00e43598003100e22ec01c88a70f8a1fa400c808f025205242038455088e0c6a22ac0390fd2229c22a88b50a620b8418686668f8b14840a484070f7e115429888548f7f111c3e18536863714dc041808100e600e4015834d05b2131c1758191116621bc18d81c90c26066c352c1ef10f5000e1468433007e00f435980010d4a101c0a4853108aa1f0c09480350f7e209c3f9808f00051f0e041807305fe0d323dfc4330f7e0ee40008407029200f401f86b30d4a0a3415147bf886600fc000828d006a1efc1c583c10a42209a3dfc28d086600f401f86930781167e0e2859e8d67001c22083fb07fe030417c46a5800210cc01e803f0a6e111c1c685c9806a2074147882085f3172440442a38a6214d415184548007010c219803d007e00041c58693063e15241c8828d00561f0c40788b105f20a3c46584470a6e12b435780030a3232042744693800e14842a083b9101e22c435080c1048208f41ff86a9183a1a622cfc1c910d50dd61468035103a0a3c4108375104d152601f803d08660a3401c803710c2217442f828f10c621a41bac441088e1484151853685f3001c1ba80c107fe0f12151c08300e62602059c521078500f6219828d010601cc01a800b000e1a4c059826906ee00f4151829712de26d41a5844901b625ea151c28d0016001c1348377101d00f621982f90a420a340058007016609a41bb80010d260c7c1c8808300e600dc01a802b05460a5c1a6896b13161f14098838b0d3218c43578519007a12e4306800319450a8e219828d000e002c059826906ee1a4c00080350fea0e2c34c828d010601cc1a6833d101102ce17c8433051a002c00380b3051a10cc35286b307fa0a8c2a489b485470004349843305f21a9435987bf071608ec1c885210fe20a8c2cf860d0a321aba3f8c43305f214840f5828d094211b43f88037030606144be47f1806e26140c0897e8f7f0ff414680350a9225aa359c6a5051a1acc1468cd70f7e07ac4c847bf806e060c4c546b3810601cc1a888088d4b1a4c14b880f0d4a11b43fd80370ffa05fc0f587fe8d4b1a4c14b82f9101e10cc29089c88d270be421986930072201c4d88521006e262414686b309411a4e17c8433051a002c00380b386ee09a4059851f07810db629b851f07890be61b6828d05f210cc041807306a2152604d8c3e886b112466b436d886600e41b683771002265c14b899886db0a3401b836d111e2adc597862503022a2a1b6c00106da0a3417c8433080e0a5c44a88010a9210d422a851b078110d650a84350a6d0db601c836d163d1526005800704d202cc22584358a360f121b6c03914ca222a17cc28d086600e4299837306da0be4349899686db0dcc299869310010be629a828d0016001c219837304d214cc1fb836d05de0be40008035052e27b45938a3707160f24352443383d6000401a8433086a0a642a487bf0306278a3dfc001071a10d22a4c037006a0e344eb4435800200e401b80350a922b3c21a89d28a9307ac2198039006a15240c189de8a9300040f580390a9210d4581469583362b922a4c183086514fe0c18aee8877336c5594433800200e401a8433116e0e344114433800200e401a8433103e10d61c3867288670e14339438d871619ca118c28d0d2908be14b8b2a824b0a8458f41038022234414a88ca818b2d5414f8b6e812f0a4c14c8b6080230a6414b8b7880030a34040822f046200041c6843b00220a5c1498299018a025c0818b9508b1040e146829705260a64062843b0106020403987f7069903162a48b5f08662d6204bc38d002208c4000843b02060a64149828d010602040398037006a00ac29b809b16be28145658aff087a283404b81c514d20d345ab812505b2131c17f8319032225340628ae282070a6414b803715aa060c5844011845e08c4000838d087600e408189c500220a845338b1e8023271401c880d051a020401a802b0016001c5908a0b16ca0a7404c8b510a9207ec22c8a9d002214dc2348b9504d62c0c16c8c91098e0c040e28b6312a20c443f84103871a000401c8103045e00dc5678b21030210d204dc08300e6026a081c38d053e08c41178001020610cc21d828d010602040398039069a14fc3df8afd0fef2e5c0f747bf807200dc0c18ac6818b003c062453f80e60a34041834d046208bc000838d020610cc21d82fb0a6d05760f3818314ed040e21d828d010601cc01c8b6d053e0a845a98b6702ba040a21dc0810072))) (q (q (ReplayFast.packedGroup 6 0x1cc05680b306a22082056c4050241027e00180350f76016c1c880c7002e00044c1805310422cec1a1852103d61ad440b80ad013e18dc08381090a32181c2738590815b2cec01a8037102a0a34005800704d611b40bf8812813f000c01a805b130620840f58817068601940f4864880b7000c00b8001051a027c02d82930882111c22480350a6e026c07089c280b7027c00180c7002e016c146809b06e9027e0638003013e080459d409f8006005c01a8297013e07ac4f0409f800600d400b8297006e060c4ea4053806a17241498297140500ae20083808007000406b80170056027c00080c701aa014c05a8003051a0f041fd8380811f043403440538786000e1468521011e000a015c00101aa027c000802b015a000406b828d018e014c04f8bfd086a00ac0408037019a218a056c28d010601cc06b88410136016c1a840538056027c000805301ae0a34465808f886a211a029c0d5000100ae00080d5002e0a5c146809f018e00ac6748bf5108d00ae0158017052e0a3404f80c7007a014c225808f015a1fcc1808128815b148429b84690941023e04f844b051a00f400b82970016001c13580ad011e1fca056c073000e01ac2628128811f0a340804053851a0a5c01b800b000e20d442381eb106e014c135846d02fe20ca029c2970fbe0bcc14688470a420cdc2508bab078100ae00b8297066e0a3404f8001015a031c00a81c502ba087c1dc802b108e014c5d584a080a700dc41a828d0016001c135846d05cd00ae1b9828d0016001c2258439005609ac32b8297118a26f416e838b0d3100ae21c809300a6010c1898297066e0a34040803700560b640ad84c70322040c43488c510ea26f411681c9011e04c42b141038086020401b802b17fa2e540e1885b110621f4435859f026208b408141c38056070c2188646843f33a410f423d90d222140bf8856843f0a5c146800b000e211c290821f04d611a4151421f866e2eac177415d813e005c06381c506e6087c11e815d04be14dc28f8ce905df0a5c4e4884682bb087c0ae42a3800e0a34005826b00a6211c23681eb106606fc41b81a10c920cec321423d8106002c17882d0843f005c04f82970106002c10f8847047a0b4210fc09f002e031c0e28373051a087c225823d0203002c080421f813e005c06381c500160dcc14b828d000e087c13584690a6e10dc1c68844843f0714146825f174a32420e2c053052e0a3401b800b000e09a450a81c505de087c1518625047a20d4173c83303d605fc41b42a3851a0a5c50a800b00a60714003826905de087c423823d8896324210fc28d06d907161468a150016001c134833700fe01cc0e2815b080a0f140aa8521108d0716005800704d2285418441778a5e10ba0aec33d06861a7207bc3d101ed040e0478562813f000406b809e819b21445ca86a2813f000406c8017000202d403f807301aa210c04f88ad051e231c0ac8153089a111421e8383119e0e2c350823d04821a6435480c989862e2a04fc00101aa210c03f807302b20a3401e801700020354421815d118e0c4c081803710ca020403f80730056002c003815301fa03345ca8469110209ac0e2809f05b20c0433987ef0192010c00a8bc2819b005c463831302061f0401b8865000202b4063853703d6147421f8881119e071404f8131071618c435784e5019a07fc10f40c78002031c0bb80d701b222420bbc0c7002e00d440c829913dd031e00080b5018e005c146803502ee206414b843514e505de00080b5018e005c03f807301ae19cc1c5889308720562080c0070cae09aa048c2e70699016e22384410a6d005e00b81eb0201005e02d8017051a00e40bb82a301220be458182a102ba2c0217cc0910546016c00b828d02ba060c4e2415d81360572048c28d0546005c02d817705f22ff404842f982ee00e401b8ad303062c1a151c05b002e000415180d7007200d44ba8a08854705dc01c80b5051a020c0408073086a2bf44c1844507060a8c3e1834d0986131c0c8867305f2192c3228241072a2d4217cc0390cd60e5434a895085470a340ae427d96aa0a745b4417781022e520aec08300e62e3c1a84129982a33a202dc0170002016c05a8654820300e401b843a81670d0c31b409182ba00e453b81811501016e00b80e10001005e01c8001006a207c00b805b0121023e023815f0a8d016e6748039006a207c056805b116e02042248439116a22e4318808f007200d440f8131062a00dc430808100fe071404f80cd03fe088c44d408f972a21ea02dc039006a036440f4017800200e401a881f002e036445b403d8016001c1fd8510802f00e404788b5007a000401a881f11160a34005800701960354064883f0886112c21c88b9016614dc02d84c7098a09ac250801680b70c5401b803910c20204039812900b60714352405b82ee00dc01c8861010200ac2b285770202016a0bbc0810072011c02d4129810201cc01c809f0d4904060af81c9051a05dc23d849f134902ce2258443051a14841dc8659002d023e0008039006a207c01e808f0123035441f408f807200d440f843d089222e41c388b6807b000401c8035103e01fc03980d502b220fa000c28d010601cc0008351007e00f401c808f11162224147888e811f00f401f8017000202cc2194017807222ec001c8b1051e232a000c03f007a) (ReplayFast.packedGroup 6 0x61c0dc444188b612dc31386290c56175c2ec8551088110ce1fe8432800f141c00347ef80ca1fba3d6c4b10f591e36258878c879f131c1e748578962332a42ac4c318b10be615682f8860f0fd41bd40c3805e030a182c3070a6a0c12428c0250181213e0ec8c8e8f03266c44880d713dd17be02580510615025e04b88d087c30f842f746a18d420f9c1f68780903b099440e47b380ee10da365c13501f5192e32586cb0f6521365578181110d068e55088d103022b620d0c1890345067612983808333066456e8941033a2a0a0ccc84d0332068449b484d924a066c53e48498dca0f9c375484587ce0fa439d4823814e056218dc0190635014e02989791016036c4b640539086014c411484381aa035c421418b8946062a3bfc77f133d2106119800c8ffb1ff44258a7f14e92076129800c8c43008431047fd903a1ff241fcaf91146060c561483d83c605f2417c72b04361c32412cb13084e293a410cab9151a0604448481d830a05fc42e480d817a07f2404c89515e6201e0c18abc900b08240fe47ff80ca32ca3bfc9f901ae227a1d4c3a90efd1ff65538a7f10ed1fee08b85368fef1c7410d86fe8b07160c31447f387fe317a3f8c13b08351fbe2028c448fbf0fe41e947c3874a2d621d7c3af0f851f6e26785ce8f8b0cc415d47c387461d223e0c2eb0a6d1efe3df83ad07321cc23dfc72f07421d222f5c45d0bd512ae0c382bf09551eee11982868f5b117425247ab819627ba222c5d7088914ee284838f0a751ea62d085ac8f3b15041de8bb48ccf12d4333465587ce1d3a1c6c4f9071916f62588654849f093c1c0438f8b7a0e3a2f2c45d096217922b5c56b08c91e565e68caf0c51171e25885c68beb009c0b845038a061e322e3c515170a329a208ccb70be901be03785c7082119565e28ca68b9712bc32a442b8a12133c2e5842a8f1b117425344cd88be143c26684d982ea120a1b7c36f09b2332a374c1650dd1177612185dc8f07078c5df477f87620e7c3c146f7875a0e643c446f581520564043834e8de7035421546d9865a0b4a36bc1e909d51b2e20687aa8d6b0c8c169415d83d20572333c4cf0ccd0c0e15f823b06051ace20684428d5f1a94010811e89db0cfc276425d84ba11d2354c59117f11a9e19682d08d4b046c08f80a100d51a8e26784e88d431dfc1f487848d3b142c29e466783d2199a00bc50b002d1a661f383e10ec514fe55c853f11211a5e22f84cd094d1a560268c368d27046c08f80a102b1186e1f4861a86db0b0c1b646918d2212cc25a86f28d231bdc260879e8cd714c4291466799062f42331c48f091a0ccc14142578986095a32cc40d073a02ca32bc40d17650b5611a82d48cab12ec25b86f48c97103c20587ac8c931b2c1ef86cc8c8f2e1428a464589f232c2321c6430daa0fa436c464387e20fac3ce46378c6e1cfc1f886cc8c6f0fa41f586c486a70d4c28c46318962321c66545dd8bba332a312c2410696177665a85dc8bfb12f412185708bdf0d5c2b845ed8486316a2f2c165170d158e2b185dc8b93103429d45b987da17fa2b8c4fd18c503a606585b90ae203a22dbc5ff0bd233122cfc6d707e21e522cec73b07e21b1a2b9c00900d115ae5c285188ac716dc1b8454d86460b422a4c23706560b42214cc6b0851151e0a586ce8a5f021c11145038bda174c66540018002198a1c6c503071914460e9819489ff02140ca44e78962313226dc5e10be90e9e20286070c1e16cc2e883a689b316dc2ee449f83be065212bc257197511c6054835088ab124c245444d892611c2223cbb9088b17dc27444438a0e135429d444198e613ac0bf8482887f13543bc443d89aa1ea221dcaed149610945784437810a056221ac491091a125c1414433868e0ef4227443184ea26ba20bc4cf16fd0f3e131816d08ed0f2e26a8c92878b074c0f841db83b606521e1c50702ea005a1c6c39d17a50dd6096857286e70c9c60240cd81321532062c3370199025e04b80c486db133c1e5434b8962333218fc321192d0c6e0498c1885f302ac64542f386aa2eba177c35b079d0b9e0e685fc813f0c4404f40f7828203da162c3e718e10a8e04685ee84fb0bdc0d6823100d609ae004819101120b42118c0770321087e19882a6838b0ef41dc869704861a420e1c3b718d105762778c810a31056e1978c0c8253057c66841058e3a08543634103842a1b22080c3fb06f9033614b827c818f1354267878c8023004446585e511a10046008880c816713fc353409f84520b6c162409b826e185202dc143044500f626c808909b5005e26a800b8a7a18a42c18202800f116c63984d518dd000e25e84628003020c0398035051a005c001800700160a6414b8a1306a2001c0018017000200d40058299007a014e07089c6807b0a340058299006a0a5c5098293140a026c5c7400b806a0a3441182950522208440e809b046200f420b8825070a002c62f86ae801700d41da8822800f00d400180c7002e016c003800b19d22042005c28d010601cc1a8828d052e00d401b805313aa285c5fe81eb139a05fc4f0400780b600d40018017051a00dc003829719ae27540f5818313c1001e0a4805b0006005c00080b5051a020c03980350016001c04f87db020a03341a58053104209a40598373024103360008003006a027c3ed81050292016c05a828d0106)) (q (ReplayFast.packedGroup 6 0x1f6404a88f1013a2394048802d01120c3c198832b066623d447788f90262048e02385690af61862066c7d90302069a04ac8e511ee0244192809511c20ab41a8860305f221d40f687d90302237c62f816b094102560ea8cd28123048c47b80cd180e23b43ec814311de0244475829311da23dc60380cd028623bc04888eb044e0ca447c832100261f6401682790b3630cc0a281f111d223740e98095024d02461588090828b03343ec80310289050e47680cd065223e41908c0700261f6411681d1012a23740f582790b3215e40f881ed03a6065c471815f028507ae3ec828d05320d4422488f283a30124066832911f2074447683210fb200b461981f103da074c0cb827b11c615a4251815f0c3d033660380cd03d6238a066c2e711de23b4478812300261f645f785990af2057c0e480cd181623e413d814303ae2eea173c8ed11e20c4c3ec809d180e00b4018805117fe23840f588e303e2302c0eb88f911d209ec4d4857705ce08a60ff899a83d700c40e6c1eb1805004e46d88e108f623dc60588f908fe23b40e68285002623c417c82a5064a07b43018c4480270f1447b8c0b11f2236c470847f11da11ec0e6828511de1f64471801311d6301c616401389460cdc18e8013053a0b7c1d584610939073614688db11c223dc60588f903a20ab415782a911e223ac0e680310072300c47188f308f608dc47880310452107c213831e839b0cc419588f511de012415488eb055e23cc14687d90262073246dc47b1935121e0ea8486834f239446f81d3034d18660f78197028515b6189828f1781121e66988f6824f238c09389a886530ca447288f70ada078c243817c8c070d341fe8350831702ac0c5456d933223821a2c0db11b90c7e0ac88dc826304c409988d90ada23a20e6c02d08420c5404e85610b56182c0e682d917220f1c0168421013a00c40378387133508a618b833711de0b7c0e684a30452261213dc8e9025e2364096899e839f00c406941cd813a0cdc47782df06220d120c5c1d9179105160c088df03da06c45d34143839a062a091cbd711c100c63ec88f7006223b44cb88f9090a239c4d982af0c31027604c87d88063240c47889bd11c200c40918087010a0c4c30188d9028604f40a2813711d2236c47a88dd039e011404e85650b361f6414b827b063e0e1447989a511f22f7c13c822711ee0acc47549a5932e1f6218fc9bd11c2180c46c814311d2073c091813d11b6011448188f1026e237404e80310fb20a5c18985650b3626d44d2847f063e23e24d2c2790302089c46f88e711ee2ff4475431f810e02145ef427b937a238430188d9028623a40e78123027a236c022890311e204dc46e809d00621f6414b83130aca166c043808504f509de147827684f709ec18f847b1349180e4d8890311e20c4c4de88e1026a04ec09c87d911b623d447480990716180a481c7d9010a240c61888e49207240c4dec7d9132e23e45ee88f6936b1f644d9c8f318fe039c09b88dc932f26cc06d88d9028623a40a289969367237409c88e90276265a163c31104520b1a4d8c8dd01b61f624d4c047039615924d2c4df11f1267e63d88da9337034c46c499983061f6216bc3d105ad265e29c88f480bb017409048c7918e22b414b8b58918f0a3c14988c6932b1c1c10d872493231b6c10d86dc931b295c41c80df137d262e382821b0e45259606f80e501ce25924c4cc8513510b7e4c489b305be23c24c4c2e105b623ba4c2c5ad0b420b1a4c1ca8f157a060444a49819326203c0c1898c8cbf0a5c14788b0872f0cfc217436b86aa0e5c1b545ef898617ba02ac0510096013c02680551266243c16180ef0cbd17be200825f0bdd25fe1db810092fb131c5c54695949e036c4f443cd81ae265208cc04b009a046403d807102b20ffc34a435b86b60f324bcc3f307b125de1bb826c92eb12cc1f88590917f312c45f83d28d8f1d341f586c68c8f191c42b4271861a0c2411d82bf04e1192632483eb07ca1d8a051c0a300d125b62578c9e92d7085c1f58590929b090c42b45bd85da0294191834c8b2f165c2c942fd85fa3122287c5bd18cd136628784d8830f079c0c3494182ca26b20d0c2130341213e262816b08e5207e19a884e8ff71fec18084c5193108f611e881f03060604542481f94f6061455645a3805a00bc019881e871f0d542848bcd081a0e4c1c743ab84520b1c2d1824686970d2c1d58646924b100c1c048d5859a08e2393c72704361c22464c3250511231622780a908a5230e27e83ef0b21216642c84ee90df339c07380db13dd205e40b80e701b6278a40bc8c3102d204e40980e710dd230e06e88809027214c06e8812859f0cb41e882ce918308cc1414319845a0c6413c48bf828203d245cc047008a243a459c54108b1046e3498137023508de1958237051522be0ec8bf31725220e11a86a6840f00bc018820690ff13a404f87ac8f2b0e743ca487d867a08fc2748cc1000521ee10a8590830f11742ed85e9030e1192223c447094921e62a083bd0a4521d626381ec90e70fd41ea486f81b6273a2a7c5090a9e2f32436c1f10ff921ae4f4838b161d219e4f88a1f1125218e58d847f161d218601b803515ae07fc50c440981de102242fc29316b9216e5cf800290b3320428b484781ae0354423478d90ba11fc445462989aa283a0c3c78d02c2) (ReplayFast.packedGroup 6 0x103c3c4481f80ca101408e4187899e061a40ec4cf18ce061c31548158e320874250820916311c6637d821b0e311f064fc889f01b6297a311c4fb0c451e560f68a4a88fb01e4043815286530ca423e82db05c21faa340c681023d1406632845883bb100c280411b98f6046a000c00103b90976000825c84530004114418b8002062a36fc001103d1b2e000881c8d2f0004661414f8002053a344c00117190036000800c8bdb17b462a41a1834226b22efc4c700ca06f20c3c551096e061c27541a18342177a052c0a506991a1619a841a8d031b2c090467d826a042c0a945598716156233cc001017200321e2c0a707890ca619487e6825704ac47e4673844e0912327c3550dbd18f65908ab908fe2cda280c0bd06f9126e0c189da85730fd41c040b382fe2052041c7c113f5020603284c7037d01ce26287f2807312f422d885a806f02f4492403581062a22000c00101661a0432786890a020ae424d808100e607c401a8039006e1ff40b5863d097607a45758aa708fe1a5a327c2b9010201cc0f880b30d0200d424c864f0cfa05d46708161000d18a619b8858816702cc15cc035010201cc01b81f1101102ce0598497092a1a2433e84b70c9e14145c3845d0d0902ce01a808100e600dc0b0886c810711fc548407f87ca21ea01ac0350ce601fc1c88679081a0ae434480b3099e1a1203fc679010601fc339841b081a0ae43448795073a218432740358c5200d41044783830a219235dc7c113f100d60008083010200e401a879d077a1a0426f850709aa19cc5b88a1d07161aec5bd46298002020c0408039006a19cc42f86890f3a1e0c34084df070a0e1c314485f874619ca3c1c6730002020c040879d0d02137c26a8509007200d435d8b750712288235dc499088219f232fc213042a1aea062c0c51196217c5b4448b891e1e0c245422581120892062c0c50cbe22ea45cc49904b20eec291853306f5165e25c8cb88aff27cc06d8894834315fc0d0456d844e15b42cb82468947010c0248916858f128c16348b58ec2103c3b448ab808e010c024893291530edc1fd83828f831f041c5838716891f065a3838916950ba617487c0914f0e144f54321920e0c8448282e11421210e6188089108521be22c813b089d1b5644284e511950f361e688868ab309dc2ac8c408b3f167c1f783ed0da9210e05583508ac7011c021893080070fb41218563000521061c2838713ed184e04986129007200c06f89688feb03743fa4837899e12bc6524835804e11b45c446bf8d7e086c35e461385ba0c443094833918a054c229482592f6211c4e546c78d8e0fbc1f386cc8fff06dc64e823c8fb3221c543818503022ba464d8aae81f303e41ec47b984362f322f6c4bd0bd9172628485c8896b0b3445f41a1896a06823d5c13b18551e861db8584858f0b6c1634277862609da2dac4c70b69093e200824e865f0cbc5f544338a8210ca3c5c3f507a5098608982608f0f010c45c413d827a03ea17ec0a505f9177625885dc82bb12ec0ae478581b2210a3c0c3e918a5140e25885028def1e1c206878a88431084589408f8142023a0eec13f03b90a6e1e88b9a83bf077c0c84145828a231c14c8295052222aa0a2c1450dee0a7c14d88b48def2d3c15088a6828b05145a8454f87f60ee42a0844e83c307840be439787d20e5a15ec0cb0a9d0aee15e8bf10575063609d818c8a9f086c2a7441987ee10620f5c4b903d5110626a844108851b7e27e8c568d2f320c28b45ed87da17b234ac23b1975136622d84d88c3f085c25d854a8c330e8c3d54145828a2d92301c8c5069a113a2ccc5d70b6611942948ca88b17133c26a87b88af71a54443457994ba27d406d889686170fdc26182cd04a20c2a274c16b1009111625b84cf088a215a208c41109d10ea61d486f70f0a0e843d04577804a25da2b4c825162915962068bac894f291c4e880db10b9121e10e8ae8875711a424e436f8d72084c35f4345842e085436f432b8072210207cc0f501f205041e9432991560b744544321920e280218fc093001e2aa45f7431d80ee30a2036c0a100d90c3e011801f023d0be60c4812685cf090c1b7427b894e162c107426181420074034425d82d608a629a881d08ed08161028229106e06045224229830a05fc41a4205948620cc0c18a4083d70cfc27441d795b62a8c0c088d68007090c001402b84c200aa0eac49504b907461f884b90a95073e58c8ae1041a28ea0e4c03f1129069e3c081a712ce039440c41a781be0364400418d9746106a0afc8cf11a614e444f4145918e0a7445b4143898e0d32098c331187904a6437898c824f12bc34b412384760afc3f740cd8436032c1d18204813b062410d8213041d02562a18b8a8123131c3ff408b862a04cc2b0403185da3194004854c8027073c46c80130fb200c447280a70689004e00980318fb2061446f81f511cd004e47280910026121c4704013812a23c44728091007200c40938013062e0c4447c88ef03b20144045401391ca004c60588f88027239400980cd11c6072404a88f1013a1f640168131008e15942bb8129024e024401c8031024623bc028808b03ae08a4474412391ca004c06688e303920254478809d0fb200b409880470aca15dc09485690af6057c09184a303ae063410d88e882632394610827a824f0334471815f0392)))) (q (q (q (ReplayFast.packedGroup 6 0x187a066c07f00060ed41d18005013a1cc2002c003076a1774066800307461414002875a819b000c1d983a30eb1027612c8cde80ff0ebc00140058c6208ec0e1400380061c2c00180048057006c2fa40058e5203343af40038006001433386da8007000c00284f90ca61af428c84af0c0e0c3437c864512ea01fc37e8703096a00ac4364003800a144c10486530a32000c30387070b66006c2748cdf09561bfc05a823b04a21c441b8400388ba12c428982090a3215ac30381610bae2ee4402880d10ae02d437f823b000618a200ec16b10a90016257801d000a141428a86070b120414075836f02c6230c04e40eb8a0a145430785530a2608240a6815d02c6199c28286e1007e1b9c06580eb01da041c084896c82c7199c35c415d876e0964634414d83da12bc28285150c1a179c30384f902ae13340a6815d0cce1b8a0aec6c30d721b341a1815c829b05340b1849515e6296c0f4814b0dd5058e3b6896b0ddd053635c86d103d212545794105803a0014289814d0a2604120a6c4e910a2337a082c61109d21e6466f401d803a001428285150c1a179c2898209020a07b42668513029a058c1e08aef0c3202fa0b1c49501a22bcc4f981e901961b9a0a6c75d0dde032c0f480d113b9041600285050a2a18342a885130412184466f84ab04a2093420b84cf04361c642cb871a817f07a4373406398f200ee04083c50bbd007600285130412006e01b83d704a612aa002c0050076006c28285150c0e16cc367874f016e0fbc1b5401b8076006c00e403b8076141428a86070bae26b40b084b1000a00740b280bf12da0f742ce80630c8e0fbc37240638a26018c40240bf8a260dbc082880507fa018e03180c08077007428285150c0e175c42b823b0a2608240e181c8800b141428a860516fa001442d401b8a2608243ad88bf0391001628285150c0e175c4d6816109621814289820909f22034002859106ca1c740668748800b141428a86070bae26b40b085130412203430685e7099a058c4028857047611742588bb9000a11840ea834b0659001628285150c0e13e422e86010c0a160410380b50bae26b442b801b04762ee40f385dd000a19bc38e87510cf209fc11c82bf0f5a139c265820b02e6124200ec51304120d5c0ab85050a2a183c2e8860d0bce00743b585470d9e133452d8a57072e0fac25082af056610bc146883914a6294401d856c803b144c1ab85050a2a181c2eb84b1135a058405f86c717aa0dbc0828805098e030400e80c3837a14440df40bf8a2608241ab85050a2a12c430385d7135a059c0b18bb9189e215c22e80bf0186072205fc4b109f2164431b8649195612d405f40c3851a0d840b085050a2a183c2e885530c0a160430685510c0e144c27c82d1100a02d410386010456030c122859302060d7c2a240c383d60cfc1cb84d309a213bc0a680c3030a03aa1abc51304120d5c0e4c5dd094207221abc5130412141412d83590b96075432a85ea83ab096c28285150c1a179c30385d709f211744d685e502c217b432086e510e6133430086ef06ae0754374435984b6141428a83590ed61d3c1d3835d0e810e9e3b5851300ca131c1d383570a861d921aec5050a2a18342a8885886b3144c12d85050a2a18142c086071772175c27c845d135a058c2e3816102ce201405a82070c020014376874c800b145430385d710ae08ac5dc8c4f0c1a15442d9835d06b200142d284cf088d1bb6306855110b21cea371c6eb0dc2052c01f88388d8b060c57445f5901a17d401b464782ca1ae20dcc195037117b60b286e50bda1b8a314c4610df918963c983e90f4d150e2a185b48bd71bb45ea45c78962171c22e864702c208ec230426584ca00322a3c5470ed5177628988148883141c22044b587ee12d2295c0a90f55128e02284a2888f12dc43f43a787ce0e9a173c4bd05cd0c7e257844685bb0b7418f44f7897a21f2050c0a10ff513ce1f685dc84bb184412e44ab8d1221ca230c5df09561fba1a5c51308c22054296834b09e61892196c6e504261c72186c6f9042a1af2168c6cd042a1c8a081c1030e3d041616885ed02090b4638d82150d89079e28a86070bae14b42958cc70bd61cea031c4c700c600940df830d03ce18a207ac85f05a2021c07a832c80c3231c0e1402980c200a21b2c4f908ba18c41b284f684b70f5c12d48c581ae286a127c24f005502fe462802b817e00ac00648cb87de1b2242dc99510b5231e12580bf12fd231631b86448f231e445e548bf876e186606886188b07160c633436b8eb60dac3a7487b899e17220eac27f049223520b7c16f03a91e8e245827f0019156652c8a55123e29445298559137d1e5e5df848c8cab19543b5478f8f1e1e8c3cb425b806e096c125800c8e2702f415c471187da1bf2387c70f0e220fb4389470f87d20f9c38748738cf207f22cec59d07de0fb4362486d8d7a0fbc37f409d8dca1c7404e87528f4b131c611479984a602fa07cc3f301f1008e00f80230241123e24782330cc51b7636e879907da1e92430c1ed04791e4603b8089069d16de11b8304858712cc16185b68ddb1bb410987248dbb0f9c1f4879086df0dbc10a82170db90cb6439832d10bd1e8e1f687a290bf0fd407c40bf817e00323c7c3e907ce1e3a42dcc670ee9216626781ea82d305a4006478987fa116237bc6f70816) (ReplayFast.packedGroup 6 0x200c07280d91035018e0ab8415048900460fa801100d601a4136849d041207dc0bd807900c6099c13f8ba90a3e14dc11e81b3024213a408f4069802201ac0fa8068814330944114097818e0cb2034c49d041200dc05080690a8207dc0bd852301a2031460f82891192022412e8cc880ef02240a1406987520efc04b401183ea01ac0518069093a0824008807704ce05ec11e81ed00fe0ea41df81a280ff15045c14077893a08245d4815703ad00463dd849d041208941cb837900220bf40ca807900fe01dc1a48c3105f606fa03fc49d0a821e9403f419582ae11f45c782fb1821028e03581f5014101a60fa806b014609440fb83bf0412147c050806900f305ec1314069893a2e0c06880c505120a1c0448079001207c40348194818b0314224826484c71274430425d972a08f2128c20901460ee403581f702ae12740ebc0d104c9028e03581f70145031e06c80e5104d028e24e820906fe148c0688541073902860bd849d03ad01fe1a587fe80d708240358521109e028a035c1f700fe07740358209018e05ac262884f00e614741d480d10186028402940c783ee01fc0ee806b0f7608240f680c701ba11bc3f983a904a200443108349015a0816600847081bb19ac23940c783ba08241d587f3075205ec20b407f841201fc290884f00fe082429080a383ea07b412e407f80d61eec0fb820502d6131403f80ed01860bf401080a301ba031a102c1f50409094610e803d06dd081603581f70d9608141288262840b1eec0f680c701ba0344271847d1821037610e80dd06b21afc39387f706d602dc21840dd807a0d941b0406b84120e0c0fa81f719be07b410280370412037410e80c908ee14d406880c700d6232414887270fee0dac13a83ad116e26bc06b8a0a80d707b40358145018d01ae60f8289050e139c2278087001201ac3494205841208141c1c52103ea11d2102c1f5040908a618e84e2840b07dc66f8229043a07b410288c9018e0a4435f87270fee0dac13a80b7075a26ba063c03d043a031c38c8afb152e0614452419983322642102ccdf041207b406e817b08ee034429a820507060e761d4839c8707113c60f8144840b00f410e80c70e322bec54b817f15890376298851d08f102ce102803f01ba204c0598816845308a41c144e38f7e014a1cec15700a50e3619a856686bf0d7c35b43518926149203bc07701120d440084281898a030a0dbc281036d0d4e1c68659073a138c1a944e9826a208a273cc1f046e0f4a269c4070b850c7e25d8ca10dad048e2228123063d13462b884f50c4500e627d83ed0071058e25b8162899b135465244b186861f0a0dec699037912ae3a983e70edd0f7e1f6874c837b1d2c1ef874c83171244157848c829b133c63381bd029a189a048cbe103162fb4048449585620ad41bd448387f20f52233c4b90c350b9e1f682e6860f090c23341d583aa116207ac85f060e08d407a40bb880602ec340448184b2125423a446586d61c6413a872688c70e7c32b4461909a2a1a223c30f0d02007c035430f861e1a9221ec1e90de110be24a884e82df05bc24a87a2882f14fc0fa824c8073090c01c43cf8da6085439542ed85da0ada131c4c3001a098c23b42bb8f8a0aea1e6c4fd0e9d038607080d714d2306c50243278782303c19383a68783180c0438832876b116c241414d866e05321d9c72307ce1c721aec35d0da50ca61f685fc86430c8407380dd10350c8641d80df13810b46168832901ae0c821d7c0db13f90e5e1bb822485bf02240be426585be099440742cb872e1bc2122c6f7059508961128244874f21bc0a984588597268453080e111410a461d3829105950e9e59f889905322d02148c29f0522226a1d1c6fd04361c6a035c68100d601d407d439784261caa1cac0890a5d0e4622d84810b5e11921b8c4cf08790dbe38c80c71699002e285800a86d71c0410d871e86cb133c21e839509aa1eba1b0c361052a0a8445e4361919a0a645b5435f8c9a0624330435d82961dc21accb49113e0a5c5a243038606227a165c89f05262d1211cc7b5081a1ec20dbc2cb047106560ca81b686af142c287434f879a27a21a2c65f068a1b020ffc9ed162607fc55b434b88b2114c0558327864e0d32196c9b7118a2342186cbd90919075e063803d03ad0c0e5a4829d16810b7e41280e101b625ba168c2df1312269a0b3c29d02cd09fe0ee826684db100c202826684cb211c413425d82f608f2117c1e700a208d40064125824a08ba129cab901be2742117cb21045e2242126c24d13b2214c0c18a82849b2aac3c18a78848b0094136422b88da05c204bcb6111a2025c14e88c916f1089600480c082ab2f940aa42078fce1fb414787e883cf009401381fc83ab0c9c22941c98daa235a0dec4cf08210496092888f052a222a092c299024906860b281a0833b2f843424147828e089461e40a981520d3a0b9c4d51679059e1498a3c82c713f42ff85db0482118c27a857082bb232c3a4414d8bae2ee442b83030f59042604085110bbd041e39f82430e99041631283ed07ce1e6a076c16b098e2f8c30883cf001903ae128826300190336308869719bd01fe12e861119be0674132400587a205045de400380060e8c3af800307461c0403f800500060ed41d180cd0722141427c86e70e62096418387570a2e18240ee86c907ca)) (q (ReplayFast.packedGroup 6 0x29c523885d004a00bc4c382610226019c263809b04a6014417a85370896055a028c06704c217cc60b402f824a2172012c019014e291c03a80250246261a012c11302a6021c09b82a704a5006649380a7148e02ec09a8a230116274400c8ab110ba094c06b898706ee00940588139155e014403d8107005e024c06080fd06ea0f1455240bb811602ec129885c8177014404589d1005e249c04980a7148e01d442e80d7130e309c5578153104619f407e81150872112c5118537157602c418a8375154a074c0d4819080a3029c523885d00f201444e8808b814e306c523405180a203f400c8ab110ba035c4c3880906ee022c41a87fc81170acc42e89271566022c2bb849d046a11ec16e8ab4811711b43fe405180322ac442e80a7148e2af402882b300f3306c129405180ea21740538a4700a22e641294051957a01d400c8ab110ba029c52387fd08da0e5c4c380d71732274200cc105124e0b8411d8337014e291c00c8079184e014203cc0a7148e041c42e82e100f2065c620855f0b1e182c20f80a080f3029c5238c27155e041c42e802d0126010c03a807901fa0c6c2ab81ef03821584097812d13a231ec5114079814e291c6138aaf020e217401682e10126010c03a80790b5a16ac2d081ef0382074c0ec856101162a9455f812d15760b1c51180f7156901e6305841f02a90146557804d009e01445118aa5060a083432e401990ba249c55380790b2a21745538927003201e6170855b054613940cb819b01762afa00ccaa710ba0b8400c80a7148e166c4038185024a05b45598c1b04a60abc2728079157d05b6113831304f219cc13b82470a1a116c2cc85e309ca0ed2092c0a70246291a083c317062a2afc36f8aba814f052406884a680eb01d408380a7130e2174091c0d70245029e0fc80a70ff9048e60d89d0820f034c2534105853a217205dc1df1549024627d84b70c2d01f622e806504e20cdc0914017876601f400b84ab012202ea070c4db05f102ee0c4805f899e14a4296820f04f61634278805e812b07a40d0405f8c5e319a00bc05f002e212426380950d8d005e42481bd0d8e005c006865500fa005c26383dd0a520244285814d095501f637f83e70e09017e42283df0e7d005e05d878f098a1c3c02f844d0dba05d4048801680bf02ec3c783dd0d8e26ec03e86970d420d24070805f04d10386119816b098a11cc28e851b0249017e02f816d050102ee38780910a1602ec31385d7108a041408388568177319c082409184360eca040c08103b20242040c49f037500ee05d80e0801b00340b585de801b00ec40f804d00ca0204006830b034713fc07d40818a22020201dc16b0075066605e8380832b12bc3ed414f962e2c3c1c28b14828711b4133401180221aea08cc40d06a5040620684290b9103fe1de8433068e0aea07cc4bb0dad038e0c083b481c312fc36b40dd8a16160c10140c797023082062c7e112620a5c49a400d82da0032061c893079220b205dccc1128102ce1218444815b0f8c16140ab842e0c7a051c393081a0f9c1aa85c90a76189c31685b30ba21bcc654409f89fa16e2047c259006d01de03b87a9013d020e00f81b502e101e62428c8c80ef0c4416d860a80e306d4187406d9802138421b84de80a7014c4b2806d0f0a038c408406d92ca1fd43fc406b86421f02008c841010500261048011001207d4249806d01b900260fb820900c60464008800900d600dc0ee848b0466087c0068b9d0f16008405d406b8a420772004c1f5001100a60d881ec80130044004848b005208cc3318071050500a60148011001208740358069132a1fdc01f8241116101ae6048179061900a60088009043a1c64245802902f201a654a8af9030a228a014c48d047a0ccc5ec400983ee018c06882090a3a1484004826d04fe14dc4be88750602064c06280b280130824290851d03ee018c0348009075201dc035821d005101ae192834908e22e2c17f80ac80530c0c4c589950fee0904258400983ee018c06880110412147429087f307fe01a4242848902320874004802912fa21d40068193036e07940a78c4700bb0bfc22c400987fe13240048325182201741a6400987fe2e74459844f10de0cc420e828312f20024047806b05a20e8a03bc71900ee0874549889f02f206045604069841214840fb80d10166087414889950fee01a412088ad01c226aa031c1f500c501c60448bbe80c707dc03182090a420344132831d177e0972036c475091e2efc0f18089054e1152031c1f503ee082403185230a6615040ab837d01a2138a031c06d02ae03440fb84e302ae317403c806280db07dc08080d100da08a45df406d841207dc068851d0022124c10e807103da02ac0c9806d0a6a132405182ff0189028e3c483a7089e11f422b8c0f096a10d2036c1ed0202034429b83fd09c601b4062407182020344249807f04ce02ac06180c70a6a01c41e0852b0145031e5c784e2818705145ce80f9064e14d406180c708a20e3460785730505031e18e8b950371031610e8069033201aa059c21d01571c6403540a38166014a03bc719043a2bdc5498185113d01c60f68c31015601da008c01100e207dc08c4071802201ec068807100960134104815303ee0994290805312ca03fc31a40638e320874031407980a601a610e806907420daa035c77f00d3) (ReplayFast.packedGroup 6 0xdc4355869b0d5a0d9c1b182e6809f011402385bd145a0a3c415868f01be0714517403180420434241402187fe15042298cc9077a16f200fc54112fa0ffc0398043008e007c3c388ab0a92158c01083d1127231ec47f8023871619d2010c8ab0a92158c2a08043008e1b6416a86b5125e24d4227828f077a0714347401f8086012400f87f30356248c0d4893f008601240c287ea803f1fcc0d581a9008a010c00f89111216076c0bf890c803f068c07983d1044231ec2a0897d065e076c2a4804309221a0c00f8675004204ac484402180860e2c4aa8539128d007e496896308fe254a009c54100ba008401180c90086011c00480d103fa05c40c9801f0fc223fc06b8012804701743f983ff0a82010c02380310cca00240fe8525088e11ac0b880830046112421c87df173a09ac06240318fe6017433284c903ba013c1ff8541011602e41428031014a048463081448063047c01881448173036405280b881b300f402480430026252c4ac895f06ce0dc2052c3ff0a82043445981d50149013e08e8266804301741ff85410f3a0ef402780d90d5e03940108621021a1162010c3ff0092010c023812102a224cc3f58c9d004224a40c1893e81cb0ef42a082cf046a153422740d98f3a013c0828683077a01743f983ff0086011c072811f002631ec07f80d9126e063c0ad85491256258423f895081b3010c08580d91201042e1b3866c81ff0124021895901b22412072c3bd008a011c07f810d017209f44b88a2f01ca20aa07fc3bd01a2014a05cc0450092042a027c3bd0f3a01743f983ff0a8201140248347009e10cc43a80b901fe043417b810b947e20c4072897281ff047c18282d702a60a6a05cc03d0092010c178830112ae257c272893e80bb1fcc2a080ff02820ef405c805d009e0bc408584a2828303fc05e87f30092010c023811d04ce0bc41808193126504762a084690012149207fc0ff02820474087866502ce07b40aa416782ce00fc0248043008e081c3f587e1064608c41a641678092010c023854912661fac0c78183125105560248043127624fc3f182930a9224f208ec3ff008a010c0238155023a243c3ee8151031e008448681831221055607f87f300120114023815504fa28920aac045009228d20a0c0ff0fe61504022804910ea0504004815502ce0bdc51a416787fe0114021811d094624543ee891108922e740b3809282ab042c0878c7b02aa0ba40028cc882ab012402189210fd6036c482414190ea0ffc02e814102161164175818080bb0ffc089805c828301140218919122a1f74488829f012503fe1ff85410f3a0ef405c8347009e03fc43782b70c2a055205cc541077a0ffc05c818d0312042c22c8453030205041e88bf6831b09842804189808a010c08e89190fba306c06f88fa8303012402189591242039c3f5416d8092010c02387810b4e12a2027c3470f1101364c789dd01ae21da017c21d005d00d601a80708097012c027804d039e251431d4155855a16da0a9c249080a0b341768680825b086c1e1411985be0a22054c8790011024e0f486e080f30854206807901260e7c23340938296107c049807905b20dcc19f80fd031a1f22049c21500f20b6425c833f0232135c26a841f0a1210341f580930fa60d24146814b0f9610b405485cd064a0c8c2e087cf0fa2102411682c90631046620685090b9d024e26786a901260dcc0ce87d481271f5c3c887d280f308541f5812d00f20854049877507d6103428484af099e0f34354409380f2085408c80930f6e054c43d409380f205541f58ccf0e660d0c1cd80930ee901e60aa807902da054c2e4416d84ae0566267843e80f3064410d83eb00f20d0c1cd80930e1501e61f5814b00f21cda0aac155042a0fac3a0812d825a05b20aac3eb02aa1cb41a1839b01261d120aac1550e8606040ac81888323054c5e6418991721cea0c0c21502320fac3cf814b00f1056610a83eb072605640b6c5cd08c505662d988c306d212b434a411987d604620aac6b302a718b42e88462825b13ec5d041258932213a07ac58501e9048e10e811780122ba208ac21b0d39041e2a083b90012149a082c3b903b904061dc8526803722e400d40ff8f3a03fa013c027045503de292879d0011006e004801a80bf086c02f40c18306006205dc9e7110a035c4c940af8926213a053c8770a42221204dc21d110d02665ed80d28127133c080408b8926148a03ec6c5110d00d60c0803480f7133c20284c700f901e61cf840d0855017e0c4805f0aa901de0ba801880432fec0104075912e060c57a40718f1a225a033c17b0031014645183af14c500ce0b581ec805f20bc527402588f600f2010cbe7039900660538a4710ba01e40538a4700322adc224820500322adc15a80a7148e112442e880701422a9a00cc0750042029c523802502a6029c523813713a2006442e825301ae112c4c382611706019a012c0a7148e055c010c019014e291c03a8113130e217406b89d1026e056400c80a7148e044c4c3885d01ca2ae408b8075089614dc0128ab10042187418081f30ff9009600c80a7148e04345118113130e21740728ab908722aec225841f004a2ad41e48076804b029c5238019022e14dc42e80990226261c0868a23015e03f40128ab3062600cc17b827d00e22a943fe8375184e2aba012c019066e))) (q (q (ReplayFast.packedGroup 6 0xc3b8408980061d1a03dc0030ef901e6001870c80ef000c378406180061b4a022c1e90ddd00e61048ae8803b12f4183401b816e32f41cc80e880030004081801d0eb6006c39e800100f21d7c22e84cf09ee011c12d803b048602cc4a68503067e17543ac8b7d0f3a1c7c3ae820b07950076000810300361cf401c8759067e007403c80af024a00240bd8701043a03441a481fe8073007426287f300f1007600e80008037000400d801d8dce084c38f401b80361d6c00e80768037000438f810304261b9c03d875e8003006c39e80010eb601e401c804508661e7420384410eb9011600d873d007200bc000875b096e13ec00b854b0bfe174c02286e712821d7a022c4c7030e1d7a01cc0010eb6006c39e84b7008e00e43ac834300c200ec00b804480c31d6403c8009008e10041d8803f112a224428d888f172e210c05f8876807301e400480470eb6150401c8101007500e625b8241075a0f8402a85b50e3e1b9c04a875e803700043ad807900361d6401c8047020e00ec3df83ed02c500e603c84fb0f3a1d7426a80390e02136401d85d904b60744364401b867e0fa4000875b096e13ec2ff85510d461d7a000c75f00f2000445c801b008e0024364803f01121cf426180608113011c19e83f10f7a20da000c0790ebe133c2578671007613f403b873d07da027c2f4855100021d7424980af00e602fc27687588003004c31384cf095e049c0568cc5099a324c22181cb058207ac1a08133000101de03c875f099e01dc00686e703da02fc38f80890eba038407c408984ae124c0048af280c31c0403c825f089a018203cc0030ec10186030875c80ef1d7c26780ed007613f40ae86c901561b9a017cccf00061e84017840104aa0662017c02f082a192c104835d02ae2962017c0770b0a0edc001820906ba055c017407784aa1c4a00fc003003d01860bd807680ab1c0c3ab80cb00aa011c01f800901a2206202ac05500f21e7403040798eae1d8c38182bd0e4101ce2a080f680df0cf402340658482011a030c7030ece04b4390405d8d96337a02ac0030ed1008612d86d300421dc403c87608043096c36983b7004203d43b4404f808e00fc417809a808f1bec2858055008e1c6410e805d015e1ccc39b804f1039017604981ed022d015639a847b0df605d40048066809f013c262873300aa1c6439b83570df5015638c805502fe1cdc06e86fa80ab1c6425687370df6133c28585fa809f07b404987190245011e0018738808b09041d284d08087260406b849b017500ee01d80430ea100ee0248045009e1d3c3a986ff0a16011c397845d099e13dc39d83fd00aa00ec3724055896e131c3fb814c809f011c397804f0e9a0d0c37f850b0ea606542068748809f15040048350808f011c024c0030ea9011e02187510f3a01163a686ff0e920af438e40438dfe1fdc1e14001800201ba020c40b081e1c5a018c0a71101008e43488bb08fe235a010c3c7116a007c077821507ca1ddc3b0835b0b7e024200fc09d011e007c65585ef0c9a18e4358869f06be015200fc01f04b2027404788a90572192c20a835d02ae10f40f68a4c803f09640e180230c9609640e1808f013a007c0fd835d02ae10f43ca401f84b2070c01183f5080e0f4c0188239013a0b34348808f003e0afc240877b0b16117c25285e1011e02741a280210c2d00c61fa8023080e0f4c15f82590386023c04e868910aa12043488239003e1dec2c5845f094a0d140108c5080470964047809d03f221542408691003e162c3bd8507011e02741a286a90d1a0086047809d00c20d740ab843d03da1f1a00fc59f0386190a009c4af0b21000602480470002181c5dc801e80032f440248047000215f42f0801e80030004009863f042e010c02384bb03d20692009c045009200842f885c500260bbc33a4013802619da000c0010c65004e00986870cd2000431983f109661a2c0248043008e12a4267816d0be219ec2d4854107e60b8c17289bb0cea0cdc19e81c50cfe1424227845d09a5004e3458049008e0fdc2638c5f0cf61a1c25485e90c5621ec33a40018d16004c00080450c7e196c33d8651042608442c6862f0f7219d2010c049008e007e25486868003008c010804f0946010c02480471266007c4a48b810001007e024804f0086008400f803112bd007e01080430092013c2518023003e04f4482805d12b619d41c5894f0082010c0248047181a24ca020c043009212144ae403180ba00c2011c01f0042013c02e804300920224251813d120a256c5e3894900820ccc011894e808301240218040809f017400f8021009e1e1c03281bb17b603ea032c04700861e1c09e88ff12722e440118562809f007c24f84ff0442068c02e8021008a010c48d804f1239017600f8414809f14e4489404192be00c629c895a803f007c0108041010200c41668169021100c6024804312be133c343401f803e19ea010c67b00ca007e334816d0d0d004e0228049008e15041ff80130fe6007c0da81ad004228ac087810d149200c457380e710e100c61de800903f900863f981ad0a8225f41ff8073008a011c2a480310db20b5416986b50042021c227810d01a60ef45148a27009e26e2018c54112fa15243f981ad00e60114023803107a2220c20980d3137228a40238045144e013c3ce83bd038600f45178a310712) (ReplayFast.packedGroup 6 0xa61dd8002804f125c00140258932000a010c51f000500761dc8002803307ec002401580060eec004c0090009003e00987bb06f5003623e813b1871001610e8019000a003406889e8801b000c00a800d0eba003c002839f0072032c58a80b5077615bc38a4019802a003400e876c802b000c0078005004d003e0078bbf043a0014443800f00320054586807d1862302458988c10051005600a821d000a221c00780dd018a2c3c5898b19186212240608ae8802b001410e8887004200545874021801e05f400c821d000a221c06c8b13186201f200ac7bb11920054586400d801a0874007847b02fa00640028b19093a1184019807c801b11ec00780050042009400684df072a0cd4199814e801b00940108005003a00ac006814706621fc458a8a4f01ce221a006c47b004200940158237001e00140068c7b00b628cc5888b17079202ba006c021004a00ac23d8005001a2c544f48387162d0036007817d003208dc00e8223027e04e4057800d16662ca452c80e7018500ae007847b02fa0064002801d10c6016c0a3802a804b003c23d817d004a034410e8019000a00dc43140258042003c23d8005004a137c04383350666034c4358b16804b003c23d802c80430094010402d872a137a010c0d1001e11ec0be8019000a00740168021007e2c6c4fa8131006900fe00c847f007e27ac01ac07101b600d201fc005003a04c41578b188043003c23d817d0032001400e81470042218c1988b190fe20ab42b4402d801e11ec0be8005003a00b401b8021007e01045998b39084e0ab459640418846109459a82ad165500fe007847b02fa0064002803f055a010458b8421162901060078b81044607c409c843b030620e201fc00f000a2c6452d8139044500de00282af0afe2c6452d8c27101100b6007847b02fa0064002801d02e62c8c0108863005a0ad40388035084a2c7c23f8b30806b0014431803514a6309c66c403588fe29746138074805b006431e8423044604e4529847f14b900ae00c863d16460e1c453402981b22c3a013c497163100863ae83c30e2d00560628b12801f021400e821d0f660014055400d816605d402040058006001410c800d007e033424c81ed009620240b7817a801b00140248cdf019a1844075801d13160d24006888e800b000c00e898b000a0dac05c800f007e2254448851b004202f401b802b101a0f5c201897d0236200411781e70656065c61a808300520d2440c804d111a168c3f2888f025e071c00a86128043001401f801d13161afc0ab814b1071003e00e898b000a0dac05c83bf007e2242006c0a5074500161b58003000a125c393801d13160e7c033817b001a000c24b88210ffa0abc4578034801b000c068849702f6019c00e898b073e1c9c10c800d099622bc29f83bb01461fda006c00d0a7e01d4157847f19b21e32006c01d191202845ed8c0903da003c0d785790836065c15982af056a11fc0068559084a2c7a002c005133a03444f980d7112900161b58995003a262c10c80b50042009c05e80170fee0e6416283550b6216fc2dd856515c21be4206820b041a073c59c835b0652193c0878111015a001461d83a3095a0c22013c6bf003a262c0a5801d02ae296a010c1db13063224404401d800615040108003005a00742a0836b017600fc44883b90fee013c4ca8065112a22240138b830285013e016803f003a05ac024c1ed132207a443b402d843a00b401cc0d1069d00b60fc801d8006150400e8021877a149a00ec0030a8200841a88527077200743fb8995007e0194425888902ca099c5c18990803b08742308179003900860108465007e222c08c828918121ff2010c21d0fb100764438a87030a2ba2009c0030a66149c0fb837f080603441fd815706f2014a005c00306f614cc1bf81f70a4d000e00580030026184402e4013812a07b41048093090d000e001821d0026002c01780930942018c58c401380160f5c05e824e8007000c0058089011e0084053806f088a01ea006c0d310cd002e01d808f00f6002c26784fd009202740098627022a01e2005c08f005a024c10e803b00f213f402b800d0112002c04a81ed0071002e04980590786027c285800b0a7a18ac2a886270bae1044037842f09d6000c0bf801c801b142c045802d00be026c263800d0006013c03d405f8a16161c02cc4cf00f5015e0498079007613f4048821d07da022403d805f099e01dc0408209163500b6257807a801f2c5456f800f025231ec0678a3916660834391840d0001003e448802d0f9a05240ab882301fa04d409b8a3913de069c058820d01e2044c391857512861574007808d00b2015c1ba83e90982067c19c81768167103c3ae405581661a9c02a40ab81a615ea045c3ff01161014055808906da01ea023c295008d0376149804681b30a5c02340c98532011a062c29d008d00fe01f8046817f0a8402340bb8742011a05cc39b008d01561ea805481670f6402a40af87b60152056c0f300a902ae1fc8054812f0fcc02a4061816a025a00fc8b9003d013e257814c80930184024802f009d018604483f100c1012603083ef0091029e11f8046814b0cec023404f8412013a001c0030eed013e001804e8043000c010409f80061dea04ec003079d026e00182ca812b000c21e4093800620ba048c0030d19023e001872a8117)) (q (ReplayFast.packedGroup 5 0x1d740048007006a001438480030da2006c1798149009d000e00180050ee60d541cc800b0e8613cc3bc4007800a1db4002800680170004015800d008a07b410e872715ed001e005875c800b001400780130a0e135425b800718ee17dc2fc85d70bb2038c639400783060614003401380061c1a007c005001e05d426a84d90bb217e425b8007030a31da007c003025a1c92002c00f000a00ac00040058012001401e8009002a219400988b7000a234c23f84cf0ef10056004800503c220f400a4013801200140bd80030012001413980170ee6004400082a9115a090c3a1801903da031c6048bdb115e004c024841902bd00660048005002200c412680450032003440580b70da1005e004800310ca00140ba8707096e00fc283839111a60584457824c802b227c46984d50e4d000e00180088017002c0294005800a0132009c005172d00364be8005805a0002001c0250003087400080d1001a02d4002800900c20994001801500da0284393804300460aac0e44001800a003c00080d3010a2f6c5df883e8003000400680110026032c4fe40138016005c0098704802b000c0bd400f8016003c01d4013871e03546364011801600ea007c39900010036002800b0076003400780010146133c5e7400f801600ec2b78000801b08744c5870507861db4001800d01320142006c0690032268a005c00b083e003c00a8009001a33540ab400f80160084004801f006e00a4017801306f608ec007804b132a1c9c1d184bd09aa172431385d71051003e00480d1043a0dac014806a80170024005898b0082002c4c583fb001e125401c400f8016262c00e83fb001200341bd400b80020874005800f00120344017802900660ab41b98010806700a40108032801f003c02082b10011003e00e8c688017012c10e80150006002c006800f008d012e10e801501a201aa01cc02107f6007422c40218072008402b403f899e1c2a006c00d00260df2006c24b0006003414582a5185e00fc60040058096001201cc1f7000900ae100800480430084002400d8012092c006802f0026310c02a400d801200bc125801f001a09bc01780390de9003615881dd02ae003401f40038006009c00440038056000c3d98c01001213745df818a805700cc01587b3180213743cb40578a660df2029c03b02b2028a027c407081e025c0158452808f014c02780bf008e226a029c89d168603245a4404f913e03645a2402d805a0012001c073000500c60188002809b2ed4001404b8152000a024c07f000501065d48002807f153c001403990f2000a01bcbb7000500d61de80028067148c001402d8a3a000a015c5410005) (ReplayFast.packedGroup 0 0x48003004e0002001c011000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17763 : (runProg 6 (evenMask 217) (s17763,get4 s17763 0) p17763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h32 h52 h56 h63 h64 h68 h76 h84 h89 h90 h94 h96 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17763 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6738 u28 28) u68 68),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1361,Z7266,Z1361,Z1361⟩,(R u126 Z2391 126),Z3835⟩,⟨⟨(R u71 Z328 71),(R Z6835 u68 68),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1803,Z7515,Z1803,Z1803⟩,(R Z2634 u52 52),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨Z654,Z6909,Z654,Z654⟩,⟨Z1969,Z7713,Z1969,Z1969⟩,(R u57 Z3020 57),(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107)⟩,⟨⟨(R u20 Z973 20),Z7088,(R u20 Z973 20),(R u20 Z973 20)⟩,(R (R Z2187 u105 105) u122 122),Z3572,Z5656⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6759 u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z7292 u52 52),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,Z2459,Z3878⟩,⟨⟨(R u71 Z362 71),(R Z6853 u68 68),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1836,(R Z7562 u52 52),Z1836,Z1836⟩,(R (R Z2718 u84 84) u120 120),(R Z4554 u107 107)⟩,⟨⟨(R Z704 u94 94),Z6940,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u7 Z1996 7),(R Z7750 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3117,(R (R (R Z5513 u32 32) u93 93) u96 96)⟩,⟨⟨Z1088,Z7142,Z1088,Z1088⟩,(R u12 Z2251 12),Z3663,(R Z5754 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z6788 u68 68),Z194,Z194⟩,⟨Z1726,Z7398,Z1726,Z1726⟩,Z2491,(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R Z6870 u68 68),(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,⟨Z1874,Z7601,Z1874,Z1874⟩,(R u62 Z2792 62),(R Z4977 u93 93)⟩,⟨⟨(R u71 Z746 71),Z6988,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u56 Z2046 56),Z7772,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u126 Z3302 126),(R (R Z5602 u32 32) u96 96)⟩,⟨⟨Z1129,Z7193,Z1129,Z1129⟩,(R (R Z2292 u76 76) u107 107),Z3735,(R Z6013 u68 68)⟩⟩,⟨⟨⟨Z291,(R Z6811 u68 68),Z291,Z291⟩,⟨Z1756,Z7458,Z1756,Z1756⟩,Z2560,(R Z4416 u93 93)⟩,⟨⟨(R u12 Z557 12),Z6888,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1937,(R (R Z7650 u28 28) u52 52),Z1937,Z1937⟩,(R (R Z2877 u117 117) u127 127),(R (R Z5235 u32 32) u96 96)⟩,⟨⟨Z864,Z7033,Z864,Z864⟩,⟨Z2136,(R Z7813 u52 52),Z2136,Z2136⟩,Z3382,(R (R (R Z5623 u32 32) u96 96) u107 107)⟩,⟨⟨(R u71 Z1172 71),Z7243,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2354 62),Z3784,(R Z6719 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6743 u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),Z7273,(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,Z2402,Z3860⟩,⟨⟨(R u71 Z332 71),(R (R Z6840 u28 28) u68 68),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1816 u107 107),(R Z7524 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2649,(R (R Z4462 u32 32) u96 96)⟩,⟨⟨Z665,Z6916,Z665,Z665⟩,⟨Z1974,Z7723,Z1974,Z1974⟩,(R u63 (R u57 Z3030 57) 63),(R (R (R Z5438 u32 32) u91 91) u96 96)⟩,⟨⟨Z1032,Z7100,Z1032,Z1032⟩,Z2198,Z3591,(R Z5673 u107 107)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z6764 u68 68),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u1 Z1666 1),Z7336,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2475 u64 64),Z3883⟩,⟨⟨(R u71 Z369 71),(R Z6857 u68 68),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1847,Z7581,Z1847,Z1847⟩,(R Z2743 u61 61),(R Z4598 u107 107)⟩,⟨⟨(R u7 Z714 7),Z6965,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2013 71),(R Z7756 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 Z3191 62),(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117)⟩,⟨⟨Z1106,Z7147,Z1106,Z1106⟩,(R u12 Z2255 12),Z3677,(R Z5779 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6794 u68 68),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1739,Z7428,Z1739,Z1739⟩,Z2498,Z4226⟩,⟨⟨(R u12 Z500 12),(R Z6875 u68 68),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1897,Z7607,Z1897,Z1897⟩,(R (R Z2821 u117 117) u120 120),(R (R (R Z4982 u32 32) u96 96) u107 107)⟩,⟨⟨Z758,Z7003,Z758,Z758⟩,⟨(R Z2077 u120 120),Z7787,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3321,(R (R (R Z5608 u32 32) u96 96) u107 107)⟩,⟨⟨(R u7 Z1141 7),Z7199,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2310,Z3756,Z6329⟩⟩,⟨⟨⟨Z295,(R (R Z6816 u52 52) u68 68),Z295,Z295⟩,⟨Z1760,Z7464,Z1760,Z1760⟩,Z2598,(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z6892,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1952,(R Z7688 u28 28),Z1952,Z1952⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z5239 u32 32) u96 96)⟩,⟨⟨(R u90 Z907 90),Z7044,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2157,(R Z7825 u52 52),Z2157,Z2157⟩,Z3388,(R (R Z5630 u32 32) u96 96)⟩,⟨⟨(R u56 (R u20 Z1195 20) 56),(R Z7248 u28 28),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,(R u62 Z2362 62),Z3801,(R Z6724 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6749 u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1470 u25 25) u61 61),Z7278,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,Z2423,Z3864⟩,⟨⟨(R u7 Z337 7),(R (R Z6844 u28 28) u68 68),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1820,(R Z7530 u28 28),Z1820,Z1820⟩,(R (R Z2665 u113 113) u123 123),Z4475⟩,⟨⟨Z685,Z6921,Z685,Z685⟩,⟨(R u7 Z1981 7),(R Z7735 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3034 57),(R Z5457 u91 91)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z7123,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2242,Z3620,Z5712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6773 u68 68),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z1675 1),Z7342,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2481,(R Z3939 u107 107)⟩,⟨⟨(R u1 Z398 1),(R (R Z6861 u52 52) u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1856,(R Z7589 u28 28),Z1856,Z1856⟩,(R u62 Z2777 62),Z4644⟩,⟨⟨(R u7 Z723 7),Z6975,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2021 71),(R Z7762 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3201 126),(R (R (R Z5589 u32 32) u96 96) u107 107)⟩,⟨⟨Z1115,(R Z7156 u52 52),Z1115,Z1115⟩,(R u12 Z2260 12),Z3707,(R (R Z5812 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6801 u68 68),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1744,(R Z7445 u28 28),Z1744,Z1744⟩,Z2502,(R (R (R Z4319 u32 32) u91 91) u96 96)⟩,⟨⟨(R (R (R (R Z543 u73 73) u76 76) u91 91) u107 107),(R (R Z6879 u52 52) u68 68),(R (R (R (R Z543 u73 73) u76 76) u91 91) u107 107),(R (R (R (R Z543 u73 73) u76 76) u91 91) u107 107)⟩,⟨(R Z1920 u117 117),Z7615,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u56 Z2828 56),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨Z799,Z7018,Z799,Z799⟩,⟨(R Z2081 u120 120),Z7799,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3335,(R (R Z5612 u32 32) u96 96)⟩,⟨⟨(R u7 Z1148 7),(R Z7217 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2336,Z3762,Z6661⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z6823 u68 68),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1764,Z7483,Z1764,Z1764⟩,(R (R Z2607 u113 113) u122 122),(R (R (R Z4433 u32 32) u96 96) u107 107)⟩,⟨⟨Z620,Z6896,Z620,Z620⟩,⟨Z1956,(R Z7694 u28 28),Z1956,Z1956⟩,(R u57 Z2939 57),(R (R Z5245 u32 32) u96 96)⟩,⟨⟨(R (R Z913 u81 81) u84 84),Z7056,(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨Z2162,Z7829,Z2162,Z2162⟩,Z3439,(R (R Z5636 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z7254 u28 28),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,(R u62 Z2368 62),Z3808,(R Z6728 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6754 u28 28) u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1553,Z7287,Z1553,Z1553⟩,(R Z2451 u127 127),Z3874⟩,⟨⟨(R u7 Z341 7),(R Z6848 u68 68),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1827,Z7541,Z1827,Z1827⟩,Z2706,(R Z4518 u107 107)⟩,⟨⟨(R Z699 u94 94),Z6928,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u7 Z1990 7),(R (R Z7739 u28 28) u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z5509 u32 32) u93 93) u96 96)⟩,⟨⟨Z1077,(R Z7132 u28 28),Z1077,Z1077⟩,(R u12 Z2246 12),Z3644,Z5733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z6783 u28 28) u68 68),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z7358 u28 28),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2487,Z4116⟩,⟨⟨(R u90 Z483 90),(R Z6866 u68 68),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1867 u68 68),(R Z7593 u28 28),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u62 (R u56 Z2786 56) 62),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),Z6979,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2032,(R (R Z7766 u28 28) u52 52),Z2032,Z2032⟩,(R u63 Z3231 63),(R (R Z5596 u32 32) u96 96)⟩,⟨⟨(R Z1124 u94 94),Z7176,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2280,Z3715,(R Z5864 u117 117)⟩⟩,⟨⟨⟨Z269,(R Z6806 u68 68),Z269,Z269⟩,⟨Z1752,(R Z7450 u28 28),Z1752,Z1752⟩,Z2506,(R Z4342 u91 91)⟩,⟨⟨(R u12 Z550 12),Z6884,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1924,(R Z7628 u52 52),Z1924,Z1924⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z5040⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z7023,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u57 Z2093 57),Z7808,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3373,(R (R (R Z5618 u32 32) u96 96) u107 107)⟩,⟨⟨(R u71 Z1165 71),Z7224,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2346 u105 105) u125 125),Z3778,(R Z6713 u68 68)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6831 u68 68),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1788,Z7497,Z1788,Z1788⟩,(R Z2612 u122 122),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R (R Z650 u73 73) u93 93),Z6900,(R (R Z650 u73 73) u93 93),(R (R Z650 u73 73) u93 93)⟩,⟨Z1961,(R Z7703 u52 52),Z1961,Z1961⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z5418 u32 32) u91 91) u93 93) u96 96)⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u91 91),Z7078,(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,⟨Z2180,(R Z7844 u52 52),Z2180,Z2180⟩,Z3519,(R (R (R Z5643 u32 32) u96 96) u117 117)⟩,⟨⟨(R u90 (R u89 Z1322 89) 90),Z7261,(R u90 (R u89 Z1322 89) 90),(R u90 (R u89 Z1322 89) 90)⟩,(R u126 Z2384 126),Z3828,(R Z6733 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6739 u68 68),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1363 u25 25) u28 28),Z7267,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R u126 Z2393 126),Z3854⟩,⟨⟨(R u71 Z329 71),(R Z6836 u68 68),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1813 u107 107),Z7518,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R Z2635 u52 52),(R (R Z4451 u32 32) u96 96)⟩,⟨⟨Z657,Z6910,Z657,Z657⟩,⟨Z1971,Z7714,Z1971,Z1971⟩,(R u57 Z3021 57),(R (R (R Z5435 u32 32) u91 91) u96 96)⟩,⟨⟨(R u20 Z976 20),Z7090,(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z2188 u122 122),Z3575,(R Z5663 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6760 u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z7322 u28 28),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,Z2461,Z3880⟩,⟨⟨(R u71 Z363 71),(R (R Z6854 u52 52) u68 68),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1844 u52 52),(R Z7566 u52 52),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2735,Z4562⟩,⟨⟨Z705,Z6953,Z705,Z705⟩,⟨(R u71 Z2007 71),(R Z7751 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3118 u122 122) u123 123),(R (R (R Z5514 u32 32) u93 93) u96 96)⟩,⟨⟨Z1098,(R Z7143 u52 52),Z1098,Z1098⟩,(R u12 Z2252 12),Z3665,Z5768⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6789 u68 68),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1729,Z7400,Z1729,Z1729⟩,Z2493,Z4210⟩,⟨⟨(R u12 Z496 12),(R Z6871 u68 68),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1879,(R Z7603 u52 52),Z1879,Z1879⟩,(R u126 Z2815 126),(R (R Z4979 u32 32) u96 96)⟩,⟨⟨(R u71 Z748 71),(R Z6997 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u56 Z2047 56),Z7777,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R Z5603 u32 32) u96 96)⟩,⟨⟨(R u7 Z1132 7),Z7194,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2293 u76 76) u107 107),Z3738,(R (R Z6021 u52 52) u68 68)⟩⟩,⟨⟨⟨Z292,(R Z6813 u68 68),Z292,Z292⟩,⟨Z1757,(R Z7459 u52 52),Z1757,Z1757⟩,(R Z2581 u52 52),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨(R u12 Z559 12),Z6889,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1948,Z7663,Z1948,Z1948⟩,(R u56 Z2881 56),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u20 Z868 20),Z7035,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z2138,Z7819,Z2138,Z2138⟩,Z3384,(R (R Z5625 u32 32) u96 96)⟩,⟨⟨(R u71 Z1174 71),Z7244,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2356 62),Z3786,(R Z6720 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6744 u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1449,Z7274,Z1449,Z1449⟩,(R u63 Z2404 63),Z3861⟩,⟨⟨(R u71 Z333 71),(R (R Z6841 u28 28) u68 68),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1817 u107 107),(R Z7526 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z2660 u113 113) u123 123),(R (R Z4463 u32 32) u96 96)⟩,⟨⟨Z679,Z6918,Z679,Z679⟩,⟨Z1975,Z7727,Z1975,Z1975⟩,(R u63 (R u57 Z3031 57) 63),(R (R (R (R Z5439 u32 32) u91 91) u96 96) u117 117)⟩,⟨⟨Z1046,Z7102,Z1046,Z1046⟩,Z2207,Z3594,Z5680⟩⟩,⟨⟨⟨Z88,(R Z6767 u68 68),Z88,Z88⟩,⟨(R u1 Z1668 1),Z7337,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2477 u64 64),Z3884⟩,⟨⟨(R u71 Z370 71),(R Z6858 u68 68),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1849,Z7584,Z1849,Z1849⟩,(R Z2744 u61 61),(R Z4599 u107 107)⟩,⟨⟨(R u7 Z716 7),Z6967,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2016 71),(R Z7759 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z3192 62),(R (R (R Z5519 u32 32) u93 93) u96 96)⟩,⟨⟨Z1109,Z7148,Z1109,Z1109⟩,Z2256,Z3689,(R Z5794 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z6796 u28 28) u68 68),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1740,(R Z7434 u28 28),Z1740,Z1740⟩,Z2499,Z4230⟩,⟨⟨(R u12 Z503 12),(R (R Z6876 u52 52) u68 68),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1898,Z7608,Z1898,Z1898⟩,Z2825,(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R u12 Z771 12),Z7010,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z2078,Z7791,Z2078,Z2078⟩,Z3327,(R (R Z5609 u32 32) u96 96)⟩,⟨⟨(R u7 Z1143 7),(R Z7200 u52 52),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2316 u61 61),Z3758,Z6337⟩⟩,⟨⟨⟨Z296,(R Z6818 u68 68),Z296,Z296⟩,⟨Z1761,Z7465,Z1761,Z1761⟩,Z2599,(R (R Z4430 u32 32) u96 96)⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z6893,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1953,(R Z7690 u28 28),Z1953,Z1953⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z5240 u32 32) u96 96)⟩,⟨⟨(R u90 Z908 90),Z7048,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2159,Z7826,Z2159,Z2159⟩,Z3390,(R (R Z5632 u32 32) u96 96)⟩,⟨⟨(R (R Z1229 u84 84) u96 96),(R Z7250 u28 28),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R u62 Z2364 62),Z3803,(R Z6725 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6750 u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u62 Z1509 62),Z7283,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2431,Z3866⟩,⟨⟨(R u7 Z338 7),(R (R Z6845 u28 28) u68 68),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1822,Z7535,Z1822,Z1822⟩,Z2694,(R Z4478 u107 107)⟩,⟨⟨Z689,Z6923,Z689,Z689⟩,⟨(R u7 Z1984 7),(R Z7736 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3071,(R Z5466 u91 91)⟩,⟨⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R Z7126 u52 52),(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,Z2243,Z3632,(R Z5713 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6779 u68 68),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z1689 65),(R Z7353 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2482,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R u1 Z402 1),(R Z6863 u68 68),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1858,(R Z7590 u28 28),Z1858,Z1858⟩,(R u62 Z2780 62),Z4654⟩,⟨⟨(R u7 Z725 7),Z6976,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2022 71),(R Z7763 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3202 126),(R (R Z5592 u32 32) u96 96)⟩,⟨⟨Z1118,Z7158,Z1118,Z1118⟩,(R u12 Z2261 12),Z3708,Z5821⟩⟩,⟨⟨⟨Z247,(R Z6802 u68 68),Z247,Z247⟩,⟨Z1746,(R Z7446 u28 28),Z1746,Z1746⟩,Z2503,(R (R (R Z4320 u32 32) u91 91) u96 96)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z6880 u68 68),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1921 u117 117),(R Z7616 u52 52),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u56 Z2829 56),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z7019,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z2082 u120 120),Z7800,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3337,(R (R (R Z5613 u32 32) u96 96) u117 117)⟩,⟨⟨(R u71 Z1158 71),Z7220,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2342 u105 105) u125 125),Z3763,Z6677⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z6826 u68 68),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1765,(R Z7486 u52 52),Z1765,Z1765⟩,(R (R Z2608 u113 113) u122 122),(R (R (R Z4434 u32 32) u96 96) u107 107)⟩,⟨⟨Z629,Z6897,Z629,Z629⟩,⟨Z1957,(R (R Z7695 u28 28) u52 52),Z1957,Z1957⟩,(R u57 Z2940 57),Z5266⟩,⟨⟨Z917,Z7062,Z917,Z917⟩,⟨Z2173,(R Z7830 u52 52),Z2173,Z2173⟩,Z3443,(R (R Z5638 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z7255 u28 28) u52 52),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,(R u126 Z2377 126),Z3823,(R (R Z6729 u52 52) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6755 u68 68),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u63 Z1566 63),(R Z7288 u52 52),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z2452 u107 107) u127 127),Z3875⟩,⟨⟨(R u7 Z342 7),(R Z6849 u68 68),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1829,Z7547,Z1829,Z1829⟩,(R (R Z2714 u84 84) u120 120),(R Z4519 u107 107)⟩,⟨⟨(R Z701 u94 94),Z6929,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u7 Z1992 7),(R Z7740 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3114,(R (R (R Z5510 u32 32) u93 93) u96 96)⟩,⟨⟨Z1079,(R Z7133 u28 28),Z1079,Z1079⟩,Z2247,Z3645,(R Z5734 u117 117)⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z6784 u68 68),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1712,(R (R Z7360 u28 28) u52 52),Z1712,Z1712⟩,Z2488,(R Z4200 u93 93)⟩,⟨⟨Z484,(R (R Z6867 u52 52) u68 68),Z484,Z484⟩,⟨(R Z1869 u68 68),(R Z7594 u28 28),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u62 (R u56 Z2787 56) 62),Z4935⟩,⟨⟨(R u71 Z740 71),Z6984,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2041,(R Z7767 u28 28),Z2041,Z2041⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5598 u32 32) u96 96)⟩,⟨⟨(R Z1126 u94 94),Z7189,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2282,Z3716,(R Z5961 u68 68)⟩⟩,⟨⟨⟨Z270,(R Z6807 u68 68),Z270,Z270⟩,⟨Z1753,(R (R Z7451 u28 28) u52 52),Z1753,Z1753⟩,(R u57 Z2509 57),(R (R (R Z4371 u32 32) u93 93) u96 96)⟩,⟨⟨(R u12 Z551 12),Z6885,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1925,(R Z7632 u52 52),Z1925,Z1925⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z5209 u32 32) u91 91) u96 96)⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z7024,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u57 Z2095 57),Z7809,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375,(R (R (R Z5619 u32 32) u96 96) u107 107)⟩,⟨⟨(R u71 Z1167 71),(R Z7225 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2347 u105 105) u125 125),Z3780,(R Z6714 u68 68)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z6832 u68 68),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1790,(R Z7499 u52 52),Z1790,Z1790⟩,Z2613,(R (R Z4443 u32 32) u96 96)⟩,⟨⟨(R (R Z651 u73 73) u93 93),Z6901,(R (R Z651 u73 73) u93 93),(R (R Z651 u73 73) u93 93)⟩,⟨Z1962,Z7704,Z1962,Z1962⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z5431 u32 32) u91 91) u96 96)⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u91 91),(R Z7080 u52 52),(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z967 u81 81) u84 84) u91 91)⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z7851 u52 52),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3524,(R (R Z5645 u32 32) u96 96)⟩,⟨⟨(R u90 Z1328 90),Z7262,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u126 Z2386 126),Z3829,(R Z6734 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6740 u68 68),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1364 u25 25) u28 28),Z7268,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,(R u126 Z2394 126),Z3858⟩,⟨⟨(R u71 Z330 71),(R (R Z6837 u52 52) u68 68),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1814,(R Z7520 u52 52),Z1814,Z1814⟩,Z2645,(R (R (R Z4454 u32 32) u96 96) u117 117)⟩,⟨⟨Z663,Z6911,Z663,Z663⟩,⟨Z1972,Z7715,Z1972,Z1972⟩,(R u57 Z3022 57),(R (R (R Z5436 u32 32) u91 91) u96 96)⟩,⟨⟨(R u20 Z982 20),Z7096,(R u20 Z982 20),(R u20 Z982 20)⟩,Z2194,Z3579,Z5665⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6761 u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R Z7333 u28 28),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,Z2463,Z3881⟩,⟨⟨(R u71 Z364 71),(R Z6855 u68 68),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1845,(R Z7568 u28 28),Z1845,Z1845⟩,(R Z2740 u61 61),(R Z4590 u107 107)⟩,⟨⟨(R u7 Z710 7),Z6955,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2010 71),(R (R Z7752 u28 28) u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3119 u122 122) u123 123),(R (R (R Z5515 u32 32) u93 93) u96 96)⟩,⟨⟨Z1100,Z7145,Z1100,Z1100⟩,Z2253,Z3670,Z5769⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6790 u68 68),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1734,Z7412,Z1734,Z1734⟩,Z2495,Z4214⟩,⟨⟨(R u12 Z497 12),(R (R Z6872 u52 52) u68 68),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1893,Z7604,Z1893,Z1893⟩,(R u126 Z2816 126),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R u71 Z749 71),(R (R Z6999 u28 28) u52 52),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2052,Z7778,Z2052,Z2052⟩,Z3317,(R (R (R Z5604 u32 32) u96 96) u117 117)⟩,⟨⟨(R u7 Z1135 7),Z7195,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2294 u76 76),Z3739,Z6149⟩⟩,⟨⟨⟨Z293,(R Z6814 u68 68),Z293,Z293⟩,⟨Z1758,Z7461,Z1758,Z1758⟩,(R Z2582 u52 52),(R (R Z4423 u32 32) u96 96)⟩,⟨⟨(R u12 Z561 12),Z6890,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1949,Z7669,Z1949,Z1949⟩,(R u56 Z2888 56),(R (R Z5237 u32 32) u96 96)⟩,⟨⟨(R u20 Z877 20),Z7038,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2141,Z7823,Z2141,Z2141⟩,Z3385,(R (R Z5626 u32 32) u96 96)⟩,⟨⟨Z1177,Z7245,Z1177,Z1177⟩,(R u62 Z2358 62),Z3787,(R (R Z6721 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R Z6745 u68 68),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1461,Z7275,Z1461,Z1461⟩,(R u63 Z2407 63),Z3862⟩,⟨⟨(R u7 Z335 7),(R (R Z6842 u28 28) u68 68),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1818,(R Z7527 u28 28),Z1818,Z1818⟩,(R (R Z2661 u113 113) u123 123),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨Z680,Z6919,Z680,Z680⟩,⟨Z1976,(R Z7733 u28 28),Z1976,Z1976⟩,(R u57 Z3032 57),(R (R (R Z5441 u32 32) u91 91) u96 96)⟩,⟨⟨Z1049,(R Z7105 u52 52),Z1049,Z1049⟩,Z2210,Z3596,(R Z5698 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z6769 u28 28) u68 68),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z1672 1),Z7338,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2478 u64 64),Z3885⟩,⟨⟨(R u1 Z389 1),(R Z6859 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1850,(R Z7586 u52 52),Z1850,Z1850⟩,Z2772,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R u7 Z719 7),Z6968,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2018 71),(R Z7760 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 Z3193 62),(R (R Z5587 u32 32) u96 96)⟩,⟨⟨Z1112,Z7153,Z1112,Z1112⟩,(R u12 Z2257 12),Z3690,(R Z5800 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6798 u68 68),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1741,Z7441,Z1741,Z1741⟩,Z2500,Z4248⟩,⟨⟨Z519,(R Z6877 u68 68),Z519,Z519⟩,⟨Z1902,Z7613,Z1902,Z1902⟩,(R u56 Z2826 56),(R (R Z4984 u32 32) u96 96)⟩,⟨⟨(R u12 Z776 12),Z7012,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z2079 u120 120),Z7793,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3328,(R (R Z5610 u32 32) u96 96)⟩,⟨⟨(R u7 Z1145 7),Z7210,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2318 u61 61),Z3759,(R Z6553 u28 28)⟩⟩,⟨⟨⟨Z297,(R Z6821 u68 68),Z297,Z297⟩,⟨Z1762,Z7471,Z1762,Z1762⟩,Z2602,(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z6894,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1954,(R Z7692 u28 28),Z1954,Z1954⟩,(R (R u56 Z2902 56) u64 64),(R (R Z5241 u32 32) u96 96)⟩,⟨⟨Z909,Z7049,Z909,Z909⟩,⟨Z2160,Z7827,Z2160,Z2160⟩,Z3425,(R (R Z5633 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z7252 u28 28),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,(R u62 Z2365 62),Z3805,(R Z6726 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6751 u68 68),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u62 Z1510 62),Z7284,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2448 u107 107) u127 127),Z3868⟩,⟨⟨(R u7 Z339 7),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1823,(R Z7537 u52 52),Z1823,Z1823⟩,Z2695,Z4486⟩,⟨⟨Z691,Z6924,Z691,Z691⟩,⟨(R u7 Z1986 7),(R Z7737 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3092 u52 52) u64 64),(R Z5468 u91 91)⟩,⟨⟨(R (R (R Z1075 u81 81) u93 93) u117 117),(R Z7128 u28 28),(R (R (R Z1075 u81 81) u93 93) u117 117),(R (R (R Z1075 u81 81) u93 93) u117 117)⟩,Z2244,Z3635,Z5715⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6780 u68 68),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z1692 65),(R Z7356 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2485,(R (R Z4072 u32 32) u96 96)⟩,⟨⟨Z440,(R Z6864 u68 68),Z440,Z440⟩,⟨Z1861,(R Z7591 u28 28),Z1861,Z1861⟩,(R u62 Z2781 62),Z4666⟩,⟨⟨(R u71 Z733 71),Z6977,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2023 71),(R (R Z7764 u28 28) u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3207 126),(R (R Z5593 u32 32) u96 96)⟩,⟨⟨Z1121,(R Z7165 u52 52),Z1121,Z1121⟩,(R u12 Z2262 12),Z3710,(R Z5848 u117 117)⟩⟩,⟨⟨⟨Z267,(R Z6803 u68 68),Z267,Z267⟩,⟨Z1749,(R Z7448 u28 28),Z1749,Z1749⟩,Z2504,(R Z4322 u91 91)⟩,⟨⟨(R u12 Z547 12),(R (R Z6881 u52 52) u68 68),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1922 u117 117),Z7623,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u63 (R u56 Z2830 56) 63),Z5010⟩,⟨⟨(R Z806 u76 76),Z7021,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u57 Z2086 57),(R Z7801 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3339,(R (R Z5615 u32 32) u96 96)⟩,⟨⟨(R u71 Z1161 71),Z7222,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2344 u105 105) u125 125),Z3775,Z6685⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z6827 u52 52) u68 68),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1773,(R Z7491 u28 28),Z1773,Z1773⟩,(R (R Z2610 u113 113) u122 122),(R (R (R Z4435 u32 32) u96 96) u107 107)⟩,⟨⟨(R (R Z646 u73 73) u93 93),Z6898,(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,⟨Z1959,(R Z7696 u28 28),Z1959,Z1959⟩,(R u57 Z2945 57),(R Z5299 u117 117)⟩,⟨⟨(R u20 Z926 20),(R Z7072 u28 28),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2175,(R Z7832 u52 52),Z2175,Z2175⟩,Z3446,(R (R (R Z5639 u32 32) u96 96) u117 117)⟩,⟨⟨(R u90 (R u89 Z1316 89) 90),(R Z7256 u28 28),(R u90 (R u89 Z1316 89) 90),(R u90 (R u89 Z1316 89) 90)⟩,(R u126 Z2380 126),Z3826,(R Z6731 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z6756 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),Z7289,(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127)⟩,(R (R Z2453 u107 107) u127 127),Z3876⟩,⟨⟨(R u7 Z343 7),(R Z6851 u68 68),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1831,Z7548,Z1831,Z1831⟩,(R (R Z2715 u84 84) u120 120),Z4526⟩,⟨⟨(R Z702 u94 94),Z6931,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u7 Z1993 7),(R Z7743 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3115,(R (R (R Z5511 u32 32) u93 93) u96 96)⟩,⟨⟨Z1082,(R (R Z7135 u28 28) u52 52),Z1082,Z1082⟩,Z2248,Z3651,Z5736⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z6785 u68 68),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1723,Z7378,Z1723,Z1723⟩,Z2489,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u90 Z485 90),(R Z6868 u68 68),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1870 u68 68),(R (R Z7595 u28 28) u52 52),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u62 Z2789 62),(R (R (R Z4953 u32 32) u91 91) u96 96)⟩,⟨⟨(R u71 Z742 71),Z6985,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u56 Z2042 56),(R (R Z7768 u28 28) u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z5599 u32 32) u96 96) u107 107)⟩,⟨⟨(R Z1127 u94 94),Z7191,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2285,Z3722,(R (R Z5989 u28 28) u68 68)⟩⟩,⟨⟨⟨Z287,(R (R Z6808 u28 28) u68 68),Z287,Z287⟩,⟨Z1754,(R Z7452 u28 28),Z1754,Z1754⟩,(R u57 Z2512 57),(R Z4380 u93 93)⟩,⟨⟨(R u12 Z553 12),Z6886,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1928,Z7639,Z1928,Z1928⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z5222 u32 32) u93 93) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z7025 u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2097 57),(R Z7810 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3376,(R (R (R Z5620 u32 32) u96 96) u107 107)⟩,⟨⟨(R u71 Z1169 71),(R Z7238 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2348,Z3782,(R Z6715 u68 68)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z6833 u68 68),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1791,Z7508,Z1791,Z1791⟩,Z2626,(R (R Z4446 u32 32) u96 96)⟩,⟨⟨Z652,Z6904,Z652,Z652⟩,⟨Z1963,Z7705,Z1963,Z1963⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z5432 u32 32) u91 91) u96 96)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z7082,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R (R Z2185 u105 105) u122 122),Z3527,(R (R (R Z5648 u32 32) u96 96) u117 117)⟩,⟨⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z7263 u52 52),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u126 Z2388 126),Z3830,(R Z6735 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6741 u68 68),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1365 u25 25) u28 28),Z7269,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,Z2401,Z3859⟩,⟨⟨(R u71 Z331 71),(R (R Z6839 u28 28) u68 68),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1815 u107 107),(R Z7522 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2646,(R (R (R Z4455 u32 32) u96 96) u117 117)⟩,⟨⟨Z664,Z6912,Z664,Z664⟩,⟨Z1973,(R Z7716 u52 52),Z1973,Z1973⟩,(R u63 (R u57 Z3029 57) 63),(R (R (R Z5437 u32 32) u91 91) u96 96)⟩,⟨⟨Z1023,(R Z7097 u28 28),Z1023,Z1023⟩,Z2196,Z3589,(R Z5672 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6762 u52 52) u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z1663 1),Z7335,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2472,Z3882⟩,⟨⟨(R u71 Z368 71),(R Z6856 u68 68),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1846,(R Z7578 u28 28),Z1846,Z1846⟩,(R Z2741 u61 61),(R Z4594 u107 107)⟩,⟨⟨(R u7 Z713 7),(R Z6961 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2012 71),(R Z7754 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3120 u122 122) u123 123),(R (R (R Z5516 u32 32) u93 93) u96 96)⟩,⟨⟨Z1103,Z7146,Z1103,Z1103⟩,Z2254,Z3671,(R Z5770 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z6791 u52 52) u68 68),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1735,(R Z7413 u28 28),Z1735,Z1735⟩,Z2497,(R Z4218 u107 107)⟩,⟨⟨(R u12 Z499 12),(R Z6874 u68 68),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1894,Z7605,Z1894,Z1894⟩,(R u126 Z2818 126),(R (R Z4981 u32 32) u96 96)⟩,⟨⟨(R u71 Z751 71),Z7002,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2067,Z7779,Z2067,Z2067⟩,Z3319,(R (R Z5606 u32 32) u96 96)⟩,⟨⟨(R u7 Z1137 7),Z7198,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2295,Z3754,Z6305⟩⟩,⟨⟨⟨Z294,(R Z6815 u68 68),Z294,Z294⟩,⟨Z1759,Z7463,Z1759,Z1759⟩,(R Z2586 u52 52),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u12 Z564 12),(R Z6891 u28 28),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1951,Z7674,Z1951,Z1951⟩,(R u56 Z2894 56),(R (R (R Z5238 u32 32) u96 96) u107 107)⟩,⟨⟨(R u20 Z880 20),(R Z7043 u28 28),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z2151,Z7824,Z2151,Z2151⟩,Z3386,(R (R Z5627 u32 32) u96 96)⟩,⟨⟨Z1182,(R Z7246 u52 52),Z1182,Z1182⟩,(R u62 Z2360 62),Z3789,(R Z6723 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6746 u52 52) u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1469 u25 25) u61 61),Z7277,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,(R u63 Z2413 63),Z3863⟩,⟨⟨(R u7 Z336 7),(R (R Z6843 u28 28) u68 68),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1819,(R (R Z7529 u28 28) u52 52),Z1819,Z1819⟩,(R (R Z2663 u113 113) u123 123),Z4471⟩,⟨⟨Z683,Z6920,Z683,Z683⟩,⟨Z1977,(R Z7734 u28 28),Z1977,Z1977⟩,(R u57 Z3033 57),(R Z5454 u91 91)⟩,⟨⟨(R (R Z1072 u81 81) u117 117),(R Z7118 u28 28),(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,Z2212,Z3613,Z5711⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6772 u68 68),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z1674 1),Z7339,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2480 u64 64),Z3886⟩,⟨⟨(R u1 Z392 1),(R Z6860 u68 68),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1852,(R Z7588 u28 28),Z1852,Z1852⟩,(R u62 (R u56 Z2774 56) 62),(R Z4614 u107 107)⟩,⟨⟨(R u7 Z722 7),Z6974,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2019 71),(R (R Z7761 u28 28) u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5588 u32 32) u96 96)⟩,⟨⟨Z1114,Z7154,Z1114,Z1114⟩,(R u12 Z2258 12),Z3696,(R (R Z5807 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6799 u68 68),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1743,(R Z7444 u28 28),Z1743,Z1743⟩,Z2501,(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨(R (R (R Z541 u73 73) u76 76) u107 107),(R Z6878 u68 68),(R (R (R Z541 u73 73) u76 76) u107 107),(R (R (R Z541 u73 73) u76 76) u107 107)⟩,⟨Z1919,Z7614,Z1919,Z1919⟩,(R u63 (R u56 Z2827 56) 63),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨Z788,Z7016,Z788,Z788⟩,⟨(R Z2080 u120 120),Z7798,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3333,(R (R Z5611 u32 32) u96 96)⟩,⟨⟨(R u7 Z1146 7),Z7211,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2321 u61 61),Z3760,Z6641⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z6822 u68 68),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1763,Z7480,Z1763,Z1763⟩,Z2605,(R (R Z4432 u32 32) u96 96)⟩,⟨⟨Z609,Z6895,Z609,Z609⟩,⟨Z1955,(R Z7693 u28 28),Z1955,Z1955⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R Z5242 u32 32) u96 96)⟩,⟨⟨(R u90 Z910 90),(R Z7051 u52 52),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2161,(R Z7828 u52 52),Z2161,Z2161⟩,Z3437,(R (R (R Z5634 u32 32) u96 96) u117 117)⟩,⟨⟨(R (R Z1231 u84 84) u120 120),(R Z7253 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u62 Z2367 62),Z3806,(R Z6727 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6753 u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u62 Z1520 62),(R Z7285 u52 52),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2450 u107 107) u127 127),Z3873⟩,⟨⟨(R u7 Z340 7),(R (R Z6847 u28 28) u68 68),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1825,Z7538,Z1825,Z1825⟩,Z2700,Z4491⟩,⟨⟨Z693,Z6926,Z693,Z693⟩,⟨(R u7 Z1987 7),(R Z7738 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5474 u91 91) u107 107)⟩,⟨⟨Z1076,(R Z7130 u28 28),Z1076,Z1076⟩,Z2245,Z3642,Z5732⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6782 u68 68),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z1698 65),(R Z7357 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2486,Z4094⟩,⟨⟨(R u12 Z453 12),(R Z6865 u68 68),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1866 u68 68),(R Z7592 u28 28),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u62 (R u56 Z2783 56) 62),(R Z4716 u117 117)⟩,⟨⟨(R u71 Z736 71),Z6978,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z2030,(R Z7765 u28 28),Z2030,Z2030⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R (R Z5594 u32 32) u96 96) u117 117)⟩,⟨⟨(R Z1123 u94 94),(R Z7168 u52 52),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2279,Z3713,(R Z5858 u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z6804 u52 52) u68 68),Z268,Z268⟩,⟨Z1750,(R Z7449 u28 28),Z1750,Z1750⟩,Z2505,(R Z4330 u91 91)⟩,⟨⟨(R u12 Z548 12),(R (R Z6883 u52 52) u68 68),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1923 u117 117),Z7627,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u63 (R u56 Z2833 56) 63),Z5019⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z7022,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u57 Z2089 57),Z7804,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372,(R (R (R Z5617 u32 32) u96 96) u107 107)⟩,⟨⟨(R u71 Z1163 71),Z7223,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2345 u125 125),Z3776,Z6705⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z6829 u28 28) u68 68),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1787,Z7494,Z1787,Z1787⟩,(R (R Z2611 u113 113) u122 122),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R Z647 u73 73),(R Z6899 u52 52),(R Z647 u73 73),(R Z647 u73 73)⟩,⟨Z1960,Z7701,Z1960,Z1960⟩,(R (R u57 (R Z2948 u25 25) 57) u61 61),(R Z5308 u117 117)⟩,⟨⟨Z943,Z7075,Z943,Z943⟩,⟨Z2177,Z7843,Z2177,Z2177⟩,Z3501,(R (R Z5641 u32 32) u96 96)⟩,⟨⟨(R u90 (R u89 Z1317 89) 90),Z7258,(R u90 (R u89 Z1317 89) 90),(R u90 (R u89 Z1317 89) 90)⟩,(R u126 Z2382 126),Z3827,(R Z6732 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6757 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R Z7290 u52 52),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127)⟩,Z2454,Z3877⟩,⟨⟨(R u7 Z344 7),(R Z6852 u68 68),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1833,Z7557,Z1833,Z1833⟩,(R (R Z2717 u84 84) u120 120),Z4548⟩,⟨⟨(R Z703 u94 94),(R Z6936 u28 28),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u7 Z1995 7),(R Z7749 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3116,(R (R (R (R Z5512 u32 32) u93 93) u96 96) u107 107)⟩,⟨⟨Z1084,Z7141,Z1084,Z1084⟩,(R u12 Z2249 12),Z3656,(R Z5748 u117 117)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z6786 u68 68),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1724,Z7384,Z1724,Z1724⟩,Z2490,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u90 Z486 90),(R Z6869 u68 68),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1871,(R Z7596 u28 28),Z1871,Z1871⟩,(R u62 Z2790 62),(R (R (R Z4966 u32 32) u93 93) u96 96)⟩,⟨⟨(R u71 Z745 71),Z6986,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u56 Z2044 56),Z7769,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5601 u32 32) u96 96)⟩,⟨⟨(R Z1128 u94 94),(R Z7192 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2290 u76 76) u107 107),Z3733,(R Z6001 u68 68)⟩⟩,⟨⟨⟨Z290,(R Z6810 u68 68),Z290,Z290⟩,⟨Z1755,Z7457,Z1755,Z1755⟩,(R u57 Z2518 57),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u12 Z555 12),Z6887,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1931,(R Z7648 u28 28),Z1931,Z1931⟩,(R (R Z2876 u120 120) u127 127),(R Z5233 u93 93)⟩,⟨⟨(R u1 Z823 1),Z7026,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2099 57),Z7812,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3380,(R (R (R (R Z5621 u32 32) u96 96) u107 107) u117 117)⟩,⟨⟨(R u71 Z1171 71),Z7241,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 Z2351 62),Z3783,(R Z6716 u68 68)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z6834 u68 68),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1794,(R Z7512 u28 28),Z1794,Z1794⟩,Z2632,(R (R Z4447 u32 32) u96 96)⟩,⟨⟨Z653,Z6905,Z653,Z653⟩,⟨Z1966,Z7708,Z1966,Z1966⟩,(R u63 (R u57 Z3019 57) 63),(R (R (R Z5433 u32 32) u91 91) u96 96)⟩,⟨⟨(R u20 Z971 20),Z7084,(R u20 Z971 20),(R u20 Z971 20)⟩,(R (R Z2186 u105 105) u122 122),Z3534,Z5653⟩,⟨⟨Z1358,Z7265,Z1358,Z1358⟩,(R u126 Z2390 126),Z3833,(R Z6737 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17763 ok17763)
