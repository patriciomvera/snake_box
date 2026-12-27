import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s41172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 828753601639006240) (lf 57349)) (node (lf 2886000675) (lf 112155286781976) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035269) (lf 8265123241897275113548) (lf 128107132035269) (lf 128107132035269)) (node (lf 107598678076771388835266596) (lf 127553415331848) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 24740957921293) (lf 3506553) (lf 7305793449980110340134) (lf 24740957921293)) (node (lf 59926403964941) (lf 1035913683047759900) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731147) (lf 138003608223752) (lf 7449731147) (lf 7449731147)) (node (lf 893005) (lf 936857579513495560) (lf 893005) (lf 893005))) (node (node (lf 10134659219) (lf 918828891312324652) (lf 130857454518382) (lf 10134659219)) (node (lf 1396180759362289686) (lf 7822338316140471222316) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 120960574849172) (lf 792721503199559712) (lf 120960574849172) (lf 120960574849172)) (node (lf 2023607) (lf 882782498684698636) (lf 2023607) (lf 2023607))) (node (node (lf 1286173) (lf 1008922873824018516) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 1116992771199942710) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832804045) (lf 138001998397510) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 6125039690877872898070) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3391835) (lf 1044942876427452448) (lf 1335431)) (node (lf 6778298373) (lf 954875276826345496) (lf 6778298373) (lf 6778298373)) (node (lf 120410416455883) (lf 8412697198885266473044) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029808136231) (lf 127554086502408) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046286980976582794) (lf 3506559) (lf 891813892698193962) (lf 7527046286980976582794)) (node (lf 1062946280693907620) (lf 9150503880653881835548) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412365) (lf 1130514566540247052) (lf 53331750412365) (lf 53331750412365)) (node (lf 909359) (lf 828743704692031500) (lf 909359) (lf 909359))) (node (node (lf 10537312403) (lf 954863185621057590) (lf 999907975236354118) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 981879283881033772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 1130511269615927332) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711431637323710524) (lf 855768601528057876) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 88521223397525) (lf 1117012562409111563) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289283) (lf 1026937269984591930) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967070927) (lf 138002265997386) (lf 14967070927) (lf 14967070927)) (node (lf 3211553) (lf 999900282413105174) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630683653) (lf 3375461) (lf 828759099465662500) (lf 4630683653)) (node (lf 819750800901554310) (lf 1117015860944044056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 9150612001129799385178) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805189808295) (lf 936839987327189000) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302667) (lf 119855827861528) (lf 104465416519728) (lf 1302667)) (node (lf 12819226795) (lf 8486529180390187106332) (lf 12819226795) (lf 12819226795)) (node (lf 8265082710607389065360) (lf 1130491477466808342) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 7305604284502109274124) (lf 974947) (lf 974947))) (node (node (lf 12282224791) (lf 123154631229498) (lf 12282224791) (lf 12282224791)) (node (lf 105015575691422) (lf 1008906378532044854) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765570287955625001034) (lf 1071947978631921702) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3187075) (lf 828753600833699860) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 1117018061242564708) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172895966150788) (lf 126450951569466) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025212065) (lf 882782497342062600) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391789) (lf 855771900465643546) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3285391) (lf 828755801064947750) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 9150359765465805717532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 137998104625160) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355080077512) (lf 107764488110088) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 3288473609) (lf 774704907143184412) (lf 936857586492899398) (lf 3288473609)) (node (lf 3959840787) (lf 900814488306401324) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 1130494776270176282) (lf 14698569923) (lf 14698569923)) (node (lf 1126035161941164210) (lf 7453250294686092181516) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 50029859676187) (lf 1035937872303685643) (lf 50029859676187) (lf 50029859676187)) (node (lf 1597507) (lf 918834386655871030) (lf 1597507) (lf 1597507)) (node (lf 6241869909) (lf 1130512369932877872) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 891794095985967124) (lf 3326217) (lf 3326217))) (node (node (lf 53328528777241) (lf 1026906483658555416) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486430125394151096454) (lf 8412697192288196706376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778806307) (lf 81369766199304) (lf 6778806307) (lf 6778806307)) (node (lf 3227973) (lf 891813891624452122) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 1044926383752790048) (lf 548875)) (node (lf 11476967587) (lf 125351036928024) (lf 11476967587) (lf 11476967587)) (node (lf 127557309112518) (lf 9150566957436944203852) (lf 127557309112518) (lf 127557309112518)) (node (lf 130307497681093) (lf 101165404733448) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 891803991590617126) (lf 80999653353768227677749252)) (node (lf 90673421184014633310388236) (lf 7822320292945868685340) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027448523) (lf 1130485979237498892) (lf 14027448523) (lf 14027448523)) (node (lf 7315497005) (lf 127556905418760) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 1008900883859898412) (lf 1044943978355015748) (lf 10403111059)) (node (lf 105015777091751) (lf 8486421102795223040044) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577716423) (lf 1130511269347491872) (lf 16577716423) (lf 16577716423)) (node (lf 1693419988264583256) (lf 5903633724897170210836) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 51129505521691) (lf 1035944469373550603) (lf 51129505521691) (lf 51129505521691)) (node (lf 46734412161093) (lf 1008916274136809530) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 138003609010270) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 1044923084546768918) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3539291) (lf 1044957170078826528) (lf 1597579)) (node (lf 15369281699) (lf 981901273039798296) (lf 15369281699) (lf 15369281699)) (node (lf 927853687049044106) (lf 8486511196778003169364) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407277777123) (lf 104464610787336) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647185) (lf 100064886702087) (lf 1071957877793341482) (lf 647185)) (node (lf 1433647) (lf 8486457122796149047324) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 1130485979774369812) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040902862) (lf 666609716570521612) (lf 16040902862) (lf 16040902862))) (node (node (lf 117108525670533) (lf 1008906381418037302) (lf 1044957172897398858) (lf 117108525670533)) (node (lf 2039993) (lf 1008900881645305900) (lf 2039993) (lf 2039993)) (node (lf 66526963769417) (lf 1130534359360454692) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105581) (lf 6051252713483388846100) (lf 2105581) (lf 2105581))) (node (node (lf 88521223348365) (lf 1035951068658057312) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840344261) (lf 1008926169741606970) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690051161) (lf 1130534362313244752) (lf 53332690051161) (lf 53332690051161)) (node (lf 3309861) (lf 104463671689238) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3506533) (lf 1044931881579446308) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1117019159478976536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114897932) (lf 1026943867457142880) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076843046387410583718) (lf 792726996127137800) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433735) (lf 125353654517784) (lf 7674737344151785357360) (lf 1433735)) (node (lf 16040583343) (lf 9150620974244193681436) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229187940496) (lf 1130500273559961622) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 679987) (lf 6272613637970259607564) (lf 679987) (lf 679987))) (node (node (lf 48929945346069) (lf 9060565050) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819243169) (lf 1116992771199549494) (lf 12819243169) (lf 12819243169)) (node (lf 122610379350219) (lf 138001461362730) (lf 122610379350219) (lf 122610379350219)) (node (lf 3252619) (lf 1044926382947483668) (lf 3252619) (lf 3252619))) (node (node (lf 10805829787) (lf 1117019159478976523) (lf 10805829787) (lf 10805829787)) (node (lf 12027628456416746422278) (lf 8043699260418551283784) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 123709890896033) (lf 675621309442588680) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424567) (lf 6493992588950267789338) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899151881) (lf 3457393) (lf 792724799788285990) (lf 4899151881)) (node (lf 96218878664867) (lf 7822239228152575868956) (lf 96218878664867) (lf 96218878664867)) (node (lf 8117504253868195217548) (lf 137999446966280) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076604459) (lf 12348751880) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 981870490002604060) (lf 111063023157322) (lf 5436219409)) (node (lf 12282388643) (lf 1008900880973905964) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 138001058578458) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 855780695619272716) (lf 2023543) (lf 2023543))) (node (node (lf 50031738740763) (lf 954875280517398604) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644359235) (lf 8486457137089800208438) (lf 6644359235) (lf 6644359235)) (node (lf 6510321741) (lf 138004279984176) (lf 6510321741) (lf 6510321741)) (node (lf 3260685) (lf 1044949472692011028) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164884619280) (lf 900814488306286616) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 40136939708425) (lf 9150593976835685220424) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504023779) (lf 720658405899026440) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 127555698114586) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 1044931881311010848) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 918844280247222296) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 9150593979034708475980) (lf 50032947060803) (lf 50032947060803)) (node (lf 128108474179749) (lf 84668301131784) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112710479126669) (lf 3473789) (lf 1044949473899970598) (lf 112710479126669)) (node (lf 97318390292645) (lf 900805694495195164) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1130494775330652172) (lf 13893198023) (lf 13893198023)) (node (lf 130307430383788) (lf 15569977352) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14161240211) (lf 94565113888779) (lf 1044949475913236548) (lf 14161240211)) (node (lf 135802102669479) (lf 8265096202707324796972) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830104774) (lf 137999447425056) (lf 135254830104774) (lf 135254830104774)) (node (lf 140754200477880) (lf 855766402504769556) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51129505521677) (lf 1117009265149542484) (lf 51129505521677) (lf 51129505521677)) (node (lf 55530505150469) (lf 981896874993221690) (lf 55530505150469) (lf 55530505150469)) (node (lf 6510338079) (lf 1130534361507938372) (lf 6510338079) (lf 6510338079)) (node (lf 3244315) (lf 828753600967917590) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 855775199671664676) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 116555346771992) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 9150611997831264501844) (lf 1679437) (lf 1679437)) (node (lf 131407277777095) (lf 936838887815544840) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647199) (lf 100064618266648) (lf 1044942877098541098) (lf 647199)) (node (lf 3154468903) (lf 8412697168098940895260) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 1130500273425743892) (lf 114912858317001) (lf 114912858317001)) (node (lf 131407076245678) (lf 6493929530858903093260) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1237015) (lf 1116992772206690358) (lf 127558247759960) (lf 1237015)) (node (lf 1414163272303001626) (lf 9150611975841031946284) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 12691792317210304249880) (lf 138001058676774) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986864223) (lf 855771900062990356) (lf 7986864223) (lf 7986864223))) (node (node (lf 720662262378037388) (lf 1117015861950873696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377247941) (lf 1117012562409111610) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332689952801) (lf 666609712007053320) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 8191246163922941165590) (lf 3326247) (lf 3326247)))) (node (node (node (lf 882795696851353733) (lf 3424615) (lf 104464611213348) (lf 882795696851353733)) (node (lf 3288637449) (lf 7379472334386467536924) (lf 3288637449) (lf 3288637449)) (node (lf 114912724082829) (lf 1117015860944126048) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608659657) (lf 127554757672968) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695919) (lf 9060565016) (lf 127555160703024) (lf 1695919)) (node (lf 401455) (lf 7527091331768779194412) (lf 401455) (lf 401455)) (node (lf 6107586579) (lf 1130512368188047382) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 720652912099065868) (lf 2023635) (lf 2023635))) (node (node (lf 18143619751945) (lf 136348770959418) (lf 18143619751945) (lf 18143619751945)) (node (lf 17248493745) (lf 8265042165009354391606) (lf 17248493745) (lf 17248493745)) (node (lf 122610245001371) (lf 1130517867088445482) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 101165002588180) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 136348770959466) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 918844282260521032) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1153045214564941984) (lf 747678904554258440) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440955) (lf 828753601236353050) (lf 3440955) (lf 3440955)))) (node (node (node (lf 221195) (lf 3391859) (lf 891813892429758502) (lf 221195)) (node (lf 95668988559498) (lf 819740901202378780) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854109071898083468) (lf 138000520839176) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13355929156955920744490) (lf 15570812936) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 11879587985) (lf 85769020735495) (lf 1071971072872398928) (lf 11879587985)) (node (lf 12013838485) (lf 1116987273641410604) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726246480931749908) (lf 1130514567479771162) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974951) (lf 104465953816588) (lf 974951) (lf 974951))) (node (node (lf 85232590957989897410068490) (lf 1035940071326973963) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 9150566945342316298294) (lf 13624713411) (lf 13624713411)) (node (lf 6241755165) (lf 138002266783818) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 5903651740395191353366) (lf 3244303) (lf 3244303))) (node (node (lf 15100813471) (lf 94565113888792) (lf 15100813471) (lf 15100813471)) (node (lf 48933703852101) (lf 9150620998433449492552) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007331) (lf 792716001010696200) (lf 15504007331) (lf 15504007331)) (node (lf 3408201) (lf 891797394520850458) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 1071957877122252832) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1026930672914726936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 1035940071595622476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1044961022799544484) (lf 101165807435784) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 112711552966797) (lf 3383707) (lf 828759099868315690) (lf 112711552966797)) (node (lf 130304007577765) (lf 8265060165114212745244) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 138001058463756) (lf 16040714439) (lf 16040714439)) (node (lf 7449960495) (lf 6051198665889813790732) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182728842672787832836) (lf 100064886734902) (lf 1044946177512521798) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 9150539918246993887276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254830006422) (lf 1130496975964553252) (lf 135254830006422) (lf 135254830006422)) (node (lf 958557) (lf 5903651739295679725588) (lf 958557) (lf 958557))) (node (node (lf 85837127663781805736280084) (lf 1035947767908483083) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115941660810297348) (lf 112157300195386) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321435) (lf 1130525565549002822) (lf 15101321435) (lf 15101321435)) (node (lf 3440925) (lf 6494019608349008805910) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 6494019616045590200356) (lf 4630585349)) (node (lf 3691372583) (lf 1117012562409111576) (lf 3691372583) (lf 3691372583)) (node (lf 44535388921869) (lf 8412724223781565628506) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143526599) (lf 101166210138120) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 112159246352408) (lf 101166881636400) (lf 1187975)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 11879702695) (lf 11879702695)) (node (lf 114912724066449) (lf 1130517865612050452) (lf 114912724066449) (lf 114912724066449)) (node (lf 202317522370608) (lf 6272586616372495335436) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 10256524826167014998022) (lf 116557292929082) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4094124061) (lf 900819985864540214) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 1130514568285077542) (lf 1794139) (lf 1794139)) (node (lf 25636487262) (lf 1044923084412551188) (lf 25636487262) (lf 25636487262))) (node (node (lf 990879889489035404) (lf 125351439925259) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412670172896167502018) (lf 1117015860944044090) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517664) (lf 747674506507681800) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195179) (lf 6125039693076896153626) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 3441003) (lf 127554355396644) (lf 319495)) (node (lf 58827026571307) (lf 8264916049926136627228) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510062301381) (lf 1117019159479009382) (lf 121510062301381) (lf 121510062301381)) (node (lf 136355080093924) (lf 936845484885409800) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2214731789) (lf 136348502523928) (lf 909834889216999492) (lf 2214731789)) (node (lf 11879686289) (lf 8412535047308448284716) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 1130525562327777302) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 6272640659568023879692) (lf 2056371) (lf 2056371))) (node (node (lf 10330573015638421454868) (lf 981894679258415176) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 140750240546992) (lf 7822338321638029361206) (lf 140750240546992) (lf 140750240546992)) (node (lf 9224362949183415074970) (lf 101166881873968) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 882786896731209748) (lf 3178761) (lf 3178761))) (node (node (lf 14966579351) (lf 918820090991050776) (lf 14966579351) (lf 14966579351)) (node (lf 15503794375) (lf 8412670170690432434248) (lf 15503794375) (lf 15503794375)) (node (lf 1859683) (lf 882786895388639240) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 828755800259641370) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1269899) (lf 3408249) (lf 999900283486847014) (lf 1269899)) (node (lf 26941055131661) (lf 954848888547131420) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 138001997414408) (lf 6376005711) (lf 6376005711)) (node (lf 7315742821) (lf 107758045659144) (lf 7315742821) (lf 7315742821))) (node (node (lf 1543675923) (lf 1116978478823964700) (lf 130857454469230) (lf 1543675923)) (node (lf 11946721428) (lf 8412616112101741101100) (lf 11946721428) (lf 11946721428)) (node (lf 120960574963908) (lf 1130534358689366042) (lf 120960574963908) (lf 120960574963908)) (node (lf 2040055) (lf 101164465717260) (lf 2040055) (lf 2040055))) (node (node (lf 8043492070650799079562) (lf 1117004865827602443) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 9150593966940080570422) (lf 14161600707) (lf 14161600707)) (node (lf 14832853149) (lf 16846225592) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 855768601662275606) (lf 3195157) (lf 3195157))) (node (node (lf 15100813457) (lf 1008906378532012056) (lf 15100813457) (lf 15100813457)) (node (lf 12101460473106039078920) (lf 8412670172889455689804) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 55531981545509) (lf 891795194289242120) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244363) (lf 6493992592248802672672) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 7305658338692754096160) (lf 155653)) (node (lf 3422871587) (lf 116553870163992) (lf 3422871587) (lf 3422871587)) (node (lf 114362699792580) (lf 8412697194487219961932) (lf 114362699792580) (lf 114362699792580)) (node (lf 13134604257418382180388) (lf 720660604922314760) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 24740957888517) (lf 3539321) (lf 882796792335859750) (lf 24740957888517)) (node (lf 33538393350181) (lf 85769020981276) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989319) (lf 16846225416) (lf 6375989319) (lf 6375989319)) (node (lf 892973) (lf 108857557303304) (lf 892973) (lf 892973))) (node (node (lf 10403094675) (lf 954857688331354156) (lf 7674737355146901635140) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 8043699245025388494892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967005383) (lf 1130500274231050272) (lf 14967005383) (lf 14967005383)) (node (lf 2039929) (lf 7674737324360576057356) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236565) (lf 1008922874092453972) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 918844280247222330) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 138002266832970) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 6493974572352735019030) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3440987) (lf 936836689329520672) (lf 1597575)) (node (lf 10773348923200854310916) (lf 1008918473160097816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410282221763) (lf 981901274113589332) (lf 120410282221763) (lf 120410282221763)) (node (lf 65427854647335) (lf 765702099425329160) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7527046286980775231620) (lf 3539327) (lf 909828291207708714) (lf 7527046286980775231620)) (node (lf 1062946280693907596) (lf 8043735265026314502172) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510223439) (lf 1130517865075179532) (lf 6510223439) (lf 6510223439)) (node (lf 7449960551) (lf 855765302456254476) (lf 7449960551) (lf 7449960551))) (node (node (lf 117108525670547) (lf 954863185889493046) (lf 127556637098054) (lf 117108525670547)) (node (lf 1515703) (lf 9150566939844758159404) (lf 1515703) (lf 1515703)) (node (lf 66526426865737) (lf 1130512369127571492) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105595) (lf 7305604288900155785236) (lf 2105595) (lf 2105595))) (node (node (lf 88521223397517) (lf 1117012563684425818) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311491) (lf 1035944469373550650) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967070879) (lf 1130525565817438282) (lf 14967070879) (lf 14967070879)) (node (lf 3244321) (lf 127555698081814) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3391845) (lf 855780697229885476) (lf 4630814725)) (node (lf 1035923583015338118) (lf 125351439925272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947140) (lf 1035947768177016922) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266394310) (lf 91265370996744) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433739) (lf 119856096296984) (lf 7305793455477668479024) (lf 1433739)) (node (lf 16040452267) (lf 1026906484061798428) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 1130493676490096662) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974931) (lf 693631314334793740) (lf 974931) (lf 974931))) (node (node (lf 819742003734659206) (lf 125353654517818) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819308721) (lf 1026920777309962294) (lf 12819308721) (lf 12819308721)) (node (lf 12765570287955625000986) (lf 1130534359494672422) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195139) (lf 855775198597922836) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 126450951569419) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167501956) (lf 1117019159478976570) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 141302345490641) (lf 891789696731021320) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 7305631313796454940698) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899020805) (lf 3375473) (lf 855777398829170726) (lf 4899020805)) (node (lf 90068884478223274941366282) (lf 819740897981153308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 137998641561608) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030211084331) (lf 108863999754248) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 5435957257) (lf 819740903416971292) (lf 108863999901766) (lf 5435957257)) (node (lf 1499315) (lf 918828887084318764) (lf 1499315) (lf 1499315)) (node (lf 14698569875) (lf 765696606900404250) (lf 14698569875) (lf 14698569875)) (node (lf 991349) (lf 765688908372852748) (lf 991349) (lf 991349))) (node (node (lf 32437539397651) (lf 109960491778120) (lf 32437539397651) (lf 32437539397651)) (node (lf 4765294659) (lf 9150503894947532996662) (lf 4765294659) (lf 4765294659)) (node (lf 6241869901) (lf 1130514568956166192) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 8191246162823429537812) (lf 3178765) (lf 3178765))) (node (node (lf 10625473221738958618640) (lf 85769020735512) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1646665) (lf 981894677043822664) (lf 1646665) (lf 1646665)) (node (lf 7181492323) (lf 999880487445102600) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 909828290133966874) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 6494019613846566944800) (lf 286739)) (node (lf 12013838499) (lf 126450682773528) (lf 12013838499) (lf 12013838499)) (node (lf 127557309112516) (lf 8412724216084984234060) (lf 127557309112516) (lf 127557309112516)) (node (lf 125909316706469) (lf 104463939616776) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 1044943976341749798) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651596) (lf 8043681221830785957916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448519) (lf 720652914045222924) (lf 14027448519) (lf 14027448519)) (node (lf 15906676941) (lf 114355115524104) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 1035922479140667399) (lf 909834882774548548) (lf 12013723795)) (node (lf 105015777091735) (lf 918828889097732140) (lf 105015777091735) (lf 105015777091735)) (node (lf 14966907031) (lf 1130512368859136032) (lf 14966907031) (lf 14966907031)) (node (lf 206716307144792) (lf 6124994653782087483412) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 15944730714125) (lf 116557561544788) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 1026930672914726970) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690034767) (lf 16846225598) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522841) (lf 6272631657866327261206) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3162463) (lf 1071984265401319456) (lf 1335443)) (node (lf 11611185285) (lf 1008922871206674456) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300426) (lf 1008922871877861460) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 128108608643271) (lf 882795691481792520) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 253963) (lf 85770966892568) (lf 909831589742592042) (lf 253963)) (node (lf 3288719403) (lf 954848890023739420) (lf 3288719403) (lf 3288719403)) (node (lf 6510223433) (lf 1130488178797658132) (lf 6510223433) (lf 6510223433)) (node (lf 16040902830) (lf 8781316788803793485836) (lf 16040902830) (lf 16040902830))) (node (node (lf 14295474325) (lf 1026920779927552054) (lf 1071984268219891786) (lf 14295474325)) (node (lf 33539064422427) (lf 9150593961442522431532) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287234073) (lf 1130496976098770982) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105565) (lf 6125039689778361270292) (lf 2105565) (lf 2105565))) (node (node (lf 121506840682645) (lf 1035951066443415563) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377215173) (lf 1026940568519524410) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690051153) (lf 138004280361054) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211559) (lf 1071961174986047510) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3539301) (lf 104465954013220) (lf 11074183301)) (node (lf 3288653861) (lf 136347495776280) (lf 3288653861) (lf 3288653861)) (node (lf 114912724082885) (lf 9150612004428334268512) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266164902) (lf 101166478606344) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695879) (lf 126452897726488) (lf 891809489148756016) (lf 1695879)) (node (lf 8781505959783715651750) (lf 1116978477548781596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 138001058545686) (lf 1728595) (lf 1728595)) (node (lf 13651122103079349665842) (lf 855771899526119436) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 18143619768329) (lf 9329000506) (lf 18143619768329) (lf 18143619768329)) (node (lf 17248542897) (lf 7527172402059630149686) (lf 17248542897) (lf 17248542897)) (node (lf 122610379350171) (lf 1130511270018580522) (lf 122610379350171) (lf 122610379350171)) (node (lf 3285391) (lf 6494019607249497178132) (lf 3285391) (lf 3285391))) (node (node (lf 10805829783) (lf 1117019160754192486) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 8265060189303468556360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345375905) (lf 693635708220506120) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522871) (lf 855774099488931866) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 1044931881713664038) (lf 79791760533807327459983364)) (node (lf 783720904639398026) (lf 8043600157037493141532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707800064226900869260) (lf 137999715434504) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355938164705535475786) (lf 15570763784) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 10805715085) (lf 1008892087766876188) (lf 127556906319946) (lf 10805715085)) (node (lf 12282388627) (lf 1026915279751823404) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 138001461231642) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991351) (lf 792710506137124876) (lf 991351) (lf 991351))) (node (node (lf 50031738707987) (lf 981896878281670732) (lf 50031738707987) (lf 50031738707987)) (node (lf 5570650179) (lf 954863183674900534) (lf 5570650179) (lf 5570650179)) (node (lf 6510321693) (lf 1130534360165761072) (lf 6510321693) (lf 6510321693)) (node (lf 3326221) (lf 127553281654804) (lf 3326221) (lf 3326221))) (node (node (lf 10625756950164750401552) (lf 918828887084204056) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 48933703852103) (lf 1026930673317609544) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789635) (lf 738672804676943880) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 936853186433122330) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 891813892027105312) (lf 1106053)) (node (lf 15235080355) (lf 954873077803057176) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 8486529206778466173004) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307497435301) (lf 738678302235164680) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552868493) (lf 3506557) (lf 127554489614374) (lf 112711552868493)) (node (lf 97318390292621) (lf 9150485866255372320796) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1130496974353940492) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 130849266401288) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 94567328989228) (lf 999906875724726340) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 8412670155297269645356) (lf 105015642841239) (lf 105015642841239)) (node (lf 122059885166742) (lf 1130525562998865952) (lf 122059885166742) (lf 122059885166742)) (node (lf 136905708339384) (lf 7305586274501646270484) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 33537050976269) (lf 1008926172627337306) (lf 33537050976269) (lf 33537050976269)) (node (lf 55531042021381) (lf 1008918473160097850) (lf 55531042021381) (lf 55531042021381)) (node (lf 6376087631) (lf 1130514570432561222) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 855775198732140566) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3318163) (lf 7305658340891777351716) (lf 872488965)) (node (lf 1026915284114751620) (lf 1117009263874179096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 1035944469642133588) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407277777063) (lf 90165859352584) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647215) (lf 100064886702104) (lf 1044957170749915178) (lf 647215)) (node (lf 7449468971) (lf 8486484144393913319452) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 138001058529300) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407076245678) (lf 675616915825278988) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 30238247673875) (lf 1116992771199516683) (lf 130857453863000) (lf 30238247673875)) (node (lf 1414163272302936090) (lf 1035922479409578028) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 12691900403601361141784) (lf 138001461329958) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 210014640652382) (lf 7305631310497920057364) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 990879889489084564) (lf 1117015860944044043) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289221) (lf 1026943867054456890) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332555735073) (lf 693631310173929480) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424553) (lf 936831191771381782) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3457383) (lf 7674737337554715590692) (lf 1105927)) (node (lf 162730942447652) (lf 7527046286976412385308) (lf 162730942447652) (lf 162730942447652)) (node (lf 121509793849541) (lf 1035953265735155812) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835915977) (lf 101166881308680) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7600842271574581133446) (lf 7113736203) (lf 1071984266475061296) (lf 7600842271574581133446)) (node (lf 401453) (lf 7822239236948668891180) (lf 401453) (lf 401453)) (node (lf 1745107) (lf 1130514567211335702) (lf 1745107) (lf 1745107)) (node (lf 2023603) (lf 855774098549407756) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233365) (lf 918844280247222283) (lf 48930482233365) (lf 48930482233365)) (node (lf 17248493729) (lf 8412616117599299239990) (lf 17248493729) (lf 17248493729)) (node (lf 9224371956933029675210) (lf 1130525563669954602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 104463537471508) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 774704900767711256) (lf 12819095707) (lf 12819095707)) (node (lf 13490512067) (lf 9150503904843137646664) (lf 13490512067) (lf 13490512067)) (node (lf 9445746397716005126304) (lf 792714901499052040) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473723) (lf 7231871359099246788634) (lf 3473723) (lf 3473723)))) (node (node (node (lf 352267) (lf 3473779) (lf 909828290939273254) (lf 352267)) (node (lf 1417261) (lf 9150404801462079504412) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 16845832200) (lf 1695823) (lf 1695823)) (node (lf 13355938164155175485482) (lf 891820483057057800) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14027071633) (lf 85769020735499) (lf 15570763864) (lf 14027071633)) (node (lf 12416491669) (lf 7527172396562072010796) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726248130400518164) (lf 1130517866014703642) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974903) (lf 882806691430170636) (lf 974903) (lf 974903))) (node (node (lf 120407194837147) (lf 112159515033676) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 8412724203990356328502) (lf 14161584323) (lf 14161584323)) (node (lf 15101305051) (lf 138002669437008) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 6051225692985136201750) (lf 3260687) (lf 3260687))) (node (node (lf 10805813393) (lf 1116987273641295896) (lf 10805813393) (lf 10805813393)) (node (lf 44535120437257) (lf 1117002666804592712) (lf 44535120437257) (lf 44535120437257)) (node (lf 1035953273856082082) (lf 101165136265224) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424585) (lf 127553684307994) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 891817190561988640) (lf 1597573)) (node (lf 1351717) (lf 1035937872303685656) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 9150621000632472748108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062975421309026468) (lf 882793492458504200) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 855780697632538666) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 8412634117704157593628) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 138001461116940) (lf 16040845519) (lf 16040845519)) (node (lf 909415) (lf 6124985642184786214924) (lf 909415) (lf 909415))) (node (node (lf 83418980732527781374738436) (lf 900819985864507399) (lf 936857580050448454) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 8265123224305089069100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568218308758) (lf 1130500274499485732) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 893021) (lf 6051225691885624573972) (lf 893021) (lf 893021))) (node (node (lf 85837127663781805736280076) (lf 1035947770391609434) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713432342723) (lf 1117004865827602490) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025195727) (lf 138004280164422) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490077) (lf 7305703369191469744150) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 855777398694952996) (lf 1409392645)) (node (lf 6912663591) (lf 1026943867054456856) (lf 6912663591) (lf 6912663591)) (node (lf 51132458688581) (lf 1008926170412744794) (lf 51132458688581) (lf 51132458688581)) (node (lf 127008828350631) (lf 104464745021448) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302673) (lf 112159514787864) (lf 127555698294832) (lf 1302673)) (node (lf 12819243183) (lf 8486511165991677591580) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 1130525562193559572) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657385143260282928) (lf 6493947545257412608012) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10256632915856673923078) (lf 116557561364538) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4094009373) (lf 918834384642457654) (lf 4094009373) (lf 4094009373)) (node (lf 52233044189211) (lf 1130517866820010022) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249018081) (lf 8781370836397368541204) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302559) (lf 125353654567012) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 1035953265466703930) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600452128) (lf 765688905285599240) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244331) (lf 6272613645666841002010) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 3457387) (lf 1071946878650351652) (lf 581639)) (node (lf 58826892337187) (lf 8412490002516081475612) (lf 58826892337187) (lf 58826892337187)) (node (lf 130306155323589) (lf 137998776573974) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108541542600) (lf 96762929217544) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288473613) (lf 136347495104523) (lf 936856486981271620) (lf 3288473613)) (node (lf 97318457409680) (lf 8486322023603420708908) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794259) (lf 1130534358420930582) (lf 1794259) (lf 1794259)) (node (lf 1859795) (lf 828753600296828940) (lf 1859795) (lf 1859795))) (node (node (lf 10330573015638421438472) (lf 1008916276754251848) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 140750240546976) (lf 8043699250522946633782) (lf 140750240546976) (lf 140750240546976)) (node (lf 9224371956382669815962) (lf 138001058758704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 8191237155624174780436) (lf 3211529) (lf 3211529))) (node (node (lf 14966841503) (lf 954848888546885656) (lf 14966841503) (lf 14966841503)) (node (lf 13893165251) (lf 954873079279550536) (lf 13893165251) (lf 13893165251)) (node (lf 6913040483) (lf 891794094777597960) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 855777398023864346) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1400971) (lf 3424633) (lf 127555698212902) (lf 1400971)) (node (lf 59926672416811) (lf 981870486714007580) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449747535) (lf 138002265882632) (lf 7449747535) (lf 7449747535)) (node (lf 7315742797) (lf 127556502716424) (lf 7315742797) (lf 7315742797))) (node (node (lf 1812111379) (lf 819749699509993516) (lf 936857586895552582) (lf 1812111379)) (node (lf 12349374612) (lf 8486403088396713525292) (lf 12349374612) (lf 12349374612)) (node (lf 120960574963860) (lf 1130493677161185312) (lf 120960574963860) (lf 120960574963860)) (node (lf 16712130743) (lf 127555697999884) (lf 16712130743) (lf 16712130743))) (node (node (lf 981871590655615114) (lf 1117004867103031372) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15235342531) (lf 1026920777712959542) (lf 15235342531) (lf 15235342531)) (node (lf 15101305045) (lf 130854232694894) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 7305604289999667413014) (lf 3227925) (lf 3227925))) (node (node (lf 1008894837821505680) (lf 100062672109592) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114912455614661) (lf 8486457149184428113996) (lf 114912455614661) (lf 114912455614661)) (node (lf 13134604257418382426180) (lf 936831191234035720) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260747) (lf 738678305724858400) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 7674593220167616217120) (lf 548869)) (node (lf 6644097059) (lf 119852807700504) (lf 6644097059) (lf 6644097059)) (node (lf 1044949476249747652) (lf 8486484170782192386124) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108474425541) (lf 738675003700232200) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 42334217674757) (lf 3187075) (lf 1044942876830105638) (lf 42334217674757)) (node (lf 26941055082509) (lf 1116978477548388380) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 138004682096648) (lf 7449731143) (lf 7449731143)) (node (lf 7315693645) (lf 127556636950536) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 981879282806915079) (lf 891820484265033796) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 8265060173910305767468) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967005335) (lf 138001058627616) (lf 14967005335) (lf 14967005335)) (node (lf 1693419988264583256) (lf 891789697939456012) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143888236557) (lf 1026937272601968724) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505150531) (lf 954873077803057210) (lf 55530505150531) (lf 55530505150531)) (node (lf 14832738461) (lf 138002669486160) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 828750302432985110) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3473755) (lf 1044949473497317408) (lf 1204363)) (node (lf 11611185315) (lf 112157300195352) (lf 11611185315) (lf 11611185315)) (node (lf 981897982156300482) (lf 9150566961834990714964) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13208400242012121219142) (lf 792723697592205320) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 253969) (lf 9059893259) (lf 101166478983210) (lf 253969)) (node (lf 1062944631225090188) (lf 8265096193911231774748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436448841) (lf 1130525561656688652) (lf 5436448841) (lf 5436448841)) (node (lf 61030076833871) (lf 7305577262904345001996) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14295408787) (lf 981884783385329718) (lf 1071965570348023878) (lf 14295408787)) (node (lf 16711622839) (lf 8412724198492798189612) (lf 16711622839) (lf 16711622839)) (node (lf 48933972287513) (lf 1130514568150859812) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056429) (lf 693635712381304852) (lf 2056429) (lf 2056429))) (node (node (lf 86322065875085) (lf 1026943869403299936) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 116555346772026) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926708908190) (lf 1130534361910591562) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 1071957876451164182) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 7305703376888051138596) (lf 10000375941)) (node (lf 1035927981061849222) (lf 1117018059967332376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947084) (lf 9150621008329054142554) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266394278) (lf 127554489204744) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695883) (lf 123154362794008) (lf 882802289893998640) (lf 1695883)) (node (lf 12819226791) (lf 9150611967044938924060) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 1130494776001740822) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811091) (lf 6051252709085342334988) (lf 811091) (lf 811091))) (node (node (lf 18143619768341) (lf 126452897726522) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819308705) (lf 1035927976698921014) (lf 12819308705) (lf 12819308705)) (node (lf 12765570287955624935450) (lf 1130500274902138922) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3219847) (lf 7674593213570546450452) (lf 3219847) (lf 3219847))) (node (node (lf 6375596059) (lf 126453166194790) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 136347495776314) (lf 1630279) (lf 1630279)) (node (lf 123710025113761) (lf 76971719622664) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 720660608680460314) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1677860873) (lf 3408241) (lf 828759099599880230) (lf 1677860873)) (node (lf 90068884532267570048622602) (lf 7379517370382741323804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886822541) (lf 137998775795720) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930565173323) (lf 111063023042568) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 3288604689) (lf 85771235573788) (lf 127556637884486) (lf 3288604689)) (node (lf 1466531) (lf 954857684640153644) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 1130496975293464602) (lf 1744981) (lf 1744981)) (node (lf 958565) (lf 1044928581433901068) (lf 958565) (lf 958565))) (node (node (lf 50029725442067) (lf 1117002667811340360) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033730115) (lf 8265096208204882935862) (lf 5033730115) (lf 5033730115)) (node (lf 6241869853) (lf 1130517867491098672) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 8781559987581718446100) (lf 3195149) (lf 3195149))) (node (node (lf 87046200935750735069642768) (lf 1116978477548142616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120453701) (lf 9150566955237920948296) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181459523) (lf 127553281097736) (lf 7181459523) (lf 7181459523)) (node (lf 3162439) (lf 101165405241370) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 7305703374689027883040) (lf 548883)) (node (lf 15235063971) (lf 7114014744) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 8486511192379956658252) (lf 1663051) (lf 1663051)) (node (lf 130307766132933) (lf 882790193923571720) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 1044946175365038118) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 8265042150715703230492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966989007) (lf 1130491476795719692) (lf 14966989007) (lf 14966989007)) (node (lf 15906676909) (lf 127557308121096) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 1035922481355735084) (lf 1044946177378304068) (lf 14161207443)) (node (lf 135802505339063) (lf 9150503889449974857772) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716375) (lf 1130514567882424352) (lf 16577716375) (lf 16577716375)) (node (lf 140754200477928) (lf 6493929535256949604372) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 18143888187405) (lf 1117009264881107028) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 109958276907066) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338139) (lf 138004682752110) (lf 6510338139) (lf 6510338139)) (node (lf 3162395) (lf 6493992586751244533782) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3211615) (lf 6272640672762163413028) (lf 1597587)) (node (lf 15369347237) (lf 1026937269984591896) (lf 15369347237) (lf 15369347237)) (node (lf 981896882577490058) (lf 9150593983432754987092) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 128108608643239) (lf 891802890870751240) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385035) (lf 85771235328024) (lf 1071961176328224810) (lf 385035)) (node (lf 3288719399) (lf 9150539909450900865052) (lf 3288719399) (lf 3288719399)) (node (lf 6510223377) (lf 1130491477332590612) (lf 6510223377) (lf 6510223377)) (node (lf 131407076245678) (lf 6051207673089068548108) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295408773) (lf 100064618692662) (lf 127557308186704) (lf 14295408773)) (node (lf 32439015923739) (lf 8486529189186280128556) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769369) (lf 1130500274633703462) (lf 66526963769369) (lf 66526963769369)) (node (lf 1941725) (lf 6272613642368306118676) (lf 1941725) (lf 1941725))) (node (node (lf 121506840682637) (lf 123154362876000) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111478853765) (lf 1035947767908483130) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690018385) (lf 1130534363252768862) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 882787996242837526) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3359079) (lf 101166076330020) (lf 13221666949)) (node (lf 2617548809) (lf 6715389547731715719196) (lf 2617548809) (lf 2617548809)) (node (lf 121510062301387) (lf 1035951066711900256) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870067985174806694) (lf 104465013489672) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433759) (lf 126450682494987) (lf 1044943977012838448) (lf 1433759)) (node (lf 1450033) (lf 819749694074175532) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 138001461198870) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 7305631306099873546252) (lf 2056439) (lf 2056439))) (node (node (lf 48930482233367) (lf 136347495383047) (lf 48930482233367) (lf 48930482233367)) (node (lf 17248542881) (lf 7822320307239519846454) (lf 17248542881) (lf 17248542881)) (node (lf 122610245066955) (lf 1130512369530224682) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 1044931880505704468) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 136348502524010) (lf 12819112095) (lf 12819112095)) (node (lf 12027736542807803314182) (lf 8412634141893413404744) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1153045214564942032) (lf 720657306387382280) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359035) (lf 7231862351899992031258) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138699) (lf 3506545) (lf 104465954029606) (lf 1138699)) (node (lf 95669055742090) (lf 8264961085922410414108) (lf 95669055742090) (lf 95669055742090)) (node (lf 8707854109071898132620) (lf 137999849668616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13355938164705535475754) (lf 130854232637448) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 11879456909) (lf 1026906486276390940) (lf 114361558040656) (lf 11879456909)) (node (lf 12416606373) (lf 1035922479140782124) (lf 12416606373) (lf 12416606373)) (node (lf 102762974726248130400632852) (lf 1130511268944838682) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 1044931879968833548) (lf 8121147495) (lf 8121147495))) (node (node (lf 85231410240267290920763402) (lf 1008918476045942860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644392003) (lf 9150539923744552026166) (lf 6644392003) (lf 6644392003)) (node (lf 6241820749) (lf 16845881528) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 1071938082557329428) (lf 3162383) (lf 3162383))) (node (node (lf 10805829789) (lf 954857684640038936) (lf 10805829789) (lf 10805829789)) (node (lf 44535120453641) (lf 9150611991234194735176) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789603) (lf 747680004065902600) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 7305793443383040573466) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 101165807894560) (lf 1138821)) (node (lf 12013887651) (lf 981894675969933336) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 1026932872340865100) (lf 58829979639883) (lf 58829979639883)) (node (lf 1062977070778040516) (lf 747685501624123400) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 112710479093893) (lf 3539325) (lf 1071947978161979430) (lf 112710479093893)) (node (lf 95119232770189) (lf 7822338307344378200092) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 792710508083281932) (lf 16040714443) (lf 16040714443)) (node (lf 7449960551) (lf 130857453862920) (lf 7449960551) (lf 7449960551))) (node (node (lf 1220629) (lf 1116987273641295883) (lf 127556502880324) (lf 1220629)) (node (lf 105015642742935) (lf 8486457131592242069548) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254830104726) (lf 1130534359092019232) (lf 135254830104726) (lf 135254830104726)) (node (lf 140754200363192) (lf 675621313871790100) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 51129237020685) (lf 1026940571136852058) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926090784102505085681668) (lf 1026932871938015290) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376087583) (lf 1130517868967493702) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 7305658333195195957270) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3342687) (lf 747687704002871332) (lf 1409359877)) (node (lf 1368103) (lf 1008926169741606936) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 9150621005030519259220) (lf 51132727140427) (lf 51132727140427)) (node (lf 135805324288199) (lf 127554354970632) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81605370723245044590002182) (lf 9060171800) (lf 104465954111536) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 981870487788011548) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 138001461182484) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449747505) (lf 6051225687487578062860) (lf 7449747505) (lf 7449747505))) (node (node (lf 30238650343447) (lf 1116992772475125814) (lf 1071984269562069086) (lf 30238650343447)) (node (lf 11584825526706189451290) (lf 9150620983040286703660) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691900407449987383320) (lf 1130511269750145062) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 25636552814) (lf 7453205263087864905748) (lf 25636552814) (lf 25636552814))) (node (node (lf 990879889489084556) (lf 1117015862219309152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311429) (lf 1035951066443415610) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332287299617) (lf 720652908340805640) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457321) (lf 127553415872534) (lf 3457321) (lf 3457321)))) (node (node (node (lf 73735) (lf 3359083) (lf 891802892078989348) (lf 73735)) (node (lf 162730942431240) (lf 7822194192156302082076) (lf 162730942431240) (lf 162730942431240)) (node (lf 130305886871749) (lf 9150621013826612281444) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899593) (lf 882802288551657480) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187857) (lf 9329000472) (lf 12752191576) (lf 1187857)) (node (lf 401425) (lf 8043600165833586163756) (lf 401425) (lf 401425)) (node (lf 14698586323) (lf 1130517865746268182) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 738667310608580620) (lf 2056419) (lf 2056419))) (node (node (lf 48929945329673) (lf 918844284475113544) (lf 48929945329673) (lf 48929945329673)) (node (lf 17248428193) (lf 900819988146356278) (lf 17248428193) (lf 17248428193)) (node (lf 9224371956933029675162) (lf 138004279935018) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 7305793440084505690132) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 819740897712504856) (lf 14966579355) (lf 14966579355)) (node (lf 127007083520195) (lf 8043735289215570313288) (lf 127007083520195) (lf 127007083520195)) (node (lf 1153045214564843680) (lf 101165002031112) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3506491) (lf 7305658335394219212826) (lf 3506491) (lf 3506491)))) (node (node (node (lf 614411) (lf 3252619) (lf 936849888703545382) (lf 614411)) (node (lf 26941055131685) (lf 900805692213379100) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 16845881352) (lf 5436465227) (lf 5436465227)) (node (lf 1941613) (lf 909834881834975240) (lf 1941613) (lf 1941613))) (node (node (lf 14027202705) (lf 85771235967004) (lf 130854232637528) (lf 14027202705)) (node (lf 12349489316) (lf 7822320301741961707564) (lf 12349489316) (lf 12349489316)) (node (lf 117112149942421) (lf 1130525562596212762) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 909828289194442764) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407060603027) (lf 1117004865827602439) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 8486511180285328752694) (lf 15235326147) (lf 15235326147)) (node (lf 14832853205) (lf 16845832280) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 6272586621870053474326) (lf 3326223) (lf 3326223))) (node (node (lf 123705863938193) (lf 900819985864507416) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166948361) (lf 8043735291414593568844) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 104463671148552) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 1071984264998666266) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 7453367399271520305184) (lf 1138823)) (node (lf 6778298403) (lf 109958276907032) (lf 6778298403) (lf 6778298403)) (node (lf 99740291233317385855918090) (lf 1117004865827848268) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1062977070777794724) (lf 891800691847462920) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 792726998811541546) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 8486421093999130017820) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 1130511268005314572) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927727) (lf 6272559594774731063308) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981044251920580612) (lf 918834388602028086) (lf 8191291226307494019142) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 8412697176895033917484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 138001058660388) (lf 53332287332425) (lf 53332287332425)) (node (lf 892989) (lf 6125012668180596998164) (lf 892989) (lf 892989))) (node (node (lf 85837127663780156267462668) (lf 119856096428122) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111478853827) (lf 981901273039798330) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101321423) (lf 1130534361642156102) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 792716003695263766) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 765702102512386084) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1035951066443415576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 9150593986731289870426) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941383) (lf 882796790993436680) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433745) (lf 116557292929048) (lf 1071957878195994672) (lf 1433745)) (node (lf 16040468655) (lf 1008892085552283676) (lf 16040468655) (lf 16040468655)) (node (lf 123709085524113) (lf 1130534358286712852) (lf 123709085524113) (lf 123709085524113)) (node (lf 202317387923504) (lf 828747003226963980) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 10256632915856606773254) (lf 119855827861562) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819292335) (lf 954863182198292534) (lf 12819292335) (lf 12819292335)) (node (lf 52232909905947) (lf 137999850078246) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105593) (lf 7674584206371291693076) (lf 2105593) (lf 2105593))) (node (node (lf 2214846491) (lf 1117018060974129252) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 125351439925306) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944727638820388896) (lf 792710503452475400) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260715) (lf 6493974574551758274586) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1237127) (lf 3506539) (lf 1071984265669754916) (lf 1237127)) (node (lf 58827831877675) (lf 8486276978811053899804) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 16845881461) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117020816129425608) (lf 127555160375304) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5435957261) (lf 136348770959384) (lf 107764488273988) (lf 5435957261)) (node (lf 3959873587) (lf 819749697295401004) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 1130491477735243802) (lf 1728707) (lf 1728707)) (node (lf 1859763) (lf 1044926382410612748) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1008916277022687304) (lf 1269787) (lf 1269787)) (node (lf 140750240481440) (lf 8265060179407863906358) (lf 140750240481440) (lf 140750240481440)) (node (lf 1810525) (lf 138001461411888) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 1044942875622146068) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627843104918) (lf 981870486713761816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503777987) (lf 9150539933640156676168) (lf 15503777987) (lf 15503777987)) (node (lf 7181475939) (lf 909808493555515400) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 7305703371390492999706) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1663115) (lf 3449251) (lf 1071957877524906022) (lf 1663115)) (node (lf 24741897609229) (lf 1008892084880883740) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 138002668584968) (lf 5302214727) (lf 5302214727)) (node (lf 7315742765) (lf 1071964470836232200) (lf 7315742765) (lf 7315742765))) (node (node (lf 1812127763) (lf 94567328596012) (lf 114361960693840) (lf 1812127763)) (node (lf 1499191) (lf 900814490588217388) (lf 1499191) (lf 1499191)) (node (lf 117112082825364) (lf 1130494776672829472) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023655) (lf 909831587729326092) (lf 2023655) (lf 2023655))) (node (node (lf 981870491076804746) (lf 981901276059746388) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161633475) (lf 9150611981338590085174) (lf 14161633475) (lf 14161633475)) (node (lf 15101305037) (lf 138004682702958) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 693636811892932630) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 1116992771199516696) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 954875278302806092) (lf 128106595147973) (lf 128106595147973)) (node (lf 13134604257418382426148) (lf 82469277843464) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375437) (lf 1044925284241145888) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548871) (lf 3211601) (lf 747685504979615776) (lf 548871)) (node (lf 11208532131) (lf 123151745237016) (lf 11208532131) (lf 11208532131)) (node (lf 127556839325892) (lf 981896876067078220) (lf 127556839325892) (lf 127556839325892)) (node (lf 128108474425509) (lf 765696601867108360) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 42334217805837) (lf 3219847) (lf 7674737338654227218470) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 7527172387765978988572) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449862223) (lf 1130484879725854732) (lf 7449862223) (lf 7449862223)) (node (lf 7315693613) (lf 111056580591624) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 981879286095626284) (lf 8191246189211708604484) (lf 14161191059)) (node (lf 101717107957911) (lf 8412634126500250615852) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161600663) (lf 138001461280800) (lf 14161600663) (lf 14161600663)) (node (lf 206716307161204) (lf 127552744783884) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 33537319477275) (lf 1035944471588290644) (lf 33537319477275) (lf 33537319477275)) (node (lf 55531042021443) (lf 981894675969933370) (lf 55531042021443) (lf 55531042021443)) (node (lf 8265136760400524181660) (lf 16845881432) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3424537) (lf 720658409657204758) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3490139) (lf 127554086961184) (lf 1335435)) (node (lf 125905692565667) (lf 1117004865827602456) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 8412724220483030745172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13208400242012121219110) (lf 101166075904008) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385041) (lf 94567060045835) (lf 127555698245674) (lf 385041)) (node (lf 1062946280693858444) (lf 8412670146501176623132) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223437) (lf 1130534357749841932) (lf 6510223437) (lf 6510223437)) (node (lf 7449960527) (lf 7453151215494289850380) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537312389) (lf 981884783653765174) (lf 1071967769371279434) (lf 10537312389)) (node (lf 16711622839) (lf 8486511174787770613804) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865689) (lf 1130525563267301412) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056413) (lf 8781343814799604269076) (lf 2056413) (lf 2056413))) (node (node (lf 121506572230797) (lf 1026943869671735392) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747322053) (lf 1117009263874179130) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 1130525566220091472) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 891817189890899990) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 792723700276658212) (lf 11074117765)) (node (lf 1035927981531652230) (lf 126450951569432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939107644646129676) (lf 1117012562409242714) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8781695141208057757862) (lf 1071947978161569800) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302663) (lf 123154631229464) (lf 1044942877501194288) (lf 1302663)) (node (lf 16040452263) (lf 1035913683316555804) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 1130496975025029142) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 811059) (lf 6125039685380314759180) (lf 811059) (lf 811059))) (node (node (lf 13745439023113) (lf 126450682773515) (lf 13745439023113) (lf 13745439023113)) (node (lf 17248542905) (lf 100062672142390) (lf 17248542905) (lf 17248542905)) (node (lf 12765561280206010400794) (lf 138001058709546) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227907) (lf 8191102047635353419796) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 1117019160485757030) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 7822338331533634011208) (lf 56630151028807) (lf 56630151028807)) (node (lf 141302345490593) (lf 127552744161288) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359031) (lf 6272631660065350516762) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4899086345) (lf 3441009) (lf 7305703377987562766374) (lf 4899086345)) (node (lf 90068884532267569981440010) (lf 7527091322972686172188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132676) (lf 137999044263944) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 59930565173291) (lf 114361557975048) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 5436088337) (lf 918820095219302428) (lf 936859785516154954) (lf 5436088337)) (node (lf 1466515) (lf 981879282807029804) (lf 1466515) (lf 1466515)) (node (lf 51132995625029) (lf 1130500273828397082) (lf 51132995625029) (lf 51132995625029)) (node (lf 958549) (lf 828759097855049740) (lf 958549) (lf 958549))) (node (node (lf 50031738724379) (lf 1117002668079775816) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 8412670160794827784246) (lf 5033746499) (lf 5033746499)) (node (lf 6510321749) (lf 1130525564072607792) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 936830092259754004) (lf 3244301) (lf 3244301))) (node (node (lf 10625756950164884652048) (lf 94561892663320) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166964805) (lf 1008916274808094792) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181459491) (lf 693636807732150280) (lf 7181459491) (lf 7181459491)) (node (lf 3211591) (lf 999900282681540634) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 792721501253402656) (lf 548899)) (node (lf 11476983971) (lf 136347495383064) (lf 11476983971) (lf 11476983971)) (node (lf 50033081294923) (lf 1008918473831350348) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307766132901) (lf 891797393312530440) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 95118293082253) (lf 3441021) (lf 936839987864404006) (lf 95118293082253)) (node (lf 90673421238059478307602444) (lf 8412616103305648078876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040730831) (lf 1130493675819008012) (lf 16040730831) (lf 16040730831)) (node (lf 15906480301) (lf 1071971067906097160) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 94565113888775) (lf 936856480538820676) (lf 12013756563)) (node (lf 101717107859607) (lf 8043735273822407524396) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577519767) (lf 1130517866417356832) (lf 16577519767) (lf 16577519767)) (node (lf 1153058410315186360) (lf 828744804740546580) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537319477261) (lf 1117009263874179083) (lf 33537319477261) (lf 33537319477261)) (node (lf 55531042086981) (lf 1117002666804314170) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338127) (lf 1130512371275055172) (lf 6510338127) (lf 6510338127)) (node (lf 3195163) (lf 738672808166719510) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3244383) (lf 828753601907441700) (lf 1597603)) (node (lf 125905692565637) (lf 1035944469373550616) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 1026937270387376212) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 135805726957799) (lf 909817289648668680) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385055) (lf 94567328481304) (lf 882798991359115306) (lf 385055)) (node (lf 7449485359) (lf 8265123215508996046876) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 1130494775867523092) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040706222) (lf 6272568601973985820684) (lf 16040706222) (lf 16040706222))) (node (node (lf 954848892909928580) (lf 100064887128118) (lf 1044957173300052048) (lf 954848892909928580)) (node (lf 1414163272303001642) (lf 1026915280154820652) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 66526426767385) (lf 101166210785318) (lf 66526426767385) (lf 66526426767385)) (node (lf 140754267504860) (lf 6493974571253223391252) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 121506572181645) (lf 123154631311456) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571875973) (lf 119853881704506) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332690018337) (lf 138004683096174) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 891795195497594902) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3408231) (lf 127555698196516) (lf 13221798021)) (node (lf 3288653833) (lf 774704901707366428) (lf 3288653833) (lf 3288653833)) (node (lf 130306155323595) (lf 9150621011627589025888) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835916005) (lf 93464394285064) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695903) (lf 7113736199) (lf 936845485422542896) (lf 1695903)) (node (lf 3288719405) (lf 7379517379178834346028) (lf 3288719405) (lf 3288719405)) (node (lf 5704933443) (lf 1130511268676403222) (lf 5704933443) (lf 5704933443)) (node (lf 2023651) (lf 7453205258689818394636) (lf 2023651) (lf 2023651))) (node (node (lf 48929945346057) (lf 136347495383051) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416589985) (lf 8043681236124437119030) (lf 12416589985) (lf 12416589985)) (node (lf 122610245066907) (lf 1130514568553513002) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 104465953882132) (lf 3449251) (lf 3449251))) (node (node (lf 14966595743) (lf 136347495776267) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106405347334) (lf 8486421118188385828936) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1013431976714698912) (lf 738671705165299720) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391803) (lf 6272640667264605274138) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106507) (lf 3359091) (lf 882806693175001126) (lf 106507)) (node (lf 94569476931722) (lf 8412535038512355262492) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854107422429315212) (lf 138000118136840) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13355938164705535279146) (lf 12751405064) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14026940557) (lf 1035913683047514123) (lf 127557308973136) (lf 14026940557)) (node (lf 12416606357) (lf 94565114003500) (lf 12416606357) (lf 12416606357)) (node (lf 102762974708232082422267924) (lf 1130512368456482842) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147447) (lf 8781442889593360089100) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590831888008332066826) (lf 1026932874555457612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 8412697182392592056374) (lf 13356277955) (lf 13356277955)) (node (lf 6241820701) (lf 138001998348358) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 1071984264596013076) (lf 3211535) (lf 3211535))) (node (node (lf 123705863954589) (lf 1008900880973791256) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964745) (lf 1035937872572366920) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007363) (lf 765694402843820040) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 1044942876024799258) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 127555698163744) (lf 1204357)) (node (lf 15235113123) (lf 1008916274136809496) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 9150611993433217990732) (lf 58829979607107) (lf 58829979607107)) (node (lf 1062977070778040484) (lf 792721498568917000) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 112711552835717) (lf 3359103) (lf 1071984265803972646) (lf 112711552835717)) (node (lf 97318390243469) (lf 8043699236229295472668) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1130500272888872972) (lf 14966972615) (lf 14966972615)) (node (lf 909419) (lf 5682263784414951669772) (lf 909419) (lf 909419))) (node (node (lf 46731190542357) (lf 1116987274916986924) (lf 1071984267817238596) (lf 46731190542357)) (node (lf 135802505322647) (lf 954857686116761644) (lf 135802505322647) (lf 135802505322647)) (node (lf 135254024700054) (lf 1130494776941264932) (lf 135254024700054) (lf 135254024700054)) (node (lf 2056411) (lf 1044917586854330388) (lf 2056411) (lf 2056411))) (node (node (lf 85837127537679366701088780) (lf 1035947770123173978) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681079912863791333380) (lf 1035940071326974010) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913153249393756454942) (lf 138001997561926) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391773) (lf 747680007421476886) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 1044926384021225508) (lf 2483101701)) (node (lf 3691307043) (lf 119853881704472) (lf 3691307043) (lf 3691307043)) (node (lf 59928820162635) (lf 1117009263874359380) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108608413863) (lf 765703198936973320) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187979) (lf 9328607256) (lf 909828291610361904) (lf 1187979)) (node (lf 11879702699) (lf 9150566931048665137180) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 1130514567077117972) (lf 123709085556937) (lf 123709085556937)) (node (lf 202317522370640) (lf 6125012663782550487052) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 84022336846697872777953286) (lf 112159514787898) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094124077) (lf 1116987273641803820) (lf 4094124077) (lf 4094124077)) (node (lf 103972048137830297449857048) (lf 1130512369261789222) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 25636552798) (lf 720657310145576980) (lf 25636552798) (lf 25636552798))) (node (node (lf 990878240020267148) (lf 1035953265466703883) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 123152416636986) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517712) (lf 738667307118723080) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162411) (lf 6051252716781923729434) (lf 3162411) (lf 3162411)))) (node (node (node (lf 188423) (lf 3391851) (lf 936838888352776228) (lf 188423)) (node (lf 1400875) (lf 8043555121041219354652) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1117018059967381604) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117020816129425608) (lf 891809487940616200) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1140957193) (lf 136347495104519) (lf 15570813112) (lf 1140957193)) (node (lf 11879702701) (lf 8264961094718503436332) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 137998776336406) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 1044925282898968588) (lf 2056403) (lf 2056403))) (node (node (lf 48930482233353) (lf 954873081494143048) (lf 48930482233353) (lf 48930482233353)) (node (lf 104465954111648) (lf 9150485880549023481910) (lf 104465954111648) (lf 104465954111648)) (node (lf 9224371956933029609626) (lf 1130534359763107882) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 7674728321559367811092) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 900805692213133336) (lf 12819095703) (lf 12819095703)) (node (lf 13893181639) (lf 8265096218100487585864) (lf 13893181639) (lf 13893181639)) (node (lf 1153045214430625952) (lf 104463536914440) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3522875) (lf 6494019610548032061466) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155211) (lf 3375481) (lf 101166210547750) (lf 1155211)) (node (lf 33538393350187) (lf 918820090991296540) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465223) (lf 138001863180296) (lf 5436465223) (lf 5436465223)) (node (lf 893035) (lf 936856480001851400) (lf 893035) (lf 893035))) (node (node (lf 1204243) (lf 1116978477548142603) (lf 127558248497246) (lf 1204243)) (node (lf 12349489300) (lf 8043681230626878980140) (lf 12349489300) (lf 12349489300)) (node (lf 121510330671253) (lf 138004279803930) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 936849886958714892) (lf 16712130791) (lf 16712130791))) (node (node (lf 711654513434574986) (lf 1117004866834595916) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624729795) (lf 1008906379203444790) (lf 13624729795) (lf 13624729795)) (node (lf 14832853197) (lf 138003608961118) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 828747003898052630) (lf 3178773) (lf 3178773))) (node (node (lf 15100813469) (lf 954863182198259736) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852041) (lf 8265096220299510841420) (lf 48933703852041) (lf 48933703852041)) (node (lf 59930162520133) (lf 882787994900283400) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195211) (lf 6125057710773940551712) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 882793493800976416) (lf 1204359)) (node (lf 6778363941) (lf 1117002666804314136) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385788735498) (lf 8265123246295321624660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892455) (lf 87966836064264) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 1044931881982099498) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 918820093004709916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 1130512367516958732) (lf 1712209) (lf 1712209)) (node (lf 909391) (lf 6493920523659648335884) (lf 909391) (lf 909391))) (node (node (lf 10182981046450943836164) (lf 918834388870463542) (lf 1044949476047454278) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 8486484153190006341676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 138001461313572) (lf 66526963769429) (lf 66526963769429)) (node (lf 761917) (lf 6272586620770541846548) (lf 761917) (lf 761917))) (node (node (lf 85837127663781805736230924) (lf 1117012563415990362) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125907571876035) (lf 1008922871206674490) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321375) (lf 1130517869235929162) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 101165136805910) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 1044928583044513828) (lf 4630618117)) (node (lf 127005875298467) (lf 123152416636952) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140421) (lf 1026940568922259546) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407143297191) (lf 891803990382395400) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 116557561364504) (lf 891817191635730480) (lf 1695889)) (node (lf 11745452199) (lf 9150593952646429409308) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322191048) (lf 1130488178931875862) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958563) (lf 855768600991186956) (lf 958563) (lf 958563))) (node (node (lf 12282159251) (lf 119856096297018) (lf 12282159251) (lf 12282159251)) (node (lf 12819292319) (lf 981884780365168694) (lf 12819292319) (lf 12819292319)) (node (lf 52232909840411) (lf 1130525563401519142) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105569) (lf 8191093040436098662420) (lf 2105569) (lf 2105569))) (node (node (lf 2214846487) (lf 1117018059967332363) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 1117018059967332410) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025212113) (lf 101164465094664) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375405) (lf 828750302701420570) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3539307) (lf 6494019617145101828134) (lf 1368199)) (node (lf 58827831894059) (lf 774704904928591900) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301325) (lf 138004682154094) (lf 121510062301325) (lf 121510062301325)) (node (lf 136355080093896) (lf 12752191496) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 2214731785) (lf 774704906874748956) (lf 127556503666756) (lf 2214731785)) (node (lf 3959840803) (lf 9150404810258172526636) (lf 3959840803) (lf 3959840803)) (node (lf 1728659) (lf 1130493676758532122) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 6494019602851450667020) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 1026930675532202056) (lf 32437673631771) (lf 32437673631771)) (node (lf 140749837828256) (lf 8412634131997808754742) (lf 140749837828256) (lf 140749837828256)) (node (lf 6510321755) (lf 1130511270421233712) (lf 6510321755) (lf 6510321755)) (node (lf 3260681) (lf 7674737328758622568468) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 1008892084880637976) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 8265123239698251857992) (lf 15503843527) (lf 15503843527)) (node (lf 6778806339) (lf 936830091722391560) (lf 6778806339) (lf 6778806339)) (node (lf 3195205) (lf 1044931880908357658) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1155085) (lf 3473785) (lf 104464745431078) (lf 1155085)) (node (lf 33538124898317) (lf 1026906483658801180) (lf 33538124898317) (lf 33538124898317)) (node (lf 6375989323) (lf 16845045768) (lf 6375989323) (lf 6375989323)) (node (lf 893029) (lf 909835981346619400) (lf 893029) (lf 893029))) (node (node (lf 5570224147) (lf 900814492802809900) (lf 15570813016) (lf 5570224147)) (node (lf 1396180759362289702) (lf 9150485875051465343020) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 990909030104334484) (lf 1130496975696117792) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 7305793435686459179020) (lf 16577781943) (lf 16577781943))) (node (node (lf 981871590588432522) (lf 981901276328181844) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 9150620988537844842550) (lf 15235375299) (lf 15235375299)) (node (lf 15101304989) (lf 138001864179780) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 1044919786011836438) (lf 3211543) (lf 3211543))) (node (node (lf 2885984291) (lf 109955995090968) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035271) (lf 9150539935839179931724) (lf 128107132035271) (lf 128107132035271)) (node (lf 13134604253569890156580) (lf 999881586956746760) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391821) (lf 6494001599448057430048) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p41172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33d69368cf5038e32fa936c1c3038a3362935c66919a549a6038807319c9499e67381c31991498603b81a92429494e442877c800f001c162805f0db2494c120523b80ae48ea92fc0b52437486c3ac524d858a017c8fac3090481001e39282c500ee496c15089050e2e0064015802f245e498405d80cf0376076c0e6809f013610bc2188181000e075c8fa4007805648bc0fe8725058a496c15080730566497c02b800724ca339c6b38d6301fa121c29f8669083a49340b7526584a209d463d9263856601cc38b84810cd22c8413187b90e8a1dbc05a80e519ba14fc68940079a36337c67d8d271a4a03f40728006a4c30b141a083091a3a356c1288c72a4bf1c94162925b054249741a08309062a332a92ec02b245e00bc38b80cf03b6075c2178cc9198632fc6698cd904ea19a429f8b20a3eb47d4663525386120bd291ac72301d60d7a690cd2118d60fa469151f599fe35146728d531a9e0394157807101fa001e243853f000d2416392890524a601dc8fa8c85058a48d4150925b841e09c26c8c1ff00e611742288d911b4a010c1b28010a3f3187c1e84c85a3ea34a46a1824d190947d69298905052e35ac8fa805f058a081c8fc8240a4b3068c9205257849e35aa92ac8870f1d494e482923524a31c9415182a700f60b04927c20904e11fee44287e48f2711dc02d81c5016a1dc43a487e907911d2e443876e800f05bc3c787930e8a1d2c3b787fb016a001c20c4905920a35f2926c79310c21fea925c79f03c948de07e8057246d49260729244a48f034c239924583c6490e05a921b0f3d490638b923f80f205ea90bd217030a01dc653523d8db21b3402e805f063e483a91dc0fd247302d491bc77124631d243c08138a45f074c90052218202050a65ec77d110a1d62482c323120a48946ab8727241a0d141a18d151ad64884072827504f234a465382f300ee011c04d8cbd030206cc64281d32402054401a80f703c6488e08c92198f4247de4438778920b24146be832323ee0d02482d2310e2e241c4829223244a355c36b86cd0176076c0eb81d3039a36b466d8cf901fa48649175235868635f2912c07b244948ce228842aa32b01f48ca52318e2e1b5c36681db03ae074c6d68cf90a7e48be6d2922da362146a915c89b2453223442b52278616050a90ec71724394896160826ca447488468a83451af948860dd8717037a06fc67c8cdb243f01e490ec10902fd486e442876ca43333e468a9217242601c439387170a7e2c84573825f14ae05bc0da81b30f1e1e4c022809f0e8a1d2c218876f0ff6106405a836501ce364422e8da8a42f06040c18185197a329c90ac0450135484e38b848308fe48466ce91b11b49483e06380c90681483605d920b817a0d02904c05f058a481e103824090d3017c162820704851d463a88868a40b1bac39a91410e09480e39386d7075613e2900c71723ff01e40bf51438dd6450a8fed1410e0d47ee36b86cd07c2125c28a51f9861235f28fbc2c5057635ac8facd43049e32123e5c3a70eab160427c42138eaa1f2a108c21104261b82048c585012147ce11a82fea3e3194c386470989da205438487538ea622028f7c56b03c216e28f6c167033147ae43b87578eae225c8f4c6eb0e6d479e0ef835ea3cb0b8c17b51e18df647828f1c6fb0e7a47861938710a3bf1b0c39b51dd841600c28edc757112e47628eac4d323a947663798736a3af134c2c191d5825613ea3e3c8990f8d474e2db91d1901e223441b51cf8aee1cba8e6c799102321f440847898ea61e228e5c827107a1f5240fc899103d47260fb85d68e9f1d3c3e48300a38f00ac01685f2812307cc04881b4a38b1b548b051c38b021a2c1d88466a3831ccc35b91bf912e226443151bd8e0a16dc264c87b10fa20e225fc4bf017e13228ddc6150e5a13e28dcc6f305fd46de00b802d077546d6160826aa3671cac2bd81fb039a0d628bdc37722f546c603e849106ee10ba8d7c62b0dc11c5639d8714a35b02ec05f85a4a35702fc06781faa3530fac74251a780c21bf41f04001800a000c000847707d60f2409c91a58fd6468e43087828c6b0f8431586350dc146860e785a4a33f03140658030a33b19fc8cdc6e50c064666390884510fa223a105c20b041a1b82289c6fd0a26018424883e0a32f01f46409195892610ba8c9c6f90e19464624d80d2a31f15f4236518d8d9e1b6c28a518b8e7a1c52415c88510554626080812ea30f15f423851858d1e1cba8c1c5c523031234263517f895e1f944428804a2fb0af4358517b80fa124421345198a321b4428945c98b96172439751798b8616fc3975177891a131c05d85a4a2eb31ec29f8c80a2e7073c0fd873f0b821cba8b8c5150a261bf48b7516980fa0dc48b4516f891601841fd836f07c145b60e785c522d712342d2516988961224213516789ba137c36f82f522cb08c41148030a2c71bbc2968708a2c31614397515f8ac6104c33d854122bb1c8440f915b913222228acc6e30e0e17f48abc879108722344215155850e1f0e39087c310d622428a9c6d722a31a3c8a7c57d0e5d453636f86d103a2074c18e514b8ac6104c2a351498abe150a8a3c4b5097a034a8a2c6e30dd6193434991438e0e1cd48a0c877227f226444b513d822205e289dc6e30dde1c2289cc4d709b200c289bc6810ad2110a382c6e30e09) (ReplayFast.packedGroup 6 0x330497c815118c94c1e6758cab068a33740a88c66a60b04549828ceb068a4be49738cdca60b1c5c081929302fa4bf40d08d07029631d2979c6d925e635b2981c6cd0dae1452980c14718e94bfe2c4851490f721f443d52fd99d648d466652fb8692494297cd2f903ae48d41858143020232aa97cccbf252632a297bcccb25eb48d4674480f911a203a979c2f7252633a2978c42f1b054bbe1388d48a5db0d0c67452eb894e2e62974c1f706b94b9e0a58c66a5cb360c2408d8ca5c7074c1a052e1995a0d7a91ac1d124694b7603c871725b94b7e03c8717006600d464d8cb525bb040c0d2817ca4c30b741984cad81d64982643c14b028e32b492c8c86a5b70b243abc48f0d5d165616687070e8a21dc2ca87568ef31de4443875aa5b34a4c17b52cd99ca19a467840ab859a4b3400380ab25b14b3605592cd25b334c41278c72a2eb45d463352d7894e104c6cf52cd85924b341a083150d5618fc96992d58dae1b3428d52d389361aba966c0ab059a073493f52bb891e034a92ec2ab055a34aa68bc49b0b49274e02b8d5324ba071c09e40ab859a02ac3a492cd13a64aec1848c6d04a20bcc68b52bb81560b343a48caf85924aec1a049d385924b441a286cd0dae274c02f83090682091c0ed863f0a35274e39381b3198a33f46708caf028a060c4e952d183ae0c2c1a052cd859a1d2416481d325994b3e1288d16a57b0b243575293820648ba90ac0bb01824852913c05d03ae489a055c0ab05924a4c95dc0cf0d5d4a4e05582c92599465e68681bf19a502ae63e80ab03760ab402c92250e2e4a4c5908aef049e4aec0b4859518de320c63382012402098c0158017005a03dc08187bb0466465c63188750c2231ec3a38c7706ca0104008529398fa06ec4829225068a4b1c95e92cb00f24a4c06892cd86460d02965d2a7197e06f466052bd98fa0d140dd9235255e06f495e52c7837633fc0de81bf19ca48d466352938cd2093c0dd871718ca31ec0e1842f18ce00b49004c7d859a1d123dbc8850f6d1d164828749049e1d14240848524f11d164828749258e093c0728059055e001c9658c6f00e602d43b787450f7231f415782d3040201cc38b86d50d9a098c3348c7b24f246c4310864d252531f61008073055e09cc92882630cd231ec9198c7ca59701ec160826d24a20a5495d52c98e2e353c8d88d4ca58f1d241a292bca58b1c5c21592ab08624b0e019808aa5830804310823ca57f03f493952bb8496093c635474183ae0c2c1a2834105824aa491a92690e814ae63d1875d90ea1d723a0c741246a4abe1278c668e8301740a18101255e1d043cf92bd2572093c63152b9a5764ae295ec24f18d14aee0a8815318fd4ae61278c690306078a957c059055e1db405a8481090a093c93cc71718f646c463c4749920a0abc00392af24f21d2402e81d706160d141a080c301a20b046958143246a338467e81bd25621c9c38b802d020210bc65781b31a72060c33488f1156a02d429f876d1a7e1d042d2879f0b4e079a3a4c00724f24abc4828717198a1d240df81c719fa34fc8b686b51a7549e6036807100e6338469581d324f14abe0708c6c8e93001c6628057120a4ac415780b50ee21d243c092af068a33f295bc2fd24e54abe957814b18d94abe95792b580ae04e2959c14b03c54ac638b8481090a34e48d88d36a4e7015c93952af81ee03f495747cd91321f32957d22f19c14ab60678340a5571c5c03e91b10856327c2288d94a55303940708c68a54f06fc0e18cdca54b1b6436681cd068a0c7c1a052a39a7218846c94765910e1d92950c71719c233c431091b119dd456e365872122b621ba94fc8970e6d4a7637191e9112f1c848ad8896a53744fc42052999b2a142c6d35297808e026a3d5c7ab110e1ee294ac1f706bd4a4e34b8b32a52306f40c280b501164a3e3b688850ec54a3634b8bc0a46712249194775890212146c9474d8fde02d43a68774a5171d24944c77101694a1e05a83cb0ee24a1643a87e8a507016402d8d36a503188493e523380ee1c5c919527f8e460d7a93ec36707a149ee31083caa4f348041609277805609c293ac2c104e149c692c8d02a43b06f40df8ce7243a33226adc3451ab549be38b8481090a49966b191b11ac1498e33483670a7e107a91ac079243934668d88d98800f001c9289225120a346491a8d46a4bb03dc07e922f19c948d648280071a321c8c1af9235120a001c68c9251058a07341a082fd062a3264665805f24ba070c07e805701b609e4159807324c64994069847324e5499607986b51ae5498e03e89130cd235c292ec6d919d249040d082f6a46b24140038d191ab547d603e848901a534669289225058a017c393871706120d141a082410182033c0dd81db03a600bc0fe8207036a10bc8fa8d191a06339c64b8d1b1a8a359c6b181850a7e09f452b4d1980ae346491a926304ea09e4647523580ae49946924d198e4e06d438b8c931a32339467f8d4f1aa60a140c2853f14ad47d60eb80c1244a49746634007858a017c003820723ea1c8c91a81cd06bd496e43a8780a46b0b1491a8007040e01dc92d805f120a1c8c1a080d306be0bf418a925924d2090c9378ce91ab635e415784730c6e332c02b80fd24e20384939c0b50ee21d243c0813ca4e31b5c3668c7d091a146a63ec6b518f949be66581c319d1)) (q (ReplayFast.packedGroup 6 0x35fc1fa8d86a4630fdc6c3522d8c7e33ac07e80710296037c0dd80cf0176015409c877d110a1d8c3cf922d03ca169c260843108ba4b0c64d522d817603040c18185196a326c022845d0139484e91887a2a3f348c43c84dab8066061404446a58376033c0668d1b04020ac405a823d24de187c3598d6a8c7f074c3528d3303aa48d406780cd261e4b7467d92130c7d33ee38b86cd0dae01cc03a922d1a9d18fe98781d31a924c940e481d30c7e052c683463f83a64b7c8fc8dab264a074c0dd80cf019a031c06080550e2e33ec0be802b005a03dc21781370f0621843b987eb016a0acc1218d831b1a187c31f927d1b0147e606b91f8a6530aac6ae4cfb83a606ec06780cd00aa33ec8fc9329016a0acc3578d8ca65336ac99281bb00aa4ca43b851f982ba32ac0e480cf019a037c0718d0f191a48cc8fc8d0c99f706040ae8cab0392074c0dd80550e4e1c8c03f80d703724cac12c827d016a1db4442879f19f60bcc1ad532b81ae36ac99281bb00aa02243b3932990ea1e0409d52dd83aa074c6c44dad819e033423e84811b3236b46d7c63f0d6536ae6d781d505fa1a9469f930f1aa6057465580cf019a031c0608717048236ac01792a9085e36b43348da29b5f1a940e98d33019e03346d79213890e1abc9094dafa61e4c940e98daf0fca1fa43f5888510ea21843b187710f06352496e82b31b1a4aa46c551f98cd24ca2690c0cf0182015438b8d25236210bc691836106e234841e44daf9b5e4caa124c0cf019a031c06087171b0646c42178d81005e0d848fc8248a6570bf40e980cf019a031c0608717048200bc9784dafa61e0bf40ae8cab019a031c02a8daf0cd2091c6aa861f0c6e49f46a65207819a031c9034daf85fa03340638055048e187c93e8d9b1b3a18dc6d74d9b8c7e4aa46cd532787d20f2a990c61f04854aa606780cd0c661aca352d32503924c8435280df2552340a352d321264e057465581c903aa06ec06780cd00aa093c1268d031a361a94430932aa65f121c909532d9a1a46c4685532b8f0606ec02a814b02754c861269320a6531abc68a5321a64e057465581c903aa074c0dd80cf019a030402a87171a0e347c06f814b2616352435288610f061e9409b81e301ee4c82993c15d195607240ea81d30376033c06680c100aa1c5c6838d89049e093411c823b01be357468f930b1a9201cc3578d8d090e19a405a8d830ee246c421788751b020d843f483d0a64b48d40e98ccca6471c5c23f848319a646c46685321830205f296ec1d30392341c0a581bb00aa4b7465a80f902714b760e981c91a0e037c0ea8d890376033c06080550e2e4b740818c9b02fa01bc0c080b508fe11e424192c51b0533ee0dd81e319f51a96158820100e61dcc3d780b5047a187c35286b3242636b2971c2bb25c51d2e00880b50e961d0a927c1571ae9346e68d8d4500f6493a985c20926154c7e2178d628fc321d43f0531d8202489a3f7c7d90fdd4c6e03b829304d94c6615e86aea51f4a3c05a53178ede02d298ac03500aa037c0c1806b26271de408c531183764904965530f80f64b9a986c181030a4a5c64c530b80f60a44137524d840e493266bcd1119ad4c2602a80d7261132ce0a38cb2a613022403593078eba1d9a982c0fd026d1d1602f8744a60347f412987b510fd47f637191fca5b30adc1384cab8b2a0c8c65547cf911a1f3a643c05501be06fc0f1813724b61e8a0bdc0790e2e05ec3939201020606e403f9235190d32ae65592350b2a1b6436692d90639321e6438ca902a23302655ccab18cd4abe191831ca41f202c3ec876a99574abc655859519d633a41848ce1049a483a94bc07701da0a5c94b52f38692339a957c115255e1652973c20f057e09c2957c6d906460bda953c2b904814916383921d8e4221e4446888a8f6b21ac3da521b816a486c0354d119a2233040ab8c649a23053c0a68c6899af335c688814b18fd483e1798cde93f70af43ab49498d5e336a469c3d90a351c2637184cd0a4e158438447538ea620523a2c2b9240d165697985951292252c3a2930514191d162ca874525fa32d49808a0c8e8b16545a389491296283498593068b2b1c9c38b8595125a24bc90792f3068a0d0c46992352526074c1a0817b059206e403f89fb2612321c63481bf028a1d146e948d386860d1466e921d058a0b2446992f8a43b4b4465f92e713f5483e6b692fd0b2a4c341798cb5260227ea8fec6eb0e0d16562ca92f299ef1b6496c48d3a55e339a2caccf70de61c5c39182f30652165497e8c5d19d632d403c9301149628dc469835d039205ec0fb8a3f0b1a47f48f448d3a5fa32d4980813105ba1b3436b834f11a60cc43eb87db11464bfc8f448d38e4e0cdc19c89f113c6233e14b81b88b2b0ca467b82f30de61c5c1a2920f06864a9c03c81d3261605ec1a08a4b119e234c51b818105520b2437189050b2a340c90e8c7124de037c92252f98e9234b2953c2f305ba1c9c98381b319ce278c19c83310fa2319c43e824f0f920bfa67bc6d905ea0be408a930d068a4a4c907834325f24a9c66f8ce704961d146708cf7059218cc123530d8db20be436686d725fa33ac68f81310206480406380cd03aa31d41268d8b1a66146c31b824690432234410530ba46a1c9c38b83450686074c0bd834103720b2403f9309026a321c3a28c70a613) (q (ReplayFast.packedGroup 6 0x18c06780cd018e030438b8cd90a7e334c217932106e2333a931d32324fa18fc031930f24d206ec02a813103ae49ec6a48d8d056602d43b788870fee4cfc9318d82a67f18fc031930f24d24c8c0dd805524fa36346a482b3016a033c06680c701821c5c99ec42f26420dc46bf4163878a1b3436b8163267a072c0e7851aa67b4bbc0ed92ef03ae4b561e292d4a6774bbc0eb824900c60d0c991863f261e49a40dd8055016a1dc443a87811a0a4ce69998ccaa5df0604991927d049218fc031930f24d206ec02a8d491b1a341c1598183030a02d465a8c9b0ede4a5c90a88871a3e09cc3a187b925dd3486139863f00c64c3c934826104ca07fc69486691a414cde0e792d499db4c8c93e80630c7e033c06680c701821c5c993842f26420dc46765335886210aa909c1470271330e6638c89198648540ff9212a66701540a58138a66302ec996c0cd05b54cae344915aa64f018c987863f259b32ac9668cf8883f19a420f53218ee221d43f48361005e01541f4932107954c9617e8240a64749f424292f1920a36328fcc14b23f14ade1a18d76a5530d0c6654d278eba2022124c0630492357400392a91ad1092606780cd0d5e092213dc74d079d0926693863f00c64c3c93481bb00aa001c68c92ed1a0e33ac62e8d8d1a9236240e58749199a02d407e876f0492221c334853f0f1e1ee43fb817102de107420f832d065615c4398800f06da0dac13d82628e93120438b8749090e12140e78c9c99cf46c46d1427b84f6456a124c1bb19ce02d43b888750fd24adc12452ef80c64c3c6a4863f24d2033c06080550e2e00dc0ff801104c60d8433492f09a4f018c06780cd0d5e001c9878d190c7e018c9879269037601546758d8d0d3e349a962c14b190d349e05a82510ee2347c6938875240e33343c082fd2543052c98247758eea367423e8da4a4f74c946c452318eda02d26d5d2331b05349e68f8d6d061e481a68cd3291a91018e06780cd0d5e018a684cd690c623582673c71708fe120c6c186a5a3623602031c6a503ae018c66fcd8d056a34ca031c6a503ae363435281d72656018c6c44c9d9a32368a0c4c209049a349a031c6a503ae06240318d33019a093c62dc24d1a35018e0c4863f00c62526670824f19cd062624389490c7e06ec06780c100aa1c5c0c48cab19c2316c9348ce5259a02d433491b1085e1dc49508cef06c20dc443a8ced0fd24c9a62dc63f2616093466f41898d4a072c0eb8d07090e25240dd805500e202d4031876d110a1d8c35281d700e203340608d4904da4c6c1398dab1935018e24389490376015403880b50ee221d43f4876f110e1fdc3dc878f0eda22143b186a50396075c06780c10e2e06248d8842b085e10c41b08c5b06e2127c9198d09193a018c64f8185258932760388d35192200e40c2808a80c701c402a86210796018c1f492911939342602a8cfd1a16342465fc621264d316e06080cf0e2e1a940eb81cb090e06ec02a8071016a1dbc443878f0f721fdc0c4842f06c246c43b888750fd2316c67e8d0f1a160fb493d4c5b8d4a072c0608717019e075c24381bb00aa01c405a876f110e1e3c3dc87f7031210ac21891b10eda22144028d851b0216c41f684ae831301c424381bb0e2e341c699923118ba360c29f8669175e098c20e841f06560cb4398818892931a940e581d70fbb037c68346a58d4a03340608cc50fba331c1388209049a330a3eec6a5019e03344a486a5198a0ac49958cd926464bbc31f8cbf00e2316c0dd80cd00aa1c5c3ee8cd30a7e19a45d7873106560cb466692a51982037c05a876f110e1e3c3dc87f704c6107420f81898d1200341b5836d22b606240b747dda5de18fc65f80710376033c06080550e2e46c4215842f19a210c4016801b06c20dc43108ccf00720fa41e587e50fce1fa4442888710ea1f743a18771072a004405a84e501f6037c06b8ca9198232240d4812ea6571a940ed932583b23332977c0cd018207f41008271198d1d2638b8481090a4cb2352c7490d4a4bbc683824f1ada0d3c6ae531f8cd23522977c0cd02621a943a492a5049e34141a18d02a5db073c0ed8d06a5bb04ac27f4871911a21c4365521384e609823a4c6a519fa033409892a51a651a9690986a50e9248de1a18d308e93484c35281df019e0334696927f0d5e1d22352c1db01be18fc0dd80cf0182015438b86a5246e4b743d187a510ea21843a387810ee64bb41278239046e339c6b3807101fa02d4008847f06c24c7a976c14b037601540018138a5bb48dc352814b01be06ec0f492dd0f0621843b981db01be18fc0dd8055049e08e46738d6700e216c405a8d6524de4b6c6b552dd8376052c91b863f00aa093c67380fd027148de0ed83431aee48dc1268d1ca46f18fc67480710296037c0dd80cf01820154985930d1a8e078c91b82b10f4a02d4430847908fe120c3b492c51ae11a9631f824f0d4a1ebe9768ce68d4b06ec127814b01be015403880fd260a321c3c18181030a21843b987af049a1a941a18c99252e3472909d2131a6549f606780cd0d5d47e607e807123f205b2909c63f0296037c0dd805519d603f493e81812426078a93ed22d24fa00cc01b8c9b1a3e4a5c961c24f1ab949f631f8ceb01fa052c06f81bb00aa01ac3ac88850efa04e2918c0cd018207f410092eea45b0f8c9188d85245a) (ReplayFast.packedGroup 6 0x3644354861f1a52366e02a8483251634d26c8c0e101ae325a69ac0550fd20f2c1f48d35049e357a6c6cd45049e34aa6bbc2c7057a3482207cca9058e0af415480d1018614fc38b8d21236210bc1b0840f1aab34ec1278d64881f103c694cd37049e3582690cd6319cf093c69c4ca98d5e14fc36686d709321254654851a99b70d246b147dd80f609c4010872500f609b413880d304121f72124c07b25ce0922667c02301a5330e13a80aa99774b446bb418984e2062469f4cb7892a1aba654cd8305924b446b847dd81de0a9a3c9c07b058609c40178717092a10ba3a4c2a90d5d18fe16186ae881f01c407183ed0f2509261388d3904120934692406380c6073c0e5930282c736246c28c9b0a7e36aa059cd531926354429f92331a9d018e03180e101be340c05983431a0902ce3ee806380c618fc06780cd0e2e058c0598cef236236bc99340b382c618fc031930f24d206ec06780cd00aa02cc12481cb039a073c0b68cbb016a1dbc443878f0f721fdc6c08daf19521c5c6c091b11a92363466680fd02e20ce41968c5d1b12360c334841f083a003c1b5836d0ae21cc49958262849302cc0b1863f00c64c3c93481bb019e033402a87170492076c0ec816d24fa1d2420791b119521e3c443876f25ca02d2654c16f01fa33323a4d27d0492076c0b180cf0e2e1d246528ca7a3624b92652cd9d1a161dd423d818525551d260c0874924fa0334067806302c609240ed816d03b202cc31f930f24d206ec02a8717016a1db43b78885110e1d643fb8d8d1b0246c46668d071b0648b40a5841f000a01aa3a4d27d019a033c03181630492076c0b681d9261e3294667424980c64c3c3a4927d019a033c0b1816d120a0acc1248c898686351a3a4d27d00c609240b18cbb016618fc98792690376015405a87490686075c482863f00c64c3c93481bb00aa02d43b788870fee02cc38b8c89194e46c4654800d01fa107c6694ca99a0a18fc031930f24d206ec02a80b50ee221d43c09338994f058c6b74c8980c61eee9878d468e931dbc44387f70f1e49a40dd87170e9205bc0068d491b0236348d8841f1b051d2605d80c10e2e06046a48d8d1b02341c8d88183030a360c65a8c9b0cd2011420e8431013902ce0b180b3039a073c67641dd99b214fc66940b382c6018c06780cd0e2e07740ed816d0166103c8d88daf25c9103e0ed81631b0105b613082b31b0236bc6c640b3816607740ec81db02c618fc031930f24d206ec06780cd00aa1c5c05a876f110e1e3c3dc8d81236236bc207874902da002c07e826724d6336a3a4c1dd0ee221d43c081db0b1206ec0b5927b1a0d103e0ed806304c34c3c6a440b383ba0764644927d01661d2468a40b380c64c3c0b18ca5016605940b38181049218fc93481bb019e02ec02a8183030a103c23d84812556334c65b8ca1252e4854692827303fe09843dd88750f024cca207c185016605940b38d4b242e329c23a8415081e09cc14b8da9173209946948d910f7621d43a34ca5a59212046ab4c8983ba076c031930f194a4d040ee863f00c64c3c93481bb00aa02d43b78771110e21d43dc878125da05940b3818103b2092431f8063261e49a40dd8183030a4ccc6548c89252e330a667c63f00c64c3c93481bb00aa02d43b888750f02058c06680c71a9a33fc663814b260a0bf412386371aa932960b18063019e03346cd86b283bb058c31f8063261e49a40dd8055199e32ec67381dd1b5a241415980b50eda22143cf8ca51a4233649598d129a43018c9878163199e18fc67381dd1b5a24141598cbb24d206ec38b853f23f246c46868d2119a547e60b1863f00c64c3c93481bb1a163344690c14b2475329631f8063261e49a40b18cbb037601546678ce703ba36b448282b3016a1dbc44387b90e2e06040b38d21194a3662690c167030218fc031930f24d209240b18cbb037601546678ce703ba36b448282b3016a1dc443a87810fd21dbc44387b90e2e14fc8fc91b11a1a060c0c28cb719424a5c6909214a3f305940dd8d0b266633426d6c24900c618fc0ee834302c6033c0668daf1add339e0b181d719d932ee06780cd0e2e1abc9978d991b5a339a652cd132362060c0c28da319763294334921504e609926a5c717242133b638b8d811b1246c429f8d82999f4b2429f8d5282c718fc031930f24d206ec02a927d2646058c67c8ce519da0acc05a4163a4fa018c98787172552058c6678baf1a96076c6a48d8d267e19a46c14d4b8e2e4aa40b18ccf175e498c93e863f03ba1a5c4824ccfa552058c93181bb00aa4bbc66781db25da47e46664ccfa552498c991927d0c7e018c9879269037601540ee8905199e02d41598d4b01fa331a667d2ef2552333a977d2a924c64c8c93e816525de076c6a5933aa553498c1e2933682c7058c931932324fa18fc031930f24d206ec02a9321255202d49a192d4a553498c124863f00c64c3c93481bb0ede221c3c7816f01fa4aa4666532182c6498c991927d0c7e018c9879269037601540b59321016a352c9a1c1db268335241598d8c9a97018c987863f0376033c06080550e2e077448282b319fe331c6a9853f2666353c3c1842f10c20d841b887eb07920fa46a5532183761dc443a8781199e16240ed92ed24f74ccc93d4ccf8eda22143cf9263049218fc0dd81dd0686341495992632646)))) (q (q (ReplayFast.packedGroup 6 0x1ad46ae41dd8166126c0b181dc84cb1dc443a87e907da01546cd41638166124c9088c910166126c9788163056602fc06880710cd2099434d8bc084cb187c65d87e705b6221c13987b904c9324664880b309260344031816702d6495c6c1834106920bf418a8d0d258a334a92bc47300e202cc24d92f102c60acc02a8169016a1dc443a87e907da366e1b383c8992302cc0b184931922366c908cd83068635c26cdc0b309361b3424b86d50c9a4bc43348bc10c424852648c0b309364bc40b182b3092611cc068807100c601540b480b50ee221d43f487ad242a08043108cbb047a48446c141638166126c0b18c91261e001c6a44c918166126c0b181dda5e2124c24b84730daa1b3432681dd02d2323694686210d6a34b20eec1dd19130abc15a8d2c82c7058c9878c8882c702cc24d92f10926125c246847300e2015436a86cd0c9a324492b92ed02c606246a48d2b06920ad46cd92c70e99058e64d8163069206f464652ed8e4e1c9403f843908da4b465cc86a3172d3246239807102d2059c9688d2502c60624644cc891a91058e059849b25e2124c2398c9302c63242968c0b309364bc424984731a9e34e40b1c2b502c5349601983670872022c3b388750fd23492964c05f0572034a68ac717194645b46464cbf878a1c5c36a86cd26321934964916d1a1a345467e8669197d4b266cf8da90cd234fa955c7171a0645b46b252a98e2e4aa48b68cff03123232954cca30312354269fc3c50daa1b3469f8d3aa51711ec6768d4aa5030fcc257527b80fa1c5c2178371004610ac39282b9199e034c07691869b5f0b1c6d7526ba57207a2934c2b90d5d3426354824f1a1136861f78da0a4c702fc06882daa4af4a8c9465237893633b242bc857111a355e44d87329a4b01541f683c88273015469b850b198a03f409c814f1a790776690807100aa02d43b888750fd20d9c0ee83c907de34f20eec36700aa02d43b888750fd2355a0b1c07b00e2015405a80b300c60adc985818904da09c4139802103fa058c69181dd1b25348e39387170e46125c2d280d301ea323e07885d683bb1dbc44387430eda22143b1807100aa348c64f803703b9058e0388055016a1dbc44387430eda22143b18c8f006e093469c8c9106ce058a647c76f110e1d0c3b688850ec601c402a8d25191e0d9c019816382c602226cdc0552501355e31083d099db0b1c3574411882233b269fc64d197f18845e04189856e4c6a059c1890166362465f8ced9a7e4adc0034cbf8166104695b824f1acd07766d580890822058e0b280108167062403181dd197e02cc06f80d701c6058c1629217000d02ce059818903ba32fc97882b300fa4cbc0e2807100aa1c5c05a876d0ee2221443a8763100a1fa491b80071aba33b46ab8d851b36058a69ac2791a6948de0c4932f00e2071405981dd197e4bc41598055016a1dc443a87e90eda221440280630572333c91b8dad9b0a0d0c6b94d9b84f2122469ad3351b5532fe0ee8d35197e038406b80e302c60aec6d64cbf8312077469a92f100fa1c5c068842f06e20d8415491b1265e07140388055016a1dc443a87e9197e0aec6948d9b0c4247e265fc18925e201546768d33197e35fa69ac1dd00c634d406f80e101ae038c0b18dad242f333c1a48d0e9a6b02cc0c492f105661c5c0ee91b1265e07140388055016a1db43b8888510ea201490b8d351a5147e697c8d309a6b1eb43f4807d0e2e355c8fc9169091210bc1b0869b1a69485e0c4932f00e2071405992f10566015405a877110ea1eb43f4876d110a201438b81dd2362018c6679217246f1c5c8d88d57245b36041a18d6ea42f47e46ca5215a46e34ca908c2fd0681333e03e8717199d47e6159806300aa34ec6c282010c420d0417e823c999f122407a8ccf085d355e02a83ed00fa1c5c2c683c9095e0d84218842c81671c5c0ee91b100c61b3436b80b3261e352416289d386820c5428d40b393a602cc16082b719b74b0c69940b393a6062497881dd0166336c66f82af056a48dc6964cdb8e2e01f4138802f085a10c4104826d04e61b348d886d50c9a4cbc0e2807100aa02d43b688850ec636ac66d80990d2e1a6c9468167158d274e0ee8189265e071403880551aae34ac6a482b523f202cc94589d2a3f3352415d8d8c93a71e04031834105fa274c66392d11a8d36b66c892331ac9350e92b8d42816701f403180d501c2035c07180b304e2008406984891aca4c6c6514dab8066023266dcc91049a323a0eec53f03ba360c16282bb1a41092606f80e119b634320eec1890a7e36941248d4f05664cbc0e2807100aa077405a80df01c234346b183491b0507760c4853f038a018c02a877110ea1e046c1834105fa103c69c81dd000d092629f824883bb0c541a481dd25423432207c24f1ae20d0c6b14189881e06246d58cb68313103c6d58757081e06246d5c2bd058e36666b3824f1a7d06260c486ae997711d402a8367197535de02a8cbb87da0f2a0c4c40f1b4e031424c8d991b1206246a98d77197649b26bbc06306820fb42078da306ce11d402a8d7705fa368c23a80e300e201543f487eb10ea21843b88783016a0aac1588d671a7e0d2418a8d13254207726bbc3cb1953187c3554189a5ce0622207c40f19520b1c15e82a901a2030c29f81c500e21c5c6bb91b1085648cc225842f06c2) (q (ReplayFast.packedGroup 6 0x34a0b8c07d0855058e24f80b300e2015438b816302e21d046c48d331b0207148d88d832632337c97880b50ede221c3c787f704ca099a3a0c71708f211d464e463f81da034a13dc0f103f505c60b180b300e2015438b80c501a211cc6c48c5d1b0207148d884991b06337c97880b50eda1dbc44288870ec61e3c3dc87f704ce0014006800f06d60db40b8816f067209ec6a4832d0cd2098c20e87310d1210d48ad427b831209b464d827308720232133c41f0832352421c81891935099638b91b11b0602cc03887270e4a0d84006836502de35fc12681811b16347c1fe8611009e4a5c23683bc82c701c402a847707da058c98c8cdf1b12071405a877110ea1fa41e283c9079e0d841b39257254636920b1c3ed08ee01c402a8d891a6607140b192f119be188413d416381a211dc059807100aa12546c1836702c607766548cba82c71f9c3f4888710ea1fdc3b88419016a10e41588139993606246a440b380c602cc09c80d501be038406b80e3191a4aac68a82bb069201dc6878343091a484209cc0b304ce04e40b182c525a6001a0b1c13904ce4c3c0ee81630e2e36048d88daf1a324b943f2413984ce04e438b80b300c6058c2d2815d0e4e0ae469f826506820c5431f80f519ae4b2403b88b7036a059c456463f8e4e1c8c2eb426582c6077413382b90d5e018c38b80b30b4a49ec972826484cf04e40ee87170166057413386930c7e1df46448d5522da1d0428592cb24fe4be43de824f24dd1ef60388055016a1dc443a8781049e4aac664878381fa4cca3a0c6cd0dae34dc6858d610a2e06f43a08d6e8efb18fc09c81dd0166018c0b1815d0e4e1b643668d3f19220aec07a8341068648f418f80d30a1601dc6858d97193e06d40ab8185115918fe133869303ba1c5c6c08ca719f9099e0b192f1257a099a20ad2bd25e1099e05981630e2e018c2d28139263207742d380711a6636046c28d5d1b0e32348d8850b0c7e45b492e8d11037a360c6668d490fca105407e820126661df43c1888510c21e7c3de81e502ce099a09cc163027233b4978847b191e001c6ae82af0fc9323e0b180b30e2e018c2d28139093e1c9c39182b9191e058c0ee813919da4bc423d826582da1f9209cc49f03ba1c5c059806302c61694393872304ca4bc423d8cfd19223224694850b0bae356c09c81c3049e331209cc47b00e2015405a877110ea1e04127813899fb337c3f24c918e2e16943938723191f0d242eb47e583ba02cc03880550e9336042858ccd1b0e03f40e1814f247109960b193190fc90776059816300e201540ee82650e9233b49788007090a35746c38c8d055e0fbc0de8157016a1db43b8888510ea1d643f4806b000a0f223a4c26503ba058c059807100aa1c5c3a492f1090a34f464487e910ea1dc405a81bd02d24aac647916d049e33f2647c6cd078a1b543268d3b0c424a32646c71719191d260b18c9102c607741328749191e11f4059871700c616940ae87270e4a1abc06182c9058636146ae8d831a9248cc8b6842b19360a8c0da8d07096e061413c8a50991f058c6478c9187de4af46c34c8f84ca07740b1807100aa323c05a877110ea1fa41e4836106ce495c6904c8f81661c5c0de86af059232366c2916d1a0d09960ee816304ca33b4212cc9125e109961f6847703ba1c5c059806302c616942d3807100aa1f949788c89191a05a405a82650849323636683c50daa193464647e58d5e0b2466d41dd878a1c5c059806302c6169403880550d9a1b5c0ee927b05721f9469f926925e21dd465f82b3257e02d490a8c8f1b054afe0ae81bd2596341c954c315068148561b382b900be018c02a87270e461dc443a87e907a2187c1218027259203d42eb4cbfa61e1b3436b8d49191f0d0418a85168fcb077415c80630e2e02cc0b185a524f64c3c03884770d5e4bc43f28d831a9e0d241a082b31a1a0bf418a81bd257e334a3f2c05502c602cc38b80630b4a169c0ee82b907da1abc9788477093e01c4393872306ce0f243f287e9110a21d44028771095e104c35080b502d2252c64792c883bb058c059807100c6015498c92f1090a077490a8d3d0fd221d43b880b5037a32fc69f8d0d1a0e485e15d92169a7f1c5c8b683491b0932fe0b1931925e21214038806303ba485402a80b31a7a1fa443a8771016a05840b481bd0fca22143b1815d0e4e1c5c2068cbf255201fc019808b082634fc5418da1a2da06d269ec485078a015469e836106ce495c9518da1079d495e38b922d80fa10ba90ac2a905660ad466f8d2b1a760d0c03d80f5242348f40694d3d890a01541e483d107de188469e41dd82c64c6497884850e2e02cc03185a50b4e01c402a83ed03ba10949088621242a34cc1598349016a06f467e521180aa058c059871700c616942d383c526324bc41f681dd084a121436686d50c9a01c4908928ca42b0f1438b92a30c4201f42178d2b005e4b62212c485078a1c5c3b68771110a21d440287e9095e0f241e7843106c2109495141dd87da0f140b1931925e2121436686d50c9a01c402a836707921fa443a877103ba48460b480b5056a48520eec69b2519058e05984970936058c6c081dd1ac2001c6d6c24f1a6d07760598497245a058e059849b091a058c6c281dd1aca001c6cdc24f1a750776059848d1b5a058e059849b25e2058c0ee8c91800e) (ReplayFast.packedGroup 6 0x3440af8188861f034424a8055016a1dc443a87e904ce1aac30f824f197634e2133c0d10313316c696416d82be336a0b1d329031202d20afc0b300c61c5c0b1805f0572057c239816d0d5e4cbc978848104ce03d406986a71339099e38b8da71b3e49ec2d2416d88e61c5c23b847b08ea1d046a585a51b5e49ec6c9415f82c60ae4031815f02da4afc1a48d3f0ee905b60af816305724c3c02f80b300e2057403180550e4e1c5c0b6826706920d0417e8315061e1abc482832b056602d43b888750f020cb407a8ccf01a601dc4ce81b50cd223a4686818519410cae0318d5119fe331c07a814b01fa034c6438077030a324a187c07100aa0cac18782b3016a1dc443a8781065a122c352432d80aa343c9508cd484cf05b40af81630572017c0598063065a1abc6c292f101ea333c13380d2865b36142458d80861f0c3c6d4848b1b390cae6a8848b1a990c3e24784991b2905b60b182b900e2018c1e2816d06820bf41879319120a0cb407e8cbf056649ca187c16d02c6018c15c8341062a057c98780b300e2015418789051922104424684931aa2367c159832a865b05b40b1806305720d0418a815f261e02cc038805519aa331c66782b319a60cae05a84370f7a1dba187c3c50d9a1b5c195416d82be058c15c930f016601c4031805502da1abc187416d82be058c15c930f016601c4031805502da0c3e9a080b50ede221c3fb8d491b0a4bc466784371b0505b62478d8482bf058c15c805f016601c40318717061e05b40e192bf069203c43ba8ccd01a6142c03b807d127e360464d8d8302be34920b6c16d02c6018c15c8341062a0bf41a18349061e4c3c1b68c8e82db0c3c0b182b900be02cc03187170e6205b467692f11b1236048d88d2304cf32746c1416d80e20154187816305721cc40b680b50ede221c3fb930f01661c5c1968c5d1a924bc46c091b104ce360a398c30f02c60ae4987805f016601c402a8717065a4d0405a876f110e1fdc6a492f1086e360c03e933c865b0c3c9348162861f058c15c930f00c60c3c1a4834106864afc17e8315065a0dac1b689048d4b33449508d0a86db01c402a8d47056602d43b888750f02332c982814b1a090dae24c8d6e865b0c3c0b1806305720d0418a82fd06924afc038805507da0cb44828c910822124c1b582b3016a1dc443a87e90f020db221bc367083d0db61e4800d06ce04f4669436b82c60d0c3dd432d8dae0c3c0b1806305720d0418a86cd078a0cae24d851a861f0c3c1958775092e3602195c30f02c64c3c3529341016601c402a8717016a1dbc44387f718ba35246c092f12362125c6c18d8904cf19a41338baf083a0dac1b6832d06561cc421a843722b50c3e3528163016601c402a83ed1932070c3ba92f1199a124c6c1836704ce1fe443a87e9061d32660b1930f0d4a4d04059807100aa02d464c876f110e1fdc6c492f10926360c1b3826699330fb40b1807100aa02d43b888750fd23244187c30f1ad932462c492d4861f0ae402f830f048e187c1e746a5893612643ba86a51b011dd60e28d888d4b35b424a849b0d4a0d3c68346a5893e058c98780b300e20154393872303be174c35280b50eea16c46c447758e2e2ea461d825f1a911a960b182b9031332a43b888750fd232ec6c1416380c61b64366816305760d041a1831f031211cc352931905762414997848509024a6466787750a16368a352c473093e11dc64887408313058c15d8063068648f4059871703121a9464c8d3b01ea333c98c80d31a72241403d899d0cd234aa64cc163016606243529319120a0aec0318343247a1c5c64c8d6f1ae646c407a8d7101a601ec4ce86691a8d3266352818902c60aec0318343247a02cc38b86d50d9a0f1498c89050c9a18846b9899b01ea034a352c18902c6018c24f8c9105761a94647c6af25e11e0e37191428d4b1df424f83490e4e1c8c2e986a5256d1df61a183491a091a9605987170b621a5c61d418982c60d0c1a48189037a34120c4c18902c624141a18d3102c60d0c1a4807100aa0ad405a876d049a22146828d1d0f3e493c98681e28313058c1a1848f1ae6058c1a4849b0d4a12641a181891add1a960e281bd1a2506260b183431a62058c24a82bb068601c435282b1195235c41b38cbb068602cc03887e7110e1fdc20c84391a8e062464c46a580c60aec1a082fd00aa02d43b888750fd21eb43528d77001e08f2352c2bb1951058e059871702c611cc98c92e5191e1a920b1c1631b0a02cc03880550efa3624646848d037a4c6466f8c8f016a36043b8850b10ea33343c087828efb058c6c280f518ba34cc059807100c6015438b81c50efa4c6466f92f1016a1dbc443878f0f721fdc6478d8100c246c46c18c9d01a60adc6a482010cd2107c5d78263083a00341b5836d065a0cac398868902de15c48ad4c9d8e2e01ec98f899c991f4bc464f8d328efb058c6c28d3301661c5c36a86cd0916123c6c0864d0e924bc2215c71708e6018c2d280b302ba1c9c3ba8d9500fa10ac919916922da12dc0da8d8f194a365c1fa8a8a8e93188464e41638efa34cc0b180b300e20154647931919be4bc43a48c9f8e2e1b5436683c50c42193464ec6971885323e0598071092e126c2498d8125e2360c31083671976099c3f2c7e70f7b221c3fb477d88e611dc23d84752632352a132c07b056e))) (q (ReplayFast.packedGroup 6 0x18c16283410612003c97b44378e2e01e4031817f01ee00ac920818100ce0b141a0831505fa4c3c02f805506920cb40bd816d017e11cc0399247016a10dc66046a580ce0cac0318633858a0d04184800f19d10cae03386d90d9a0cac215923508224b8c1a1831e8857038406f8067001e4bcc66e432b80ce018c38b86d90d9a10ac154834105fa18cc03c9235248205fc952831f030200ac07b834304e20cac0b6463380ce003c67082ad0f5d10ae2158067001e32ac31986a7120918ce2158473257a019a215c00f1956058c0338189081e0b04164841d120a36343348ce6881f1c5c03c806302fe03dc0159241030248d4033805506824a9413882fd02f605b403980b50eda1dc444288750f3e1e040f1813719810626207816380ce003c03186d90d9a0aec1a0834325ea0c7a033c00f00c6015438b816319d6357497e8079246a05fc208802b005a03dc081842b1b0610bc0688473092a1224249806704e24d049788d8900e6071c0c480b48857003c97e8ceb0e2e01e4031817f020632d40a380f7003e00ac0b18411195601d42158d33261e352468c866925e20b1c31986a5038e48dc6c446a580aa10dc05a463388e611f46d78d80886f01543b888750f024c9409b442b82c64b0a0c4c0550ee221d43c086b503123352212c49519d910766b18d450cd235aa20ac6cd0dae145a208c06301be03849388d90881f003c4a44163801e32ac03180550e2e058c67592fd25e201e40bf92df005a040c65a8147081e01cc15986691b0646c42178d8108e6122424982671b0a36241f681c72435103e03382b71a910cb6393871706590dae00792cc82db331c9628cfe82c7003c03187270e2e0af44fd826719d6361403c924102fe007c081816d001e4bf4675871700f2018c0bf8103196a051c96f805508e6125424c8d831b020d9c0b1432d80f249040bf801f020605b60b680d284cf003c03180df01ae038c6878ca324b233ca0c4d213197105b607680f10371058e1f6806b079204e63fd875880cf003c031871719d6352403c80668167003c031871719e2353c033d27702fd019602a80750e9a32ea007c0630e2e02cc00780d501be03840718065027236446818d6500ee48cc124815f120a0dac6b0848b081e3514334806702c62f8a0afc2c9091e0d14908413980ca003c06f877c80cb003c0708d5d0166003c09c815f25e2038c031816d057236146678d830cd21c5c0328a3682db04e4059800f01ae038c0af8d8519364bc49198d830cd205b409c815f25e202cc00780d701c6361464d92331b0619a438b806717c60ffc6c5416d9a664bc438b86d50d9a19346c08621188504e600780e11aba003c06b813882c70ffc6b4415f82be123c98c800f01c235720afc00f01c63612007c15f001e058c0c48905000e05b412792b08313058c00784732579058e0078411265e058c38b92e525e236248d88485085505b69378d6a801f057c0c4800f02da001c1964261a36219320b6c00f0592058c0318341031205b415582670eae0bf40388d3b062a335407e81c324e505b60c48163001e4b6c6a8807b25ce366a007c18902c6057c059807100aa1c5c0ee816d261e346405a876f110e1e3c3dc87f70822098420a8d8525e236048d88d83193a19a420f841d001a003c218816f04c606041398279193603bc050441584c210440b181dd00e201540c4815f02da4c3c68c80b50ede221c3fb876d110a1d8c05987171b0a4bc421b8d8300fa48cc2448d3519350986130816c8823058c0b682c71b0a123c35986331b15099e127818883bb06f464687748313058c0af80b300c61c5c6b2818904ce35ac1b58d6103ba122c2078d450cd235a41ff8be300d228da207c2c10fb90dae0038d2d1ad61c5c36a86cd0e4a0f14310864d18862eb4126836b04ae19a412e8d63163e48cc151436b9a8a0b0468d42678312058c0af8d650d26123c20a416382be1c5c0b1847308ee11ec23a8d4b25164af40ee82672362360a133c4771b59077638b926482c7057c13381dd000e058c196c24f23f1058e0b1815f04ce07740038c851a520c3c038815d00aa34b419680b5038a499c2858d66865b1dbc44387f7065a35141608c5a865b1c5c8d88d63016601c4334841f083a0d942528d5f1ad20ff45f141dd83ba099e0b1806304ce0b241a0832d19da0c241b5432d82be0db419692bc86db358424c92bc84cf058c1338ced09323602133c16304ce0cb40af8d091a650cb624c8dac84cf057c6b084991b5e3424696416382be02cc38b86d50d9a0f140b18267000e321432686b50e9234b20eec15f03b9099e0af81dd02c7058c95e816319da05b20c4c15f1ab9058e0af818902c610920eecd5d0d6a4bc20b1c18901a2018c24d81630eea4aa493641638936062406883c500c61b3436b89d3092a03440af807100aa058c1308189878a057c05987170daa1b340ee864d0312071497886b51a5a359c13386210926310c3348d208313057c0ee830f01a201c40318055016a06243b888750f5a05b41a08c8505fa4b048fc430f99be3224642418982be03440ee81890d6a350a0eec15f093607740e28d9883bb057c187825703ba0cae92e82b11a590776068816d092a07742078d3883bb01c402a80b50ee221d43f481dc861f0344062815f00e236341388209061e0cac15692ce8657) (q (ReplayFast.packedGroup 6 0x1d943d04c9994020efa63bc49b18ed0c5e18b83130dc1325e16491909927496c95a4c918882022a647c58109f532362da81e49913122c260429d853a1cba0d7c0ef035e117c04e4c878f9a2222642c36f0775320e01783bc9903082c1194c7fa56a494c3bb4c7b8fea492a63cc4e9023531de16486b098eb488c0f24c7389320dbc1f04c6598ca050a638c363079531be230809e98db19fc41e4c6b86de0ff41df4c69900a12ba633d1990c01319608582f698c70ea434591c50c29318630883be98bb0dbc1de4c5b81de117404f4bad86de0efa502c0f303f528061ba83730dc127ee0e287f493a7223c41d85b6913303cc260413d81fa04f2190c70106350c6618c86d30641019e0378066912b0364948463580c218d2032c47d00c9144e28985149127038c94048918b1233ea20fc075083d223607d9314911701bc984488780c247ea442c583236521f60df933290eb11dc6bb486b80de36aa430c00722e9216e1fb91a880d7015403545ff8dca17fa300c6e50c010236037808c84c701cc131416f80e205ba1e6c05b07990f2e02d83ca811301bc044441b80ea106a1e4c05b07910f4602d83d0879f016c1e7423d80b208f209ec057027904ee02b813a883301d420c408b80de022a42ac4a7226d13be37384ee89e71b9c27944f18dce13c2276c6e709d91c1e37187068e171b8c38544eb8dce13aa301c6e50c0517ee37285fa8bfb1b942fe485190fa21423f9c87d0fe51f2643e87c88f6721f43d9478790fa1e1a422c87d108920f6446888a8fff22343ff47c1911a1f023cbc88d0f2d004643a8010903321d440c477b90ea1dea3fac88524611f6e44287f48faf1f6c3eb47c58fb61f123cec7db0f391e2e3ed878a907720f441d4827907a209a40ac83d1029200e41e88028f3720f43cd485390d6216a426c86b10a520064358800908f21ac423474791321d1a41ac89910a920ce44c884c8fb31f6441a481d8fb22072405c7d910151f8e3ec87e28f5320cc3d4483190c220c240dc86110351e9643087a48e87221c3a147df910e1f7a390c8950e41223e44987209117222c390488991121c82439c8910e4121be44787208d9721cc365474790de1b2a008c74700211d0e3a180109293017c95347f78dee47c23f4c6f90e211f7603d91b48f7703cc8c1442780fa109a051c0770145027e03b809e8483017c120442980fa10a2216c07d0859091602f82448487017c121424780be091a138c07b04e109ae03d826a84db01ec136426f80f609ba2aac7170aa9155e38b85568ab31c5c2ac45538e2e154a1f0c06107c1050e02e8142813b01dc04e409b80ee026a050c07701411ee603c913c82f301e40bc417780f205da0bec07902f9156e38b855a8f5f01ec96c47ad800e49e23c7c00719011e360038c7e8f03001c63c477d800e31da3bac00718d91dce0038c6a8ee3001c632476f800e318a3b6c00718c11d360ab81e48e93072c3a0c05d24411cc622e84c28d4f0d4c397868b04651a9639f914e8c6701740e5814288e71a3c1504437886e06140c18ea6886f3b3c0c58f34885f1cfc8a8442b8d1e119a212c01f005a0f8220ec5a509b61562208c72b06b1103e187836d868604da1b5c8850f190cb603780db050a00f4044432b80f20754059430f800e31ca133c0f105720b6a12fc1cb01a50926103823283130f6428b417f800e320a0bdc2c30d6505b60038c6882c7001c63840b58ee602d20afc00718cd04de0038c74816703d4056c48d01a5019e947808c80c7001c63d400f98de001e0318067015a003c162834105fa0c5409b800706924b2c05984930659001e09b800f000e019a09bc067001e018c1628341061233dc033800f00c60b141a08315261e02b467a923706d5003e03380630e2e003c03e8189246a05fc016842f01a2124c1a092a505fa02ca007c06700c61c5c0c4807902fe00ac93a818900c648d40b18067001e32ac09b8905083a057c92c9251015605b43348279194105b60b18d8c82bf02b40078cab258e19a48cb413780ce018c91a82c906824a9417e92d301671c5c03c806302fe03dc9208181246a02b405992c5038e344a059ccc103823362056c067015a04dc059815f000f1094003415f80ce02b409b80b300c60b141a0831505fa4c3c03e87170692057c920817f086e0cb40c080f7092a05b4159890482bf018c0568067026e18cc059413780ce018c06f80e30856485c20840b3815a01f4031871702c606240bf802d085e03442398495061e103a056c067001e32ac031871706564c3c162834105fa0c540568267049210ac03c924102fe10440c080f7069227ec0b68669120902b6033832b00c60b141a0831506124c3c39180b3026e01e49209293030205ec003835f24b207cc928815f04be02b416780aa815b02b4033800f195632c46a28c9706da359401a814704b20fb4984425f99920aac663417b8e2e04dc03c806302fe03dc920818100ce4a4c1a082fd001e32ac393872306920cb40bd816d03720acc12f8259120a28144f389fb093602642e98a0125ae281a09bc36b0d5e1b3436b849b0932146a059c0670656018c16283410612017c02a87170e461a9403c924102fe4a4c07b843706be07cc0698473026e02d40398075016504de0338063058a0d0418482fd00aa1dc443a87810d4e32cc09b46a780ce) (ReplayFast.packedGroup 6 0x147c4d752a39246147c49447538ea613b2950c0250182050a94cc0c3016e0b6a948c75110e54a3e2668d559aaa21ba946c6e31a653c86790818d1d7d4a2e0c181851d453b460c58ed0a5030afc1078242a4ff0ae493b527b8092027a93cc67d04ba22243e6832e842f085410b86e0a4ef081c121527586e6134c1e08651077532fe1b78cbea4e315dc6d3526f80ea11fc3fa526d81b603946da52698626050a77ec43308823bf2933c0ed0526027a932c1d302ed49763788734a4b303c4927c1cd01a5492e0789247839e034a920c2b705b548f624584c2a47300b48d49139025d48de33f8ecea467180c8ab870686f71374284837b0dc148c61e98030a42f017490b51d58afe4752300c5dd0c01488e35c92218ea221fa90dc36708fa0fbc685cd0b0791207640e8760a42f018428c5215806610e404552138a7e1062908c83b111d31e60208c78a3f701ec16080d2a3f30b1412051f189d214c23bcc3f509d201ac3bc811aa38b043c8ff51b580ae48e28d9c04f006146a62f791978dfe1b828c8c2d90d1e024c1514d9b8922366a8c1c8271142209442986970cd645d63608732a2b70a6c8a7c0ed013d42b612e86972159450689d91410e6d450e2c28099037144f615d83409e6b3cd41af5137893645f280ed13f0e653cd665185d69d9f176c2fe4daf8b7236b641d88a09b5715ec6914da98af613e26d3c4db0aa9369608181769b471a5c39a4d9f8caa464a6cec4f90db618526ccc4d50f95272626a84f8832f065c4e4873d1b31366e1bb83e09b33065c4e48d9786521fa26cac5fb1b27211442c43c39b0a13ca1dcc3b900360f0a6c8c73d0e5d363e4398d8d8ea21af26c5c0ef013d3626024845706e20eea6c3c6dd0c35361640a888e938716342af85b8936f15d426a84fa832f065c43c91fc832f065c4db92291386349633c8d249b07203c42185fb0d8a13aa0cbc07500e6065c43c9229138635ae33b8d6a9357135427f4961845a0be2466c3b109fd065e0cb89610dd623344d585290e0919be33e8889106a19ba6c0c7010a352626380831c832f23344d581970dd61c1428f89891acf0eac695c4d309f923360cb8d2b1ace23341d585009adf1cfc2e64d678af623364c488cd0e1534ae37589611a561c126a8c87310a619c2695c1970a4626244ccc57b12e3134c27d4947906a1efa3ccc8790e15065e0cb871f0f3221e43e78d5091df16248f447998e161e6446689888f331bac0958707032e23bc2b889710f32266438b855d0e3621e49148d2b128e1cba6adc3b10c35251e0cb856b0e7e26aa3ccc1970aca15846b74197822a01c403781970e3a1e640ce8d668f3335dc3cc4197832e356c4778339128d233629388cc832f065c4cc81150dc601c403a806f1112223c40f879b03ea06746b74d7f90de35de43d91fc9acf23bc6adc197133204540958989119a149c6ad41979ace065c4d58d718ae61c5c6914d519aa2251a6b3c7291ace065c4d585730dd601d403989c30d2e35ac4299229113e219439985890d6e127c2e64d6f91de04ac4c44d6d9aba13b26b5c6970cdd35a640887d09acf19dc4e14d5180e201cc19946738e7e07dc1ad4197822a065c4c4851f00ea01cc6a8867310f135460cb8d511311359641b85b6832f065c09588ef03c223320cbc1970dd6233429685bd1abf13243824197832e14b44664d21875646ea0cbcd2113121bac3828879110220ec0cb8d5f1ac9065e69089890f2e0454038806f0b62065c6b2c12b11dd358e2f680309ac316342a24673901e48a427686c513861a5c3394d5fa3de23326aec81511021c126adc07100ea07d426688231aab20442764d21822a251c28f86eb1a9a01c403a80730f9e203c91484ed0d8a1b2419a871d1a41354628f870a9a9b21e43824d4b906e20e44078d4990f613b436187049a8f129c6a2c6810889350e2f685eb006134fe41a88889a7b127c2db4d3b8a3e13b42758115070606e423881df093e16f268fc4d50aa507d62b08d1e83df07d40f780d29a7321ec89d4d3782560be269ac6750e5d1e563e687949a6748743824d2d841209aa695c68b138626dc692c07500e63492146c21f051934a643d88589a4b17743384d238e7e1cba690c6711385347e26685469a3b01dc07580d28123161404880d300ee06d268dc5770ab11b2e313884d0d953466024809c9a2b1d943f340ad839e03cc0564d13831a0222688c0db087a00fc0464d0f8afe06e2686c03907d20f2c685c13900d5342668390cb07ea430a683c3e907de4312682cecf08824072247c2bd091e1ab22d0c5a109b6154a681c1d1021205da67fc68f08dd17562a787b88b9f175439585ce99fb043c0bb4cfb83a2050a67bc4db0ae616642a94cf582060724679c1a102ed33b611982e505ed33ae06e803f08820232673c2db01a2130a66ec0f505b518f631c863d0dc1336e2f986e099b3160c3974cd586f60de43704cd394020eea668c3550e5d333e24583e0999b134c27c4c6f853631ba665c3510e5d33262668540998b324c3b34cc185c60bd265fc3fd07c132ee23c87f4997301740eb80d2996b00cc1f98441196701ac658d307011532ae0ec814299530af416d425f80ba097a653c2b325110d2e1a5872e994b16043974ca38576076c0594c9783b6325a650c12f020a0bd264fc4d30f9532761b183c89937))))) (q (q (q (ReplayFast.packedGroup 6 0x24da74bcfc105e601dc03d8079036206dc1a78d498e5a0a8a2d9c3291b0a38a42d989191a92269c4a08e4d1d7621e474b893a9d7701dc03c8ea78b063a7609581b6934f01dc03c89a69d2f203c377807d00ee01e472685670a3e220441d88b71d2e24fc266870909d604540d881b703be0d142c285bd1dfa24da74bc579256d35266c686e311ca0cec6a489410ad64874726c6ef0e0d062637e81889b1b19f44a54d4991ca1bbc03e8d8d1fd624ec6a48cf7127d352639f8d490e5e15f449b808700fa01dc45b894b022e104c7534d8d8e7e1bbc705857b127e1cbc6a4c565067619d49224d33810e25ca4b4cf29030a3a622d9c3291b0a25a42d98d4900f6030c0138241018202dc03b8d8d05e639341a7834503f63ba42b9857d1a663dc474b80871da636ec1278ed89d2f01f403d8fdb11d1393674e88e311ea0b742ae86e324f1363672680c3004e090403d902d1b1a01ec1a1903a9c9b030c013824104e602dc03d8e4d1c6e094416d905e9c9b01ec1268edf068639326a4c0c304e602dc16d85b30e560ca46c28969018603046a48ec89a67157419b86e3125e267437785750ae615dc95289730d1234ca6a4c25d018202dc6a4899d0ae607ea6a4c0c1016e01dc03c8ebb1f920bcc47a88d503f615ec2be898b12e6045c0438e968b670ca46c28e291a9216ca774c0c3004e090403d80791f9e3f5c1278e069a9325a46a44edf849a092c7244d8da072093c7114d499a920d141a780c3004e09046c64ed380ee01ec76f818b1e95363603d909b20c6093c7264d49868a0d3c19b827300ee09746c68ed3125e23d43778d489b1b09f413a8ee89a930d4c3978675002a009c353897311d715c492245b3a5420ca46c289691e5a3c6478f833704e6352479885b31d3a059c7f58e0b1326249c2b592e48b670cdc03d88e311d61bbc1698707248a402c43f85b31b193c7e12e8f1e9ee3239c0b3896a9e3f4adc4ce4f1980f23c7c12e8d491d763f2417988d511ea26bc0f08f711e32051c7014f1f818609cc05b807700f601e475c8f751e3e3f1c14282db1fad3c7e03d80791f760bcc74e8f1f028a22b275dc07700f209f413a8eba9da73b4c13c9042a5cb1bbc922c6e324893cb639f82730186030405b82db1d930d041ae4e9d80f64b9474e818503163cb274ed2e500ee01ec74e81831d9138a606180c1068204da6a4c273253126764ce88f492d301dc03c8969134f15fc0fb81b492d3030c0138241066e0314060801d00ee01e44b488bb0b0a02440db8fcb069e0d141a98115025604dc39786750d1638a469c8d49134d38a60618027048226146a4c21f1c5134e62b38d4892d30cdc371807700f21a244b48d390b0615e445f92ef03620d14979851f25eb21bc43d870aa5e701f403d89931fb626ba977c1151a92231c49489930dde1c2269cc9690d120cdc371807700f206dc08a812b117e352446389290a4e34e44374d498dc6147c447886f102a352245fc6e3117e248c4c1921d22c525a603b80790aba15b42b481b70256260a45dc3370dc601dc03c88bb123e25b48b1887b206221bc2ae8567036e04ac4b450318cfa25ca714d0311c52093c821528f88261502855c5211ee713342764e0b80fa01e42ba8f729b0b4a8406080b712a2382c6c288f902ce268c85585730aea26d44c88feb11ba07ec08b852103c23cda855c9512542382c6c288f902ce4adc4d14feb804a00540974d859b0a3f2c03b807b00f21cb47f5891705460d3c17981b09fd715e44d1858512f601f403b807b00f20bcc0d8834513a23f6e12e8413215536167e089171fb61cb42ae85830b0a15e42bf899112f6268c4da86e7099a36147f5811511ba148417c84eb0dba0e0c1c7861b13813fae26684ed0a4223726c2c689066e36127edcfc1122e0cdc03b8079036a06dc1a2835303ee045446e8137136a04ac39789910cea1b9c2b38521256e4a3c4d14671882619c27e4c07700f601e475a8fc704f23f227b9c4d50ab1382e70588f9018a030c05b807700f6009c03c82411ee6245c7e08fcb0e5a16142bf82a312f626d42628343094e3faa7e5c07700f20bcc0db4fc180ee01ec03c829f054a0d3c7dec72d03693dce03b807b00f23dcc17981b1068a274412e8fda9c1701ec03c8e0b1f7a0bcc4e8825d1fb60d149724fbd9c16030c01382411ee701dc03d807911ba3f0475a8fcb1ee63f1c702827906860d140a58fbc9f8301ec03c89d104ba381c1268fce9c170ce449a82dd122e01dc03d807906621f4442288dd1c160a8c14f86750d1a086c4e092df13a1382e1a1834f1ef23f040a58e0a8c5318a43704ce390e61d4435b433580f601e419a8ce3190d1f4e42987d2a5db021c4b552e790e6211c2fd52e580ee01ec03c8eb91f76063478f52e390a619b296fc5dd0bf94b6e11682a49a7f34fc33652d98602084c38352d7912e1cd293cc33724f126760b3899ca5ab01f44838cf712114a2e36e82f89e6319dc34189129e4319fc33b89ba9d9701dc03c8ecb1e41220e37788829d974a2c798818b1d951d3e3a7889c9e433c847e052cf99a20a6416d488386021c14109c21311054b363a787d0a597205427652c982ce4b1e6438330a58b19f449752c3898e11b2960c58925394afe2c68542a56f01f403c92b189b61562955c03300d64c1c43552a792fe147c4c952a59316) (q (ReplayFast.packedGroup 6 0x23e2454c0810aae245c4da809111522642457c6510c2922a64e887438ace1b9c47446998c2e1b7417a45b3843e180a2abc73d030e030c06080b706820b6c1ac4417894e274a170c6df05ed0b7e90885b885031cf43f44091810224d4041c73d030e1fa2040c187254201f42d980910aae0a044718929115e020467b89268103248c2b792c5066e1b8c0b384cd1112207c41a81f50a8611fc0b389230ade4b14454833700ee01b403d8079125e097420b8eb91eea0cd40408083038e1b1c17082df0cda1d0c34c9316915f382c493816700f601e47ec825d125d0a0671481870b6602442ab88bf1c1622bc46182811b56264a140c6e300ee01ec03c856502ce0b7419b8fd91d7a0a0496348c38b6602440c38557115e0b7419b86e30cea230c2b292c89187061c2d98091117e155c4578e0b1186382c03b88f521aa14bc4ac84d30f964bb477848f5818603041a048eb85b60d7a45fc5b30186030445f8341018a030c03d86af215923a616e9278917f262c2d98091030e155c45783370ade1bbc3718f31107a21e4382852711a922ee25b85d6916f44fc39a46678d8a0bec08a84f08aaf3aec4d3807d00f6155c2c2857912da264c4d7825d0826428a332c81509d5155e4d38983118e24a4377807700f206dc08a92b70e12264a048c5b3030e199c2ab80911c160cdc3718ebb11d222b42af916310f220f433e88f48123061c2ab88af012215742b3855f256e25fa048c5a7066e024445b851f0cc922de45f867d131519960ef83370dc601f403b8665107616f424f913b10f220f433a8689206222ce2c2846c8123169c19b80c50186030400e807700f206c4048811511761a2469c88be915f031406180c100f60d0435790ad11e9155e2d383370dc64b144718ebb2546248c2b3888f102a20ec459856700ee01e42ab81df036a06c42bc88b68aaf159c03e80770b7a16e42c485570b0a15e448f8927099a22bc27545578ace01f403b8079036e155c45bc1152156249a333c1870cce23ac4918e0b124e059c0c085a7018202dc03c88b7116523ae333856b0b4e16cc19b86e3030e23ac3438721107a1f5c43c88fb22762404953816724c1240603e807909b64b042ad48fb830e16cc33386e30ad60cdc4758687107a21e48b187210fae0b74705833102ce230a475c6ef0ad6169c19b86e311d620f443c87050a5223ec16e856b24f123ee0c0807700f24a944b18e0b09a626743e58d331d7923ae03e80770cea1a2433e903111d6262c2c083b108dd23ae2d380c5018201e44c28e0b132a16940b3858d1fcd199e2d9851f0ad60cdc3718667258a4bd2333c3370dc644ec43c8f311079199619b86e31102223c89d92c48b67061c71488fb0b66240c47588e10ade0ce416e86ef0cca242439f86670dde0b7448183390ade1994480892b1d91199e484856f067215f469a8ebe8ccb1b8c03e807b0a3e1c1443c883d1256240448388711226199433390a2920f01f403c84cb099a346c48348eb8dde269c48488eb099a352c2bc890691d7147c2b3807d00ee01e438288791102203c41d896f09da13ac0ef81150b7a06dc2c28901115f11042198ef48b67061c9508e0b120e16cc2c1857b11c2059c47545b39c16241c03c88af0b6623840b38f771fca053c70448eb91c222bc06080b700f2242445bc1fb03c23efa2d9c07700f23a720c3ce29065236142d98187116e23ec68288e11aba0ce437788eb12121cfc69a8ec91206382c483856524893b2619c856f1d7f4b540b386e31d2d352e03e8079099613342ac890691d71bbc06280b700fa01dc2d3856b11d619d4495890108de11b475f89030a3e352a75fc3a7098d357647083390dde1b8c2ae8d5d1206382c2c089071202059c4958e978e421f5c9304d5d91c2357429388ae9abb15746a5cd5d115e01f403c811709da132c266890725aa156c0f085891a9616e2682c8fb0dde269c75d89091206159c28f870510f22204407883b12de077c1a285b90b7a22bc2c48d050ace01f403b8079036e155c08a90ab120d341603e80770b0a15e44808907099a3bf4275496f80ee01e40da81b10af204547b98906925719ec48948eb8dc620f443c9163115d22de03b807b116e23ac495867f1d2e238c19c88ed0ade15944918e0b124d23b63759244916f22dc1a78343059a250c74b86ef12de19d434788ed06723b2c7f58e0b248a15c42b2896a91db1bbc03e807711da239c47a87070bba21e443f88430ea217ec77e86bc92df1bbc03b807b054a086c179870710f2210c76588ed0cfe4b7c47a494380ee01ec475c68d25b522de03b807b05460a7c33a872d0d1e1a3410d86e31f9622dc36086ef123e24ac47185fd067215c48cc48b78e0e21e442188eb25be25bc45b88ec91d723d44b988b7867223aa0c3c3291b0a2464377818710f21c1a0c3c5b311fa061c74b88e500ee01ec4218d050436250c45b82a2928719d4346894b25be250a682ce9711ca01dc03d829f116f0d0c1a78eca830f0ca46c289190b6623f474b88e50dde38a403e807700f601e47f58e0b127e159445b89410e7e15ec39786750d1e1a3449b894b12860bcc20985dd053e1c1c92282cd06860d3c43c887f10861d442fd86bd0706341422081871d7d22de74b88e51fd6382c49f856500ee01ec726888110760bcc45b82a503c214b434785bd094e) (ReplayFast.packedGroup 6 0x1a2c8214895912a192c6e88dcb07da0fbc6ee83e300be376c764908e9b97374444a864b00be372c7218ddb1bbb41044d44ddb9dfa26c4311c6230c423766382901d10ed374644a864b1dfa26c41f180cb017226042918dd11bb239e41f284c71d1537663258efd1362260429183830e1621e443b880f227e477c2774dd18c963bf44d889810a4622541f180cb01720fb46e88f3d019602e402f8c611ed137461f483ed07c6032c05c84c7221d22561028061112a127c6e78dcb1ba122561028e8f1129372e3258efd1b952256030805f21c2421c44a8e809ba33a0c871889585e6093444a4dcf80c2017c8448fbb210d225682a83f720a51dbe88f83f72245081610280611bb61dbc81c8f5e8edf01841028ddb1ec60f8c7478f6107ea3d540308ddb00ba3c4c7b0814f0b8a3ccc0118013133216641dd8dcf08ba3c8c0d888951d49081610283ef1ed60814325876f00d223123b7c3e3040a0fa41f783ed0edd373e06580c70172007c0bc87311a1d1dbe02f89990ede3d1c7ad8c61049a3cfa3b7c99900be16643b78f451f863d5a3b7c76f00ba008c00985c30b8a3d6478a8f371f960eec0a5845d1fb23aa40d88f25112b061445542059baa378c6e78efd0df21cec6f0870d07d60f9c1028ddf112a37626e7cde30c9637546f083eb07ce377c6f28dd9040a22546e5c8c50a5e26c244ac76f07c6014c01180130b32266485685c322d231847e583bb1b9a37746e7843108ba3f6403a847d1b6222546e5420580be37441568dd70686374a101c20504061d1a856c5c51bc20fac6ef4e8f87c63b22325c5a70c9612ac1f180cb0172018474784c71d01428e2ee86790bf93a3e32583e3019602e42638e8ea13717a430b4895807a2252833c6db0d9e145a821c01f002645840974e8f89563bf406580c900be390474585292086271c31086b11d1d418e330865f0bd2186a82fc5db0bf53da62638ecda05a423a325cf6907de192c76684ab07c6032c05c805f098e423c179902d849a415a7b4cefd205a12ac1f180cb017201847b450438a5214744c690418dfa3c7a7b4c4c722353cf6263912c8c9712ac1f180cb01723cf42638f688c8f192c36786469e7b12ac1f180cb0172018479e84c71ebd40ee2c089709e7b12ac1f18efd07d23b247ab866100be3d143088f3c9f87318479ec24d1e793b3625583e3019602e4766806109560f8c06580b907de131c8704ecd898e43b2630c02300263182760cec11f86062c7664ec1831a060c760503987ee01847b0503382963c52466c4d30b022332818c6eb0e6540b6294852b11b1402e2a885a4a00f1a3c04c847088330d9c20c4ffb838648ea7ecc0c7003e45840bc4e038aea1cba3c7c5a50f1d36d66d98dcd1b6206146e54db39b6636d40c58e029b6706340c18db29faf18341de4fcf807201ac1cb87df0eb516ce34385b2826704d4099874a9a2b34540454fcb8046004c30683be9f9319fc16f43278df60c9c19a4fc78d1a1cba7bac24d049e3dd41a790469b2f1cf46cb4d0d86c634327e0c06100be38fc819825120cd3efe37c8f1e9f77018402f83eb07ee38fa7cbc24b049a396a778c0cb018e018402e8ef10b493dd602e8f719f1e38cc0a58ffa9e97017c02e8e431e5b3e5c0a590069e3f018402e84d30a2d3c663ef83949dfb485c06580c700c201742d286f91de3136c28b4ee99c320174773ce69029a37ca6c2cd851c413b7e2bc872e9db3093c12690409da71a341168d8705e93b2e2f486489d93032c05c84c69d7f1d7c3f583ed079200140354ebd8db61b7c10c4ea78af206e274ec36307ce0f223fcc475086610641ca87e10ff136568cf83e09b1b12641f04d85a022093c8044d5d858a4aa26a5c0bf017a1aca69ac4571a670dc4213454f8a9e47fa682c211048104f60e1813c93a703ac0d1809a936b13741bf86e0935f15448bd499d856208f22d0c577084216824cac5cd242e451a4c9c1b51a1e264608191fe930b1b844c1c49506fe10a24bfc1ef126925be43988530cd52096429882492db1034335494189a624fe38086e0927717742fd49358afe174a495c1cd23f5249e33b858d124e1b14361885790ae19aa494c90505921aaa493c58d0cee460c481444986761122491c72d123306d40d98045013d22be2f488ae88931a24043887310021122489c7010a21242633f86970bba3654335490785ce049417c49038abe16342a049018d2a178c33548fd8d1e026415148fb873e0ebc01848f58092028a454c9430101020e04188a891d3196c19a48e59c7241bc1f4907091c71a8c31348a9810222a44a1865891874184839866920f922a60c380c5018601f403d88a9214e43ac35689c50cd243e2454c0c3030e031435680c3004e090438788a921f122fe422886691531a54497470f847641ea2abc6f7066b1cf438740918bb24562040c0810aae25440c389190dde1c1c04886e311fa363443c883d11fa030c05b807700f60b6c1698ee704fe4262048c3351282269c47285650ade024219ac5670abe024649d8e0b127d02060c380910e7e1fa404080c50186030403d891706821abc85689d0812302042ab818701220b7445483351c16268c48b807700f222fc75388f8917f25ec03b8079010e059c75e4335936a274470589a30abe245c33e825d0b02382c4d1833700ee01e419a81671d3a))) (q (ReplayFast.packedGroup 6 0x32c05c84c700c21e042e44dd1a2120fcc88f4d099a120fdc1fa91029a1344141f9911a98ff17242634c7580c231d48098c7f201a01841a1901a98ff069c63a806100be093c8014c75834e018402f805d18fe374463a8d09037e39547ca4d09834e018402f8df9034e010c0a880df006a0f8c030805f00ba0fcc25581e50f461dec6848e0f049e3e548408ddb2115383e030805d218643347cd8ddb98c203e4272811a98eb376c25581a707ee3744021815101be00d470780f9037e31d2707c06100ba3eba6edcc7f00c243841a190fa9ba331fc0d3804300c2017c0c0818d1ba2421c7818e0f252e376a707c06100be37e677490869ba3010c0c081a707e63744063801f02ed37460c1818100c21e0405c805f00263b047ea8fe11fda027423184651996093c7ee4c7f98fe06fc02e806103823ec40d3804302a21e0408a83e31d1e45e42df8dd11e7a06e44554c7f87c6032c05c8c7f098d342673380611f8209348224c7f834e010c6fc87a31c1e0544030805f00ba31fc7ca80f9192531fe63f8151022a0f8c06580b9049e22ac26180c9017201848a1845d05b63422707c1a70086054408a8d0f1ba222aa6fcc5a7034e010c0a880df03ca37460308043034e31fc0c683e31ba2396477f83f51e093746030878122f2485a63fc1830302031c05c801f0026027422e845118fe370e67b817898ff01847f683f51fe1069e03080431cc6069c74149d3831a036404541a780c20f8c06380b90046004c0d384e50a3a13a473983bb13a6370c63f857d03f5370e030805d1bf20524063801f1eb2231470785191b1316640bc4c7f9ba231fa4e9c3e3034e1394011801300c213a473983bb1ba201746fc814901f216144e98c7f022a06e263fc0610f023d7a4e9c3e30046004c1dd85851ba2017c0308e3f00ba37e43c08d8908ba026473f8e8100ea11d46658e57055a03a48da81bf038638744e98e0e834f018402e8df902920454063801f1eaa31fc6e18f471c1e05e40d3897111793d1e030805d1bf2052408a8f5518fe370c3c080b900263d1c04e809b1eb23d6c7b0c68f1ebf0d4c3974f5b80c2117c2318e8107e239ca7acc06100ba37e40a48e1d030622aa7a3c06100ba37e40a48115117a160c4b84c7f80c201746fc80f91eb2383c0e18c7f1e8d3d66063801f23fd3d56030805d136e14642cc8efd13032604294898c9e8f00ec0c5811a9b73008c009857b1b713d1636d84fe9e7f160426984fe9e7b032c05c846109853c56142808c9e27018402e86db0d9e146a780c69b24b939861f783e71cc13ba612790c89a0f093c6834e55849e3e6a71bc24f2171010e1028042914f01844538e2b9c560fbc1f690ec9c57438c1fb90e09bbb014c74883eb1d19372e88483f5224522561f483ef2229014e1f78052840b162490b405387da44b2021c3e3040a2254021873f1b960fb41f483ef1bba014c71590ed069e175a715c3e307da0fa41f78ddd0e7e001c6efc0cb019202e479e84c29bbb38ac88985bf221d014e0218dcb112a1cfc6ee83ef07d2001c1f180cb019202e402f805d00a600843978e5922263eb48418d070b8a377c07082ad203e130c88581bf08621a3c230847d04d63c0477490ae9bbb0fbc1f6805f211e093c8674dcb840a2254021873f00c238dc6e78dcb07ee37748704dcb80c21dbc00383e322360fcc6e591049c6f010c0308e55040a017c84490e3049a38da72cc0cb01723c5272ac04307ea22541028e550b7e1cfc00383e30196032405c8061098639647898d091e7b461416d4f1380c2017c12790809dd300cc7894e5981720f8c06584c3112a08140218e550b7e1cfc22d8e589ccf0b341278fc09cb3001c3974e558e7e001c1f180cb0172018489083f507ee441c88e8f3f1e7938de17990548087225410283e300c210540218e551d063a0474283f11c6e39ca72ac8a707c6017c72a8e431d160f9473c8e2b05e638cc39f85d7069e092c72d4e55882a0f8c1f583e71d1a39dc71bc73f1b9538be1258e589c5b47ac8fe4dcb9c56372c397860d1e89372e01180131b9538ae011801309ee36e62be83ba914f01847318e6907d6399a021c895242e018402f85c30b8a010c7318e391cd23ba43f488d90dd647f42918877117a44fc82087330c42232a021c3e3019602e402184c28c973a141f38e7a8087225410292170c960bcc21885c50b8616fc20a83e3019202e4030805d00a600844538e831bfa387c7198e79037e010c3978ddf0d1e118474382db04d6371423e8e5b1c6e03647a38066914f0bcc2e185bf082a229c8bc80611c5a017c71f80c901721a3c16d824b1cad229e06480b900be0f9c71e8e2b0e5e1a3c16d824b1ca91056030805d0829192e22d845d089610c444a8205242e171432582f3114e45e42078162914f0b341538f5524da0324030805d00a6008413588a71b7238dc7ac8e2d1bd638cc7098e2f037e3d5c23e92429eb3017c02e803d011a1da43d2824b1c8638546f68f57829a06fc0f44e3780be0ab41558e369b73017c6db824b1b713d56064802104e609ac7a38db704ea36ea7a3c279050a388a7a2d0411f7e195a79fc0230026116427b83ba9e7b1cbc78ac45b09853c4e13c80669987330c0074de38ac23dca6efc0cb0172113c2614ddd85e6376e12690529ba3008c00983bf0d160eea6e5c3bf0776) (q (ReplayFast.packedGroup 6 0x400e26f813f1b013fc6628858d188d3fb608b87089fc3147c27944c989921c2a7eed1eb0e093f6634b8dd89fab082430d4fcb896e17327e2d13f1e013f0e1d4861a9f831a5c9024fbf809e11c27ddcd6b0d2e214c44f8734845f08bc30d4db98de636e27d8c1c901a53ebe33f87209f5b17747b44f959b2617f27b9c38d24653da637591589a5334a46b54d518dca35427b1c3ff0c9a19626dcc23b1b713d7e34b87829aa319e46a84f5b906a35aa6a8c5dd1aa13d6633f8c56932715fc4c944498ae2112278ac6f322810476020811c9a0f03946834ebf81c63afa3fcc3650ff11d3606f874c80cb038c032485b893e216a6fcc3391bf1372e01e8f14912b22546e54f558ac242aa493c697124d3bfe33b9182992303746484ddd81ea48f26b0c2bb24b1344e01d8d129abb157c6b04cb581ba32d2448c1311121107e240841e911b0544446488b8066222a67dc1d51bb933e60ea83d093a700ec4e94cf18b0a401a300c6790c0133be0eb8d5c99cb19dc4804ce1821233ea637c0ef18dd21ae06b886a8f2701c438b807519e246c4677807319ca4c3c670879319f21b543668efe9e8f1c5c91f81d3026d153e0ea854e9e7b1cec3f441af808a06ba782c72d0e521732781c49b0586034a77fc6210c9a065a77ec4a70b6d3ba60fb89349da3081c1204ec98f860a2a761c9130e913ace26a8da89d1f219435c4e7f843e1a1c7674e7d8572091a08ec4e9023939d61038244801300241e44e678cfe17ea730cd290e09397635e92210e15396636f831e9caf1d6403543cd86c60f320bdc49502f5395624d8e4583b616924cec201133938d62b08e349c8343ac87c8669214d38fe33b86810cfe305271ec683162d38d62b7856d152d38c64ed89d70a4627923bfc77f1da23f126e8c57b09f528a6514856513b5216e1f68dd08edf1a6c34b8bee80a7014c746885b1d21014e029876e9c5f22fc35c454f8222153a715ca5314b60e3c52a4e1d841208ca70dc4d50aa9383e0ea8da49bf315948f64df78dc228046efc5f1006137663758dd89b1b18c46c64ddd8926402a6edc109244d371617189b49b83040418381428d571bf432146a98d5203443554db98d361cd444e87c910a20bfc3638626918b012404d48ab87e2110401f80dd08ee0d8c74e87e7250a1f7c40483950a4212ba398cd2303f5175634285fa855b1a148ac41a7918a147c77e88d88087032c05c805d07c6010c0d382ad0baa0fbc1f68fb3098e0ab40d3804307c601742ea83ef07d23eb41f68fb30e623acc08a8db91f0e06340a88d0f115536e61f185d507de01741f68fb307d23eb472c87710b91175602e811507c637f41f583e71bf637dc72c85d5242e01743b891789a1316140dc4d07831a37e2662c58109fd318606580c90d5d26062b084cd09d522e6265851a914f19fc35b48a59c8a39741258e348d6304544cc45bfa42216f21e8c55102f10f1e0df8dda855b0f8c1e381a7055a0fb41f783e907a2443c6dc88a70e7e175c2df85c3869e433a2dfc05f049e423a1e8c3c7055a069c10286b10b7e170c1f483ef000e0f8c02f83d1078e0ab410286b107c6001c72c91788eff06340c18ec28d630f8c0d383ef07d2001c8898e591b72348a1e8d0831bbe341a1e3c3e3019602e42638043055a069c1f683e907de04541f18ddd221e0f1c02e80610a32032c06386b0878f017c8478c6120590ab60d38043022a0ab41f583e7078e39dc1e885d587c6032c063806100ba008c00985190baa0eec358c9b70b490f460d382ad07ce0fac1e38e771bba010c0a488a7022a0f8c6dc83d111b21cec2eb805f1c8226646308e31069e38ba1e8c2ad0086052408a85231c1d0f1e02182ad0292069c1e883c68bab40ec77e89810a3a148c4d843d180c2017428c85c50d610f1e0a483e701f204541f1806100ba146420a86b10b8626642cc85d51c3606fc95a877f0f0a496c3b287ef0f460f1c1e845d58046004c3988e590baa3f641dd46b1918a3bf429488d88bab04546d981b111550f461f383e30196032402f8e3d07a2232c31086b11cf90f4606580b90c3e0f44261800506ce10c44e98e7508a237021e3c05d00c214641f383e3018e017c011801301520f1c46590410dfa22f428b851d0a461b6c0f288d90c9206040c1864f0baa0efc70642ad808603e40d3811507c634246628e1f037e0ab423b83c708fa3a2c46592b51d0e41043bf8e1d117a1d9473c8389008222e44e984511b890ab66848043198a229470f88a71cde06fc02f8e4301f20d0c72d82ad1bb703948da4dcf8d164582684c043028a387c662c8a7068a39ba453c043114e33140a381491cd133160d3805d1be60fbc7cf48a7914e34240d38cc51cc239a26dfc1bf256933161f180cb0172131c6e78431008634241f187311b7e00ec02e8df301f2376c70c81bf198a274a6e7c043022a0f8c06580b90046004c260899907751cc606580b90e61342645381a707d20fbc86e830f07c6396406580b90986131c22c8d2298eb112c2614781838e4ad20d3c1a700c21e0463a83e31c56376c764478198ea069c1f18061069e34246e790cb07ee1e048644dcf9a1231d46e781a69c3b008c009844b22d226dc1dd4dcf87c61e041278dce8f0339643c04df9850a0222684cc75034e01846fc8d089c1f266445e4df99d1e376e2e292168f03) (ReplayFast.packedGroup 6 0x419476c8e52a7af06b439753d58af205cc2ac53d38f9222729e8c105020e1b829e7c58519fd4f362bc8552a3730b7411d91b89327042c28b408f811e06d20f7c1ef01a6023c4c953cb89c615529e4c681248942068409030a78f15fc69153c58026008c03083c108054f0e3759258a7834f04291852713d14f0657a852f13d94efe9df85230a4e28729dfcbdb0a5e28c29dec4cd0ac24dba322c6fd0c894eee28b8cab0a214ee622d85d6a76f177433553b5a12643441278e90a7671cfc0fb857f11754ec62b0856d180d1e661c78798a75f1b94861438d871e0e329d5c73f27554076421901ca75b1b8428b837b0c56333a83fd0c11cde093c83f53ab8d221cba9b7d36f1111251e4a3828a912f225c78053a9a75215842b18bfea75330942b68c08871b0e345e953a7897612cc06953a58b0613ea9d1c6fd0dc2377e2f78ddea7434c1c018539f874213fa9cec04f077a4e6e0178232a4b3177433c92589fbb1bac7ee510ba21617f29ccc04f19014e5e169825484ef1a5c13b539589ba46a296fc6870cf22cda8edc58d147120368ed880ca20f483c25747638fb61d8a3a9c7530e1509de34386e504ee20f4444910710ca20d435c82752721432e8659390916f22dc4314831816a20c42cb4277843e4b7c45f82769b5f36bc39b51758d2e1ccc94d92de9f2b45d43364283894e16fa13bc5dd0d7209dc1418f9527214c5e33b9316a727159c96353918bba19b28ccd199127520fe2b3855f18411e2e3c5883ea71f22fc35e509184764242971c8730bba4b8a9c6c5e30dea1a54857c23b0c4d40b624a902c923712c4857482583ea2094335430580b20c1448d516394020ef2583cb0722c54e2e3729106a713145428b84970b494e1e1638d04a70b162471653838a562f729c0c4dd22c94dfe06784c4a69b1a0c34d934c870313741e98380a6fb14b49bb49038abe240a9bdc2d30d714de626e86e0a6ef129c1698e5ca6eb1a5c9935373881a0e0c23347e7a3ee1f9a9b8c32523c94dbe40f8542a6db049c11882f8a6d7208c4088980a6d320ec43653678d2e423a9b2c3af0c314d8e394835ea6c31a5c37987329aaf20f46ab535f892610a29aec87f109a189a355c5e90d554d6e1638240a6b30f6420452438bd21862355c3d90d55359621c86ba983f490c60f49039aca240a8a5c4cd22954d5e00c802f0775307e60f85690abe2fd260fcbf70ac6307a8cbc5e9232d4d565e3856917ad4afe26692bea69f4d3c9a253538a3e148c2938a169c7b19dc71e5351a36214429a7c5210a4a2fa29a6c2d3264d14765bc851d16ad4d2e3a49170a693159c2b08c3ca68f2d942918b50a68b290450f851d14654d0e2108466a58701dc03e80b7018a4b0a7f0c5671fc144c689690270b6244c29a0c55f184938de83b8e371cd14cfe2f186950cd94b762c184d325b9101603080b901961314202533d839a06ca99dc5ed0431433e867846ea6730adc135411b823648640f244178ad2105a99bc37108514cd634b9030a667104c49353198cee4c62997c6770d062c82991c67726454cae995867b0cfa2c32995cb370d123072994c5ed0bd23652993d22323f94c9634d86b6a0a71a2c829454782ba151a991c683166d4c862b3855f18454c7e2b58569153d0b7e0f082dea6370dc421653198d021a0c585500d89a6403298bc6830cfe2cba98ac04501354c360a1851aa61715ac2af8ab4a6134c242b1855f18214c2661e856918114c1e37f85f10dc14c16022930381da026a97ec06902b54be608a819ca5ef15d426a84f9136e0dc402683bca5eb1b8c97a52f38dfa1b82977d2ef154215a455f52ef8ae215ac60852eda5da15a42b58a9aa5db302c2b88ab8a5cb21644288626a5b7309c73f8b10a5ab1a8c480922b24b93f567ea826aa58f2c3c2af8b10a58b4b142af856515494b1660f856b154542b68568510a583240491592a0a5531a1c41e46658cca2122951c56f25454a9e1c7838d17a13f562f68fd4a54b15842b38c3aa54715842b38aaea5431a8c3788732a4db0e3c6c15259843e4562921c5610ada159c600523b81d6026a79dcf3b109148762b68872a423159c5364833906621da8f6c5db0dda45626b1c61d0c2e0ed46b151eb89b6244a8efc15d0331461637e83d90a21460e3768706960f19e45835163a2c61a1c3428b0aa2c72cbc3448c14960f19f433d8b06a2af132c2765141a282455c54a85691549455e2b5857117ed45062b685670ade2a62891c04701394486556857117fd447624485cca22703bc04e510ba2ae1c2a79dc81509e51e666c187989e4f0dfc2f94eab9e4e3cec0c28eaaa2130ddc2488428a20f177433c90fba33217f24b7c5dd0cf225ba761cec30a3143860b38c46a1bb1bf432650d582ce2a3a867d22d091211c2866cbe70a5a28722dccd5f0b71432e42c88451275432667a85d092cb010c4b24d6590423592861c67f25e942be25c80d2a15b1b6c32150ab89ba00c2847c6f30e6934ee2c288791102203c41d8d3a9f971cfc7e5508b89e220544245089a2ba07d2730c6ed1cc23392843d01b210335dc44e50558db61b3c2885053875222ba822c69b2409410e0e8810902f140e607984c6a05b26d4916501fa452407643286b6a0371bc434d8732a02748dc35c824b0c4d403637c851098671a6c619500b899a240a803c4df0dc1)))) (q (q (ReplayFast.packedGroup 6 0x3d5e7ab87a3103214c2a57d4ab1f250f2e1b3847d079552b6019806aa957055c0a68de69f2703647088f7d006606fc0a58f9303d12be6341867f15f152a605d80cf0985529e2449336a94b077ca51c73f0af6175aa1cc08713e53c360ea81769ba73c34a1c8dd28ed71f8c3b554a1951a16345454c8d83b245aa15fc0e71919083e10782bf0481527e124949d85c60c8c02582f6a9370dc49af5499890e11ec2db511d8e520a822c7c69f0b1e1cca2cdc59b223a154aa4bc73b232552562f783dd0c91524e33f86e5251a1b0487d549182564792a47c6db0aaa15641bf935ea91b124c21354898dbe1b4c28a49efa91227bc28f89eca9172c64595852113e5522629685271621521e2cb816f24aa20b2a42c697203a428a1c5c4a507161adc45f85d4a90744e427c5481867e0d5aa3fc84d113d51f626f8516a8f73c0494d9236a8f30c8c8f25477867220f26bfc6e3067215c46bf547586463302323c5dd108e214c32385fca39f1c5c8e7501fa03e19aa9a8d19526a151ce0278eeaa397472c2a152e38dca4b8a2dfc1e1067216faa38c62121c91d3e379874f23b151be0e48176a8db14242818216a8d706940bc54698c6e32faa19c03501f6060c06f816f286601aaa33c1c7282d51962418e9ca8c711dc74e546188fa0d9c1e4545f81f606f40b74cb387ea10f465952218b5e07043a64fab821233e23bcc0350ef10d361a6872e9e1b05440a58f0c9c3715d470d47f1901e1fc27c7c14b1f1d188e31190769dfb15a477e40ff81fe03e4276491d894e24727d3c0df03c63e4e95c806a9b3f0fa48884c6180c2017c02e8fab1f2618847d345b98ace147c2dc49b1a4421c1a4d6c147028a38824d4c05f00ba269636e86cf063d256e16e82fe8c8f4b1410d82570541010e63089ad1362010c4ad873d0c8e367c4d246478086256c32389a90de21a6c78090138bb619fc44d889d113e210c42887512025517612586b88c8f018402f86530c8d26b64d68fc51351391e1698683264d26b6030805f21ba1bac021895b00be01843238651134a19fc2ec9159135a1a5c99382510496391a7e2c6ed0e0e3f1443b48af875622ba683c03b1a0d3afe23b8ebea79f0514a2e53b781324f3a9c8c679276d4b1633c93909dd31cfc77452a3a5464b1249dc6791275356e3458d5a9b97036c6e5543187fe3772689c0d91a25509e2b99426a79715e49e552398d1a50c24e4c57513913f2601792388267015c0994c938292324a235c6e51f9111a6235872d08d151760df9416a5530fcc01c806a9a17052c75f83ed234621f400680031a1536b637292a88e6f16dc6d68736a8b70b6416b80d2a8b3158c4375457809a46dc09754559086180aa29c04d077547362b284cd022e13b48e68df8a8a30af4925544f8cee1a0460e544d9ea239a40a38f9ea8970a9c15282d704e151262c691d8a88f012402681b0a88b01dc03e846ea88701e403e8558a8832254748543f827e145ca068514a87b04fc18f53f9a7de4fe2a1dc5eb074a1852a1cc151028a37c2a1bc349026d50d636e86cf063950ce92a875aa85b15e4a16535583ee343a9a3c4cd09e12f2e9aa85670ada2f2a28ed3470a394e0e1db9382a86317b41138616a85f07248ff542da56e4f34018542b849a397a9bcc70126f1424e82c8e91049a424a9ffc23127fd4dae9b5900aa13b06e40da8121213950a617191a897ef14b45fb428784ba0a1aa13c5991b4d50960b180ab0ed9508e1d284d709fd42e6344867d173142961f08052a00f1bf4803509d80f200c281ed03d185a15a45ff503d8ace15b46084ef9a14a42e413c8ef8a06747fc0da4eeb80fa40ca771c71728453b5676a909d1dd609f48234ed59daa09d41428ee29dab3b5413c903ca8474fbc49f4cc382c604dc6618772a843159c2de541f8b12369a9e5c1752795507615b826c927f136c49f40aba44a02ac13c800e992300fc648541b83a647faa0cc1b503724fee9498136a0670dc40184b89a0662e242918b9ea067147c9fd4f87885a17ac1b8861a9bc33e1c79b90331bc1505e07c92b4a18b147c5014f879c3e37f40a88f869c3f05140a38e1ea107420c73c824f2189505616082709987489466154138cd2098a917c02b245e04da9ecc37d084d4d1e9a3852927b14e06a0393f927015046179830e8a7b1f3c438853d0661503e1628242a81b125c1f0540b849e424aa04c2e30641501e171893ea80b0cdc93053cd8af2138c0ba93cd26be15629e6c579279a15542148175233d500e0b98554a7b32d345a8851f16ad3d4e9ec8f52a7ff45949f993fea8031bfc9f786e0a7ff048417b53fd906a19b276cc0f9037e46d2729c36f27e5389e7298e271db240ba9fdc52917094fe63809006a7ef185c36e85eb0bda0be49fac12100614fce17282e700614e0e1d29382a7df0ba49f74c5b8092316a9f8c0cf07c14f9e26d93cc9ca74f9c72953ef85d600c2260c48d09814fb69f68a130a5a2f5a9f6c5270a3e285a9c1c12b27d14d3e2c493cca09b41dc826824d1cd14d169a79345270630b29f5c1750ab14fa648382f905ca00c29f3c251049638e29f2c12b05f54f8e38084df05d61b8285dce6b21764f86127907aa7bf160c89c8031024613ea9eec22d054d497639c925d188a163462748b3813222ca28ec51d16d94f6e28f8b3ca7b33ea40a38e6e9ca7) (q (ReplayFast.packedGroup 6 0x4aa2857c67923314236614852d145d41ae28f85271479191632290dd07b2198281bc6f306724b5a818cda32536428a7edc6f5215d3f5e0818cf88c8f0b34323499393264eea7d4c21f21453e7e1628d049f3b0df42a6922c9f37346c7c7ce0f0aa50a1e19b82869ef7360c6a64c838032320a79bc04501453cce16283091a093c964a487451e470b9417a4f1d8d1a08b484d4ee78d1a185a76ec581076213e275bd3f90061126e24d94509d534e3c30142138dde256c10991fc9d4b136c9ec495b8476256a452c8a51d4a093c12690489d4b40dc128906a9d0f1c941508cc283cf16c40f340b580aa038415580b49c071c5c7014e698b1a40c208dc0f9037e046a731c5832905396e0238d8a9c9f26642bd804d09f1381e16e832e9c0b126c95e4dfd8d1618726fbc103020e15526f8c58309fd37be0c681831d6d3626161827099df1b9c2b7883c99af423488c8621225526c64d88ea491bf237c74d4c9b9d523c940c28f3693633ccc0c28f2291bf3c740c28f2a8ed326c435e41eb81b206344e98c9b03d504ee1278edc81570bcc1af4085806e01aa01ec9990256266404280ab11c204ec2d388df04e637c406c803d01121da43d281e7037606f46d28f7a91bf021405588e111be37dc18648e19dce055c0a58f9e91bf33bc05580850af61cfc0ef85d10bae335c20085a70276077c39f857b0bae174404280ab19de00f446f827d01ea23840a5814d2482393a470c8e1248237ba470c1571f69237e06c88df11c2022465187690f4a079c0df8df502ae3ea2677ccef015602140ef873f0af6175c09d88ad1b1237f4186828514a209442008e009bfb077c39f835f1bef0bcc4cc4deb9fb62a426c4c0d913320214055813b0b4e06fc0a5814d03ce37f47344cef83be03644cc808501561cfc2bd85d70ba2123409d85a719de37ac6c488ad1bee06fc0f391e71bfb1e841798765065a0c326fbc0691bfa14bc6f982f3061a0a141258a611bda51a4a4b4df185e60c32456c8ad02ae052c7ce48ad915a37c26f5c3e319af077c66b848d1039370e22594a69b13362439f81df0ba203642d3835f06ba0bcc0ed830d065a1da43d281e7037a3dec0818dc2861b0c340ab8f8e9b1337dc0a588ad829a396a186ce33029a37aa055c08503be04ec06c807f0b4e07ac3d187a124b61d946c491d5061a22b4702813702c649440554311848e090c18882109c0b0c346d548ad8e7e15ec2eb80f50ba2123426184310116000c3979311256a1dc2186c8ad1b1202140ef830d133137de7ce8df107de3e6a6dfc02907790c362bd873f0ba2175c2468725103a0d741af84f5061926460198088861b116c24684c3017a076c1a0830d0a2d22b60ef873f0af626642e8807f0b3e16644568991036922b66df80071b120dbc0ef873f0af626642eb85d1091a469c27a916f009a036409d85a703d61e843b28033011610c41de85e90dc2018445693f29b7f04ec6df89a7115936fe2bd873f03be26642e885d71b1216642cf836f091a469c2d3813b01b207ac3d087650f46496c04284f5132237dc07b81051b7e1dc49d68e009bef077c03f81b506de12348d38061009a03640188df7037e38126fbc36f00c20134018916f091a469c3b882e51bed381695a800301fa02247ab946d0416381c13e8e049c2303f495a4d898b4e04ec06c81eb0f461d740ef873f0af6175c1f18401295a13942d381eb0f4620641f185311d2133be2bd873f03be17442eb859922d102162bd873f03be26642e884f5027603642d3808503d61e8c3ae8cef02020c8c6554cef8e7e33bc39f857b0bae1744246872f06be116c6c483e3080252b47354cef826e4c74207835e810b1cfc0ef85d10bae169c2cc8cef02ae0214187931d026d02168b4810103b232ac285805d091a036403f81df243e06d4191872f28ea38247318e6506be0d6c22d8299037a0aec05988e703ce23840428e1099df077c39f85d70ba204040ec859922d232ac380850b091a036403785a7243e33bc019832321c60d7c8748e111fca06f40f34e118f461e849428765011610c46c483e328c133be7418e8700b611f4708878d0b4e06f40f3879f0fea0aa46778e4f1f4f085c1384cef856239bc6778e429f27124c2a88d329ef3124c6994de7837e052c7d3413b8276266229bc375077904ee2bd873f03be17440c08e0f294a14dc1f180d9030a3d5c7bc848d103a01342d3872f06be116c98e8f7b1bce06fc0f487a324b6116c0ed848d07c604ec17e8f7f86823df605e84c29bcf0f8c6f3836f1fae3dfa7bdd4ab1c22052c7be4f7983be1cfc2bd85d103021cfc0ef857b294a14dc1f181851eae123440e835c9bcf379c7be83ef1ef53d5e7a3815e903b1cbc22d8d888a6f06140c081df0e7e15ec2d384e513321744092853706b60c8c7078cab1f263d5c7bc453793320494a5294b108b615ec39f81df0ba212340c285a70a6e4a746c4835f0e2a20726c4c0f509852076194931d295e287a38ac18124c914de2bd873f03be26642e881db024a5294a58845b030213942008d8903be1cfc2e8818501b2169c94e87151f263d5c6f38157295a207429b471583b61cfc02e922702861c541af947519460a644bd8087122d4a7639f81df0ba219d42c4818f03224a727abc0d9029a3d5aa58c57b0e7e077c4cc85d1030a0604707815f0e5d) (ReplayFast.packedGroup 6 0x22dc35b4ead9f163ab4757551d89aa1664a138cf706e2546e6818512a69717349a585d0aa3317a497955178a2e04049dd431d8d363c04a3f862684230c7418f82c5042144f615d82db017644f2a8ad0011f22052c71c5513864a3302a88c32905ea1b4c388550f86523cf26e0c4d312e213e402683bd005a0dd41b785110a2e076491381431b8204dc4a0538185c64e02a86c56b14a921c616e8870aa17219c4288fda8ed700fc1ca876b01155426296870aaa0f0bcc18f4d0b88ee342aa82c1bf03c9540e0a982beaa03054c63c543382a250ca918c3a91bf9244ea5c8913027e48c2a7fc33b06722bc2729c0611ca50f0e37383c29f3305dc0be81d50aa53e2e03f8ead1f160a147cc54fd803200ac09754fb824e04846ef54f981d6028294dd29b127553de2388577245a11a2058c697258902a6298881710321fec3d183c9016202a40f254f5890616bc1e492650a61109e2448426a5730fd491092b929a148660a982bf243231e23bcc0fb0ef1484e23f9212a67f097499f50ab820e42aaa79c59d0b9e53c624585188fa719b43e9832ea7430b8ca1493a09f1f3e3c95854ef9a8608b49a454ed845a4fa2a75c10302f1444e0229112a9d3040ca35c1c902f13ffe0758ff9808a02727fbc22d1b0f1cb4a358d8705f13dce9f981370dc1385e60486891645385633f8f729c27384c70a8e17049a3ffa70ac25104963852709cff91c26093c7fb54e78056005c1194e2f8d061a6c7178e7ea9cb0ce494654e39a861862a70c4a70d6d4b8e33c92e2a9bf425c82e824d1d2952769f982f8a5174a2c30c4cc5871e17521d9c3b319894d962f4865126c95136a4e9474a48f08ac09382f893130b8c17a8989045604fc01846438bde0f743214ecb87b23b2a133c2e306460d641ad82670635357e2b78d5ea11b0f6428c506b8ade2a2a6afc1171aa9240e2af89030b6e1b0c6af4ee5891211440b84ed7a0d64232751c07d0926491a13acea31dda3b5c13a8ee4a30f1ca41ac4f0f896e461a6f9c1d523fd3756a268dd51e1e05546f94dd5829e05246ea4a219442288c28f8a26a5cb24042f192e49d070fa41f98e82a9b707240fd49059c0a2412a65c67f0bb61adc45f85fa9d37017c74d4e1981ea4602470c8e11c31529e2698edca8d70e941db84f727d14ef6173812112c14cfe33b933ea6931a3430d5341870610349db524f84ba0b7419b832ea49b08ac09682f8a13f529c2b7856b185941269a4934118593f4e395872908ce11bc077809a9f9b1b9c9de48b38d1e22ca3dfc6830d2a178c3df4e0d9c1a3f4c1268fcca07f0b249274c71820651aa072c0e518e13a8e751909f04fa4122751c28504f240fa750c72b037132ee0738cba9d3f11a434791b10aee11c274dc20723653a6624494da9b633a7c74d8e9f1b62094474c8ea1249a3a8a74fd4cb1d3d537626194c1098e1a3c69154db880231d2a6cd4751cf90846108824298e30abc94443e588ee0f9463846ad8c621ab273cc36f1cf15306261857d098d49be0e0926ea57703d495d4e9ba9823a6aa65d4cb1d41044608781110c8318ec32086e0a9af16648ff54d5895e10c48bd94d38a72165a95dc2bd2575534606f815700d5504e1599412a99f0f9464e54cd8f0a1fbc1e754cb86863a8a12fc0f104bd532623a83650835531e23b8809250a3a72a62c18102ed46ce50091b2a98712141e74f9d89263e72a60c24f1b614fb62a891b08c5318bc31453538ca24d1634690629cf30ff46c643e987d239e41f6910e87d30f941f48e8a94574d149f693530a5e14a451554bf93b6277c28f89e4a97b0bd48f292b3809604ba92ec7350dd649727c6c5270a5a309a7c2c25120b1386680a8e19029e3e12784c14f02aa055c7844eb181be4aca229c45319953ab6756827d04ea3ac2756cead04f23e32a45c9ef291552ee0a094b98e021452a01c579280552de2c28466a96b31442908c36a557013c1e0504f81ae4aaa7a6c00d0791371e827907b049a39aa09dceed0276371a2a5c1d50a9648fa7a4cf4d1bca093c7a44db382aa36caa59caf50ade29429fec3ed07ca39ea2a4c4530a923de27dbc56f0ae22fea7a7c4d325e50a0e2b482829dc3129c2de4eb98d163d3a64dc4cd022e13b24a5c07d00ee01ec03c80871dc23ae4209816712951dfe3bf8c9a9e9f16041d894449e870eac6664f298e2e15cc397496f8dca25ba78dc68f22c13b1e36986dd0c851efe143825d27fa1efa762c1471e9d25a64b48f1a9d833b147db818b1e5139260a38f429c4b4a14a304dbd8d164b0c1d494449b77062c76349b19d8226c26dbcdbb1c4a36dc13a8dbc9c4b09e413e8e249c4706140f24dbb9b76388c1428e489ac71a2c6b154b18d2e391aa57c6d305e952ae34586149e8b16041d88f451ab53c3633d85711079346e01684e11a363c342a954a7955a159c55f54a58ad6159c5535497a92e15942b08a78a92f29ec2b78b9ca90711c42368383081a242253ec5690ae229f2117c68d076e08baa36c2a528d303b404e54518bda089c6ad530ba6162af42b28c3aa7f30cec2b5883ca75b0e3c49d538f8cfe1ae2988ca41094e289a954c67f251948ce33f9232a53b196420452658ff6205a09cc13928c1479e22880ef0912130a8ccc1f70ba145fe2d384c4a23345fca30445d88ba346268ac0dd28c210e468a50e981c6))) (q (ReplayFast.packedGroup 6 0x105406480b900c2017c02e8995061a07dc2e291730812100c306865920ce4b4c86e430d80be01746f082f31c2622b4763830c932b01741a783431e9637841798f751cdd23464de899511a13c7e8438da11195265602e801f0026375447081f7025e00762bd873f0192031c030801d132a3d0c82085c5253926f639f80c9018e017400f8013003a23646ea88e103ee04bc2bd89951e863c7c8208589137a1ba480d89c6aaef1e6c0cf50098dbe37427fec58923dd26ae2ba89aa9bdb384c4568157029a0c341258dec9c43017c7fe8e21049a4022abacd85031a04ea468c7830d2e2342ab9c477079155c629c816eaa4f1b7c27f4da180c2017490b90670b123682a66c843127510d621a8eb49d8f017c76353fd8cb222929ecc0990d1e0a9a202c3c108094e1e052806a997b32f47084f7b8d0a3dea871c1c103c9188e030805f0c46438a6c0c06100be017472c8d8085c304ac1708df092cb25949c29216a6bb100c24f8768a29b176c9ae511f8af6173285bc56528ed3b1e1258e4384a2390a6d0c06100be549c86e408f83e6023a2a1c0990b0a14e42c4871f0a82150c206815d1b4222ca6cfc3370672298242dc85b1d1a367c88f46498dba1b4c36c86df0c924e1c7634ced809e33b2742c33706722942566c2c1299d216e42d93fd1d09298e566833b14c5367632a83ab0e1a1ca43958d9ca0431b3c3688d209fdf10e44354eb59276364e6c9939092d33ad44b44f5da0423fbc0c18f5c9f6319a485b4ec180f23ec275acec1031a060c75a42878f8a0a1a897cc410b1a312a814d0290b6a44ba2a6c54d09264f62808c079229a5594a754fdfa99a4ad2634c5b118d13bb68088eed030a3f7aab7c7010a2e419c36b86df1d6d55b637286e71861483e23a8439095e483c046556b8af61402ab4d13909fd3ade9bc8eb69ff701c47fd55679896315c4938c40a50f016c2429286873313a40208398aacb1c5c370942989c61384018437d86fa50a2482c905026d558e2318d1884c7080415882629d8b3b1472f526f892a10a2781c07b1e0527ee03889fa98d311d4073926f18d1445e0e98cfca21b02ec06784c6a163445c85886692219550eaa1918ca04b558c81285ad2261558e2d79130aac315c42b68a88aabf136c28a46578cae43ca890d1210ade15b4550555d86762b92aabc1d7028506c6aab81b0aab706c40dc85792835556667e810f018e15dc68d93f2a34b469470855579d4e487aaaac07305564a223f2c0f5098d106620c87e528c13cee2b6838f1e76331292bc1d5092648040169256918b11b44628466aaa7554c60b86891661554e343868516194b7e96f8b310cfa315aaa8c4951a65553e0f0852123995536372867f28ed42be37290aea2931f3c41083310d92452297ec52b25f9552e25386bc97bf15945ef55498a3e378a6dfc0151b7d551e328909aa977178c7ed4f118b3e52ea6ebcdd7029e3c426e4c14d1b91551609f8112aa87503483351cb8ade059c26691caaa7f54fc3d151cba3964982635c04f0c2231aaaa0c0710a7e11fc418553fa4b63842a9cd16d2a7149ce2409272aa7b134c6d4553b8c5632faa9cc4d322e236a2a9bd0c913312e4e5c9856b14ed54d634d94e09f133ce44d68f88aa37136ca8d4bf78a4e2fda033c0db00cd546ea8d8552aa67186c1fe8616aa6319fc33b8a42aa37136ca8d8da6a9d31b4c28b50c9a84e166486454cf8da61b6436f8fa6a9933e642ac410f821e05f2711c1bd1c4546fe34291be9937158464d48e38de2238aa19c1bd28654ae601c92b89a37108c68d42878cfa0a1a758c1bf1d6102d603980b48b3715cc2cd530780564c1a20cc47d083152b621994c8a3331cfc8cc549588ee533aa33c68f239d190e37e8642a73f16049cf5425a4a25092a2fc0d729594f3637e9494a7270524a33537d8306517a68fc5751a3d3ffe0d48ffea6ef0684a744e4f89a6393a90fc1d1243d18fe90081031e8e1c9c20a8079026e35840dc82bb0c7d1176077845c9f9300a47e44f639ec619826e2c7011b89324e07c8c929ff7120c7fd430580ae0c128bac67922e94ca63449376a60f005c9e652bf8d064df270fc1491c3d24fe38b893e917715f445d4d478ad2351a8eec5a72725432e33c90caa20b17ac99451038ac24afa174c2e9260d3a0e1b7837909fd3a060758d189cef0fec6444e7380964772711c0d91c4538460e18e10932309e44c84c75891231d2161c2c31a5939663688e5887d339cc1f483ef07d60f9c73b4e739d0639cc1fa83f11d0139ce88183f71ce53a0e7419104aa231cf4a8854b7858a091a7bdc569071e147c7bd44c98a5a13248f745b78b6e150424f840d296d3b862b48ee0aa5f1f2417f445988b2332aa96c2091b1154ae2c68736aa5304c428d45578ca6155aa93c6932101538634094e0a6df1bc480dc69b2026406a6aac6e71aa93cd639f857f1e6a19ca936c56502ce4dba911d2230e0d47262bf91c8a15b1bf41ec90aca37f15b493646bb8e6a46fc35d4d5f8dce357aa92c3d90dfa134c2885523822e35b28ccc57f2331548634d85db1fb54d2e19d868310dd4b2616e92c8a2374d2c6d44e839d06446aa8fc6970d363162a01c6fd0a2d4076190814291c7178c47145a38b46500a3e1c33b010e15c43e1828e9c5f0b4c7174f8b8dca1b9c5ec4eaf8cfe1a5c80e893a916f) (q (ReplayFast.packedGroup 6 0x459e33f92c8a2cb41649d7495b969a15845a7494590f621e47c58945107a256c5ea9459178d451e5a68665169544ee2b7856517a924c64a28f8b1426286450f8a1112b624c289cc6e525cd3ab6756814f1b6d443e42088352589439e1c19232a1b7134c78f50d98dbe36a285aca9313ae14b454650ab94ca15ac5a8505994ca15945a74bcd8cfe19dc5f549458d0225145e64ef7837201248ad4ef39dee416421c84331de5416686c84411de93bde77b90e7087a436a254c4a9036d232e74890591f6a232c813500f9b16506c0da48ad915a403a4bfd3f10e8124f606080cd019e074c0e6893d12fe11847de509d83a64cf2843d4fd05f141ae0fc80d2a08303b40504013802655a2781c0131e053b060098ec0a07f004cab750118026404280dc0132ac9402600994289d6f004c75b4e73802639ca79ac0131e693fde00994ec9f93004c7fb4f7b8026538a7bac01329393dce00994ee9d47004c7514989802626227a5c013215525fe009897e9bbf004c6ef4f1f80264e8a789c01329f5244e00989129b0f004c6c34ef180263dca775c01327413b8e00991f49d8f004c8d94ec5802651ca75ac0132575399e009903e9cc7004ca004d438026350a72fc0131cc53976009945a8937004c24d4e59802650b2724c01327ed38860098eea9c27004c7714de7802642726d0c01327fd360600993809ad3004c9ef4d6380264fca6b0c0132705353600993a69a77004c9f44d1d80264fba0f7c01303dd246e009891a9947004c6b148fb802623ea495c013125509960098264992f004c7e44c618026492a5e4c01323f527360098d60938f004c68e40ad802602b24dec013192d267e0098ca28657004c19540b3802602ca4cbc01322c92656009916681a7004c069498d8026451a018c0130061261e009913892fb48a44274965897e0ee448ecbd30d4e24745f449318cca24c24adc5610ada2f224a2c6850cf22f4249ec013019e52a44bf4939813215dc43c8d3b1086360c26586c50706154c2fe8cf10842086c3f282a6926321bc94688450d821bbc6628b4a8ccb1c7c1c7890d0d821b0c3328e66924b1a3c6c849218ada0e3c7bd86c10d8619942ea491d894e443a486d1bf1a99151e04c93b7036e10342a348d98ac241aa460c167193635a49304287850e428a45ec8450d8a17f20b4c04102d122e634780990549191e3a8867f0c8e1ae2425c56121850a1e143884a916b104c75a416b894e2f5a0b4c16902d61d2a458c4a7071e532a399c65f0c2d1a9e5ee838d17d91a662ba948e8b734da4a7044a9a85e06e2102c3a10ea9032e009812727e9004e00983290502004a063c22d0d1a1a6205cc68b0d490176395835e8087162445c40218e7e4a52009c01312c9007e33088a4803b16248cc40138042007402180c70172017400f8013040a2364065899f0aea15e44c681fb025e14846f040cb803a032c06385390b4a485a102c205003a010c399852d1fb9069e3408e5c80c3549c17c40218042069c0304415825634dc36f8df0861b04ac69b86df09f5069e7a190410cb10186010801d019602e4030840708120e9c2624021818e008400e80b903f6069a064c33924d9008e19c91ca8043069c0ef801d008624c401088bd004616242c684a91162230426d830c80471bac2dc402192620074021852d1fba008400e8043126214b40d381df2a12220441d89c312fa21e43e789390b1212a44908da700460b740ae871f0661008600e8043126214b40d381df082a018402e80130042159c06486eb2a1216e444085890b1a20ec2de84a9124a136c6d3851b19ea1b4c17b82f906a61cbc48e868f0d4d12a62c483231b01101608a94788193007402185671262069c0ef86ef004616e202fc4a90e95008e00e80430b1a162406480c705fa0d04498852d034e018402f92050d26008c49e8da71e2633d486e8945047631847248e3a8047007402189310a5a163489d88770f8e162406480c705fa0d0437781a705ba0c040118ec519ea3c4c6d388b4804724c400e80430a5a44ec43b87c70dde256c9028693034e162420a83530e5e19d497a8337003a1054030805f0046004c78990dd121a3f1c78d8659080924c60d381df003a010c030805d11b226342908567130e0c8c49886f31b5e16242c6899f09b6146c37e8db9138d261e0d3841500be01744ca89871261265620a80c9018e02e402f82fd068241b472f824d049e412c96790b4919700dc6f348b580c2017c10989970dfa4512311c2dd04720bfa186c06100ba146c37e88b50426232a0d3c01d00ba485c2c48ef10dfa0c3447088d9117a232c0d38622861b007490b8589061a236445e81a71fb90c3600e8043061a14b4290898c861b265418648d1a0120be200ec01d06462342496c2f3053a4d5200ec01d12623d7c49649a98dda3fb24c3ce591352501a4bbc6ed24890076102801d0e673c7c46c4541825e0be200ed2170b121cfc030805d137a007470990670b32261c4cf898d0de613346d088bb275225dc399889b1042150420989cc9b43018402f86930d3643744e349878a4e421c6d089869c2700744de88d10e7e15ec2eb8ccd00ba10044b882f31c42055c0a68e00803b485c4688415017207dc2e285c122e6007403084090806183420a805d003e004c010812f278a1a3c35382f90dbe53a24ded21711a2) (ReplayFast.packedGroup 6 0x550a6bbd1c727a1326e2b68a9c992f159c2b48bfa9477471c9f14a2d9476147c516437b86f650325f5c39d1ad12f9e017801b04652f8e2b88bf897c3134c28d4bdf9c36124c5ea4bdb8ada309a5ecc4d3199a25c48b78ec282e707b42bc81731231168e26d85a297af0b8c9574bd589aa15d47c74bcd8dc21c9c27d4ba9881e50925c7c01b192d2e2e36d85ef09f62ce60968b38971315842b38ba8970f032c0dc4b859e1a51645514b838db618ec28d4b538dd6157c2c691bc96a3040c0be4b4f864652425a6d4bd29fa04fc81f4b4b8b3247aa3e1c6890f852ce6092803095f315bc2b08ab0952315a42b38bf8951f1a041414a8da0123baa544c33f01a52996a52856f157128667a592f292cb137478f495b820604ba4a9ce9121263e144a490d082d705ac5e349398a4e2a22498c69729c1112625384488bef149ca91411b828a046a2d4c339289216340b39149113500f64cc953d022a00f22c9c4d30af6446c4cc4199867636b201ec199007a067229ec5992abd14ee2be85d68a3b0cdc6d6451389b6369c9f38ce10a32144c1ee8d9a84ab02642c281b48023004412a8bed16ae2e3c372867f0a7a2a4c19c894517ca15d41c688890ad617dc5f4438da27e1f348ec858924c2057470d4255926214f42c9825500220e3433f853b0a3a1c5c26a8575136e272409283832992103497b890908aa348c866451d8cfe14ec37785a90e7e24e428e494582ce159474b49398af638b42c485d10b9a1d24a9c451d8af6140428e88d08a771bbc3828fdd1f824a3443c85890f9e14ec930438d871a1e0a2d4ce2d11da16a45ef94a0926314f42c9825500222d4c33f89f5126214b45a8857b0e7e54dc82c88ec926319fc3758a6522ca1c2c94687170aea21e42b890ab1a4648a45a5868f159e2d5412e80b08a7714ec0ae8e1b17c517de39f953684ab14f412a83390bee1e0a12ac25523fa21dc89f86ef228d1a9e39f92e88a7b475c008451d8436439a1c6c69717d5095600891d704a9080e349864480233e2c008838d04062f745f68b57171e19fc28e8a930ade40dc34b8bf28a3b2f74379853d0fae15e428e453d914624c228ec6f324c2057428e8567284e2fa228ec67f283e4a7a101c53d071a00447c589390dd6254c28e8bd9169a19fc35387d71146080a353ca891c0e1a9cab0856b178e2f5c39f8bdb28ce0974a5946a7a06e1a5c5ed451d802214f41c6893912a61bac7c586a70a3a1bac33f89450fae228c3908da30ade2a424a2c51f24c205744a2856f11d92516a138a8c8a3b251428e46a7871a1a9c44d913a92a72e244a2c573284e166467b951b1a060ddc28c49398dd61c2c43c8877227e1a9c101870b10ee44fc43c86eb0cfe368c6778a908d4f2f645478bcd19dd14f600889390a79191e6bb87d08a7b14f4008838d0e1621dc89f88790f9e15e4323926123b20574a0f46479ebe2d521c6c38d0c8e2e3c19c8a928c8f0e3432383391512254c353464797162e1453a89450cca0cec3858b8315c221fc3478b8d0bf31a5c323438d802217e45c7838d127328ac441c59923310e3619b8aff16ae1bcc5f68bdd071a2d5c3798bed12ca1a3c5f986971b46191c44f438d8e3e1c7439f9467071a2fcc6c1884b9136368a2fcc0110a7a17e442588831f822f6a441cfdd0b121c7438588790e3e360c19b87171f824a9c57e8f1b0d1e1cfc49c8be690973f045f5453d970a212c29e45939ebe2e3229ecfc117190046008853d171e2a4c19c91b28a7b14f400888d91f16164c4ad888314322be45ea916715112be629388d90cfe22243e69261142a059c7184a1997b2149c50c4883802214f4441859292b72e2c33f88ec8b2723642c986ef12b64a3438588790f9e498433f90d492b74aa45c5453d802214f44a283391512254e2938e30928b2e14425c52713fd14f6008853d06721a9e90285f78d2e2a4229ec01104aa1bbc3828879101e2e1453a8b87193627fa12acb3906722992008cf8b002209545ee8bed16ae2e3c5f286f30cfe0b74266856111121d1c2ee8bf284ab00442fc8f8b0b261bbc38286a710961bbc38288790f9e3e2c930825517aa3c5429d90c284ab0b74377870510ee44fc7c58f1504aa1c1443c880f1302158429e85f711d9212e5c2884b170d1a9e43c8821101e2f645f08561099a378c4c092f5128a04541c1854715f1164e7c58b5312b6430a2a1c1f7134e3cd48cc40118e3e00445ee8bed16ae2e3c5f286f3066e0b742668aff12a6226c44e880f10421a9c3e483010b26150c1c684f10292287a4a9c6f31263368c5f946a797ba13345f6871f0e3a203c4108d831bc60e0c35381150a8d220e5a6852713e9004600885f9a70a164e8cc8a2a860b00747164011a3fa21dc89f91cb10f22d3c3779147002209566d18be280231bbc8fe8877227e0044101cda317b500467c591fd10f221dc37787c705ba0bfc4418305066e203c38f871d1b0646fc07f84cd1bc60e0c1c9838710e2080c08a85dd0bf2004443c88210a8e2bf2008c6ef23fa21dc3e3887f0f6a24c44a98147026a3c5412a86230022164c16a92888a8f16142a351479b462e325a7c821101e1c7c38e8b4d16722d3c8a38d83066e13346f1858507062b3c08a8546a3971bac89dcda317d5435686a8be091b3236489d8a88a3673e2c5ee8bed16ae2e3c5f28a9311b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158461c55838cf62b8aac0d42300c20edc69d557f9872159455c4e65817a09c2725ce651cda19a4725557d8ada2c12abdc0e300d555e611689431da60bd41cf83af1ac555be1128ec6aadb08947ba5569876226aa7e4cfc9128608b4a42896128460edc6b14ca3a3d6265c65155658d16418c6fe5561928608b49de89610dba0b94aafc8fb269155761c788b4aa871a3c2fc553793be14a44eb5527845a0eaca42539fa73e0bdaa91c5e91e9d54262bd8f42a9f7492c17a54ef8dfa53b61ee93baa9d3250c1168ed31b420bd41b794a0a9c7197c87942e185c23aec1d28da0a3e71a4c8f9864ca9974b1411292aea99304a40918d429c4333c471088b299db4f940958ced05c152f6a6782a0a9672ff42b48c2aa7bf4f7c5614d779aee04baa52cbbd121a2e62a50c6d3132543d635490f4a93b1a54a704d5b8da6264c1e98d628fdb250c34686170dba356a3d4c7a90fd939267b58e9102a2409a6add36d1c91326e6ad8eb91935521e85c8aee99373bac7a24a9799362a5aa42c9071ee64d2436e924c9fef250c346943b247218741db8ff69967035c65943b38dbe0eca74bc5e91d2d4b9e381801097071b3c5c149218a3e24824c8c0d71321079e07381e69a17037c6854ca3a3d6328a6b0cd6109b33aec26c46ab8ca21aaa919cebb25cd42ae85592329d97194476551c98e7e4722186cebb0619408632a90209a3715dc68d5307805a4c1aa0cc727283147ae2f591eaa8e71b8cab645b78abe16da2dfc56b0b7d4b9635192e4a8b71264356545985c652f280fc677203d32ce01f8cb2a87f0714a43477982aa1de265dc1c119750e2e342838a9f3715dc7cd41e78382079aa17c67f29093f264a18fc89ee7250c7b94da19b424b12a16c67f0cee2deaa14c33b162d507e0268ca094f329e419c955c94f329e419b8a54a803500419d83371505293619c8a4ca8032bbc19c8a5ea597212436192ca9ac33aec6b053df953e243455553698dfa1b749ef8d629b4b1d5c3264b738dbe0bbc5b94bdf99ee44249b44bd597aa10a40678da517bd4ffe50093f7809a0f029fad1fd0bf221fa8b1d24d22c54fce37e83d927e3134c9dd53ef9ba236a29f4c4d31332393c0928f1ea7c73aec20ac415259e34da7dac1471f694f7e1ee864ca7bb1c5c95b84db1e3d4f4e615856b15554f2e2af856b15614e7e36f8b73a73e0eca5b3cb670ace2dca990cb250ace2c4a952d2a526414e9e2b9857d180d0ece1728b390766358a446cff31ed6409c4468e90973b2e742af8b9e984f20fc6135321a64230aa98fd31f156a158c54f531f8aca15c4603529da63e4a742b88c0e9ba30eb41ce8b39130e3742280c4f9274e14029e2c3d90dfa134ca8b8d2aa74f135c59c53a383ee15fc9aa81030369151e1c18546a7434f4c6d14aeba74229fc19d8aeaa7430cdc19c8a5aa2af455c37053858342173a9c1c229210d05ce05d8172a6b73b2c9ad86aaa5e7338497953818b12461226cc12b082a37c411884d8a6d31664964514f852e453a690c3ab09fa34842f58b3896bb15ec5ae536589a61bf41ec89932a2e0bda0acc1590b12132c098933d8dfa234a908c23126c90f5632483d51ac54816908857124092d9626d8599230927de5b2851f0a5a27da7dbc56517e92aa655485670ade2aea554cc290ad62aa264dc55f15312a065408fb719354c369868aab0ada2a7a986c56f0ae22ff2954c6ab1d960b1c3ab528f96be15c45374fb9a6662ac26f7c339128936ee0f085bc91bf237c6f78dbb1f712dd69548b7496cb27e42938b6497b713349474a9195222f6c6054be3a212370c2034b7597c62a9a540cfb7155129765408a5d06722bb2540c33b066e2a025b4cb750a3e2da2516cf8d14591506017802d003608cc2a052f789b6369c2a98d0325e7442428c41d3a22e074c6d282f6a5d3160c5ae52e782560b8417b92cf875a0e746b14b5d8dfa0f64269951712e12d665ac8b5d0ada2d925acc5690ace2d62964c5a309b64f2c98652c7805a13749dd49938dbe264a962c2f505f6049c6b152bb81960be2957c0cb1ac60bda8eec1ed06ba076c0eb851894db29b42b5857116b929a68ee8b650ad629a2954c56f0ada2a6a953c2f5254e0bda552c52715494a9ea7392b2a10f0b948434a6d94ce15a4536529da63e2af294ad29516b215c453452958ade15b45334ecb8dfa3b2a532d4a514ca309a936c5990b253e2e7c582a089b308a44c3430d8b0604aca11830d09f613644cb4af397aa26da33ec67d15e619ec57e467d8cfa1a245e8524b874a0b9459c52338b3e164a891c0ef2245485ea12835c96b715c42b28b5aa4232ac42b18a9aa40b159460151fb8dd61cd28fac68b239d47762b792109ad30e946b44b1ba3ba4b1c2b08b1aa3d70e8ca5551cb854a0a840768ff884874a0412151bda7a204ba8d9c047009606e28b3c4df1fb945964c384f89cb324fc2f68e58a2931a3469151478cee1a0c5994c97992e30342b68c28933f0d6c2e8899f0bad166e67b859b085144ee34693dca237359c90181251e193bae2f58eeaa1ab02f468c424384860ae415050cd85723372861c0bd01a213127fbcb391fed30162b28571180942ae2698f1097532ea409b505983b64e227eec701287d3e3e5288689150d3e2e89182a29e6b1c042698bcc9e1b265c2f58d809dd717b459c4e978bd6) (q (ReplayFast.packedGroup 6 0x84c4fa4fb18096082c3708e730bd608ca13ed02f1db609f48304e4b9f62093c7254fb1a1323ec485e43c3a1660f0c5c050d9949628745188a430dd6385285fc329231542cea0092f49edb3db41ab5095a7360efa841c74524120d62835c7452412104281fc3bb097e40661b78052a02b00b400d812e99a74d243468cd31a453fc639f85d70ba22514a54848d1efe0d727d2c11505de455a669d44b0092118cab1946919a602f4a5e43898efe420c4eb89db071227627a8c0bd1ea13db60ad910d2416131a7a8c0cd03f53c4615d94a906813a2624587e49b27364c8514e6d869244f2728c0df03d135d6a1283589ae7013402782fa912b3a2472886691d29192e44a864a903b1cfc1a7881d1aab12342e84ce7864615ec39f8661076218346918137068a48340ad84c30bad2f5e191818697a3547ca6f494581ea339a475c691260611a2470d135216619a489448c1a1de39ac1f990de915f1a5c45b47f1a266434435a912c8f17116c652463b81a202fc8d588ea8bdf39ac87783ed21c916ee36e85ef0be2164659c82f6899f097458c42838ade158455b415b81a24ab2021c15b1b2e010c1918283099e1cfc2bd8b5d0b263d0c62c85890b21133e6cb8acb0506327c60e8571289e010c1918b81149631440f084cf02621bcc2dd8c592a3e08eca708a2910ce1b1c3e483028b77327c60e84a713a24f14457952527e60e0c62b8589120e16ec10d9455106d133e64f8c1d18a2129ca2784d317021bcc0c48c592a3e28a48e085db1fe2309c62b42839b2e010c1918b810506314431d84cf06463384a138c47159630dc3738b8111823d646f78bc48c77365c0218323050631445c084cf186e1b9c56583d90dfa230428c94030a7a3d642c484cb188e03245e242839b2e292c5658c370ade010c19183e30a420a0c5258acb186e045c5c08c592a3e1aa411d90951eda53f412240439b2e2b2c4e8804309a6327c60e85710f1651d4a3c944d05c6086c88d812518ae18eca9e83831ba2467411294008c7730745658a4b13a231440f084a70c760f648c28f1f28061c5c6468d728f17010c64f8d97159627443c5857b1c9e54f48708f431ab63744348822505e91e2e02193651b2e327c60e8acb149631440f084a70c77547c354901921e246ac07984c48087365c52589d1008618eca3c944d05c61c04a7e8f4b0f0e0c7c5eb8f1129720b142ce906b11c118ee021873f0c761e1c173814303e2075c1ad478785ea0bdc02591888c77365c31d8a4b0f0e547c3548fa5029e39b23c3c3d90dfa264c28b82f505ee137c959463b9b2e292c5658c37022e27447a894fd0fe20f6437e935b2a2e264c9538f4b04560bd2021cd9714962b2c61b811713a231442908d751ea253f4021944d05c61c048c48eb7207e1fc42dfc63b063d010e6cb8a4b159630dc08b8c510a423d44a7e81e1202a15bc3a487f107b21bf49ad8c571eb2010a2c8d36f18ad133e6dc8c588507187c1ec88c118ae3d645e2878b166e0c8c5c081e1022e1b9c4e783390b7e1e1c141903708d612b4267834706a21a8435a8591250e42fa460d38326b5010e5258acb03c230dc08b8bc506721e1c021846a85070ce44a28283188e519c60e48af8756194490888af24861cb417994b290730ce446047f38cb243e23f8d51f21e91e1e2b783391aa9056e0ad8d9713a2292c5658bf30a4a14ac61b8c51269e1cfc4cc90ab024a05e43c3832305de4384034872527d2197c354951f1d291e1e9a78c4713a21e1c7f4816717891e1e4cc953d0cc21844a7d43f99de62f420adcd9714962b2c5f990d9064601a47488bf3149619840ad8c3707f23144870860d2a790fe6034856b095607842de88390f0e1fcc97e83f9022a0e0c695415b80d21fc460e868b02b6314439f90eca1c315ec39f8e0321c2348a876c6a5239e43865e290e10b291fc62b784a50fe143668798d7521da4e142bd8d230cc2183c30690d905e94e168768acb149630dc08b8f51270a51640818fe5178a059ca138c46a70b43b49c28b80a1db2fcc5658a4b18a212ac0f090ed269640529c2cbf30cc20f0e5658c370ade292c08b86e7117a4c8ca008bc5078625141c48c47274e307438b868b1a454d2e8d590389abf39d485d48bd9da608b4a0f82fa8f1719fc373833b043e4d2c45e8d5e82b712ac0f08069022e50843c5815aa27b0d7c89e835a9453542ca7047f18712045c1fc87f109e52366514852f11b13ede6a18d1d12813d164198706970b2e147a24aaf8ad2158c2b88aae970b3ae41d885810d16508c86780470026514404d80bf01de48b48e14a958e3e2e147db8a94a6e729542b88b00a69f2664a9e8cf7284e1664a8e8dc327093e9e7d385710ac6295a7d3ca530aca2c0a5c8cb910ae2158c53d4b919722159453b4e63972a15c453f4af9908648a449d937327212a9e57c8c210aca2a9a54cc5650ac62a625add1a91bbe398a535d3d911720adc7d349018e362404950840d269d299e5ad8a670ac629aaac2cad30ace2b5a9e9d3d30ace15bc55e54b38452004a1c2d4b30ada159c607405f870a017aa4cc843101e17ec36284f0a493129c34094e11dc23bf435e9499055e070492445479bc6260408a8546854b01ec03b82a4a6b719449ad52f78ae6166497b4b858cf62e12979d42719ee16649794c278aea3d0a41fcc27107e) (ReplayFast.packedGroup 6 0xbb45eb832900261c9c7a7865e90b7104c972465d8652198229bc4fd179a013c29b461d877224722e0c65f03cf401c4b28030823f3d2409d8d85031a00ec08f87770ef6494c3d193cf1bfe079c6fd42cb8652197a0a3c2cb028e05447c0824f1f050b2e1658f2f049e3caa165cdd30296093c785427593be27945a989dc819313f462e80528143197425f885b25ce2d5c5f4909117e1007e00f861d014202e464d9087026e505474340a18c3a028400f83230652032417c8999210e0b9c36c86dd0da6334c94588f51c1a18cc0f881f917ae52242ce80d304de09d44528953058e2dcc9e08a2281930bbc30e80a1003e1cfc5eb8329064603240fc87491ffe3a5c89d86190c2e3954a2b8725223e0e949f48589281a1aa4029876f2102288a064c01f0c3a0284177873f17ae0d7498e8e970c32185ca2b872509a64fa47b340a18c3a007c39f8bd706520c8c32f86fd0bd2339c84380c905f21b6417389930c6218dc1ef80a1068a07e40f8863301a6522416585c11f8e09ba050c01f05f20b9c36c90870c3a1cfc194832306ba489ca4485890b3e0d0405e82c119a6028498c8ff10aba38cc4f48e2d144527a65b983111b6e3ab402183f713fa1bcc45740c9803e0c8c30e8ce7210e0ca432f85e90dfa0bbca2b861b26a64bcc33a87250e5a1b848de826f1fe2132c02281df03f21d2472a8d6f0b12140c1f489e901923ab49e08afe819338c45098a1513fe1b9c06449e99daa2bdc57a8ae113d247345284ce799ce54f230ec01f065219840bf873f0c3a454435283231b0e266484380111cf611942308e8c9b0f007c194866102fe1cfc30e91510646361c8438e4f195a39ee008826f04ea2dcc4a94e4f8cc2383639f8eee9b0f0bbc352873f17ae0ca419189070b26393ca9e90db0b3a0e8422d83e1208d18761948661003e0c8c6c3899905f20ee417380110c3a07e43198f328c3b26641dc873f06ba489c30e948929e639ec2cf8f7e9b0f0ca4330801f0e7e0c8c6c39087077238340fc874900223cce72a8e8da1da39ee73d83f507e23a3273dce7b07ee444272ac7bb29e2130a706c6611ddd361e17783290cc205fc00f8bd70646241c727953d21b644ca5b9d3c1163214944f94a0387ea01a47068e311472059c5074311a782148c29788ed066e280a00fcbd706520c4400f8c9b1456421c3c687338d1655941d183b51ac600c417c81011d2e401c399497f8db61b7436785eb1d2e0be44bf9516819f033c3a0401f86222f5c1948323003e0be41728b73145619844a9401f86520c8c330801f1456421c4a9401f8652007c330872305de0c445eb832309a6241c09690db1b0e0e84452824701a20044852844b221a45bc7cd814322ee14626c3c01f09a61cac27c4be1805a0efa00fc3290646415c1778bd706520c8c483812d17c20d147a8801e97c304b448384d305de2f5c194835d0cc205fc78f8f66959f361cac044fb8da64da41ee8e5517c10c4618882f905ca0ca419184fb14562b3c1a99022959f0c8c194831105f213ec515861d05ca2b3c36989930dba0d7439486170cbe370631b8e32959f28ac1dc801120461ca4567461d8da61b6436f8f331c6513ee191831105f21b4c17386df136e13ec395861d06ba18cca4481cf2711187636986df244e4164a44401f803e091c09b90da8623473c191832920ae473c7d98f51068a0bbc5eb84d3120e04b46e08d43241604dc30e8f1f06221834452461da39e3ecc1a284d31ea20c8c6e0890717ae04b46a1920b026e13dc17783290c39482e27c872d0c353706096890705de2f5c19483231b82197412388a49b831bf486d87271b81473e1778bd706520c8c39487230e56187625f91cf1456515c831861d123b43b448e51cf89a6241c09684f91e3e197c8998d430c2d44ce32f8c8322653ece19483231f66415e5159087204709047194fb386ba0c8c7d9920d1ff13ece096890709a60d741778bd70652509478f865f1ecf22947b0c2c506213a86750955b06b924f60ed893c9d6316147b091429d17094474545c3894a3a2c7d990571ece00dc07c81190ef61e8c75882510b86408a8cec619251617b42f580caa30f284450f8a17265227a248ed2e71239455e24584c6923b12fc48e4be997a6129c5f44e018b0616141dc42419c863d4412049ad935a3802781c2191e06193289acf851d21339e1948ce692d325a412688dea267091445250efa51604b47bd4eef9c862292567c4bf21dd288e5f98aff17a62a4c16980870d2e3bba255cb57159e52c45aa44a58956129451150df98ae2b2c5e290df188d3e7e7928f9f06b10fb61f68e38a25b3bcc60e51299c820fe288ac6a910b643d63b790f8a1e34a5c9704cdd85763372877d06321db445474883f3225943861d28590959b461c1af8fff159a0a7a86fc6e51bdd42f67a88356a1671dbc89945919ac6164284cc661217541a627b83a125862ce270ac8c100212786720896293b7160423749d9a0ee053c7c849d7a5ce287a0d3c77f13ae27944ec84a5034d0fb683883ed20e927564f089e513aa276c3778e14a08f014c008503590b600427cbc3290e7a0d7a19ac329295e0cd2721c94923f20d72719ce431f2e38cc12790469c8741a4721903495f72b3c57f8afb04262b822a0c2ef009a15041df4a1b809a0efa502c5c9140927d650d8a1f13fe))) (q (ReplayFast.packedGroup 6 0x28ac4a942cb85de515ca9183a51cfa1aa459c8219056e0b6c05f83e100a61dbca6f4241849a0324034801306460b2c39682c7045a25120a3c37b0cfa051c57d82410c4224e2163c617213625fa126c0c900d2004c1a8834f17ae0ca4191810f05da0bcc118822904ea093474682c70bae173c4fa854b0b3a45f43b7888d1ede055474a42c780d2093474683230192043c1798d2b045a004c1a78329145623d2126c32300d20324087822d128a004a087c619248625fa064c06906520c8c08782f3058e0ee402784d3133212fc064801082232264292410f80d2004c1a8834f17ae0ca4191838905f21b4c17289930022390c25283b91ca626644db8049021e254c1268110894b00446ee8e8c871301a40098bd706520c8c16383b9190613dc59c836f208e0b2e40e84be858f01a4194832313ba01a40098329064603d491e81a793ae0042034cbd7065201a417685c082f31dfc53a8f8f15263a1497a409b8dfa1b8431593ba80d32f5c194865d01360be4172873300260d44191834f01360be41728e430dba1b4c5eb865d159e0d0c19489932862197c318936902f218340248ccb28961b4c4c982e505ce0b3499c910900d2173c979850b0a96069c163824d15162a1c53a8deb14a10b1e292824d92d236d20d3cde1034d01a636f8587145639bc03491871bc23384655855a80d301a42528ecc82f34d248208050813719745eb832905de05e48438733013509065f88b5717ca1bd411d885a81371974194801306a20bbc0bc945706460d3c8438e430686197c83193530bd2007c39689450bae28ac7378241057a32a4a2d80bb07d21d0404d42418dfa193428382410137026c8c3424180d2129487e4179aa46197a088c9ff0a5614bc55f409b9ee20934796401f8dfa46bca8b4013813605fc04d8013003e0bcc194832302220d4c0bc8229119a02e45158241276905e60888353068a026c009801f05e60bb410d8bd706520c8c0bc82071da2083c73a82c70482034437e80110c8626648a894e704923a6ca378047284e48b4234849f21fe288c5704179865204441a9809b0026007c17982ed064640ec008817905961a948a883891d1a192e027909487130d1422d90ff07ea421412790c6859746ac9a58e8d00a6013c64c836f234d05e61a28e708223026c009801f05e60bb45eb8329064604441188229119a02e413a8a2b02ef39d49da411f82f23e22088c329023e0d7439f809b0026007c17982ed04362f5c191903b145600447488f6b204e05444ea8183031a3fcc7838ce1008e4ed490382071cea05dc0f3811120cd047e04d8013003e0bcc10d832906460d1c90482cb0d4a454400894e7244e047a0bcc15102963c5a08fc57d1332175c2e8845b08c2167c2cc8179023e37841c442cb8652004c00f82f3207628ac1919209276a026e00f83230cba08c411682cb0136028e1a2813681371c8c1ae891d241a026a009c0a3068a04dc00f864b045208c44d88013014607c40fc82f313320bb45eb832304ea39d450289e915eb014c6428e8c940b281426186130916275c4f4464b803e0bcc0098999077226c419483230c96277674680108c97007c179801313320ee44d880a303f20d1419483230986122c008864b21fd26c60518345026e0b2e00f865d045208c41768bd705950dee5e3852717a5051e5f78b5517e6084c5c640a3803e051c11682ed00261cfc1ae8323241208c4051891d17ae08a413a89b113ba27a42e7837b00a52776009873f06ba0c8ca54834102b63df24ebc64b288126c65eb801f05da051c1188229045a028c48e82cb84ea0b2a310cdb31362237c6d88eab0c42021c5e745259c6214942978aac828f0c8c00f80130e7e0d7490482f313320ca41dc865d13ae051c7464389933227720a3c01f22460c8c19482f30026266439f835d241219744eb82ed04364bdc0a38ce1093e26641dc8389113238c4511c5250a5e30dca178c3087133dac8138e9102a20e220a3d4a91332275c0a394f313aa130c0778a2309be48fc0894ae1a1b242c41fa8894944705e451141479e92051c4d64a2391be3bb41278db493af275c9738f4917ba045c54949dd93aa55d47a4411f823e38c444ccf5d07ea36d208fc52f0a4a051c6da8aac8027007c1768bd706520c8c009811f14561e345118f51235622647688ae1046208a413a89dd13d12b86515813a94470ca408f8a2b0026007c1798323027608c411684bf11ea277681f90ec91eb39248c34537845209d62f481e6827712fc30e411f8026007c1798323023e3d448d588991da204ec47a89e91a560e94852413b803e047c1a284d305e60bb437e81372a4614da08fc01f05e6047c1ae872b12e1047e1948013003e23d411682ed0462028c48e9523064639d426989dd0c1627a45eb83a5132e03dc3708613097e139417983471c06014c287850904ea3d2409d8d85023e06340aa89ffaa6e27924f4c6a90ede434c74a824f212d277600f82f31a5509d67a4813b1b0a047c0c68147094a09d248ec723242d23d6009801f05e60ca419188f5123a08ac6958383077a0dbc25f89b700a61dbc9738bed17ca2fcc45a8bd2923b4e7469548f589a6007c17982ed0dfa14da2e0c65d046208a430385c08027007c1768bd70652197411882290c0e004c515878d0b81004e00f865d04621844303822905e6) (q (ReplayFast.packedGroup 6 0x2f9a0d8c65f097e02844cb83a52229028673a939d0141069e1718b4c82ef35cc729409b8e923192021ca150b1a285a009c323001f004c021809b02ee07dc007406383ee05b402886a702c632bc63e4051837a06fc0af92350ee1003e0b687270e2e1b3439186d70bae174402884bb0966167c482813700c62f2495e8343001e058c3348c7d037a16520bbc04300260ca409dd1d714561e3204dc04300260c8c09b920d02b6026c26191c881371c5c09b834302c60d140b6815b195e31f40dd81c10f1d010e009804301361a940bb873f03ee16142eb85d10482167c09d41778086004c04d86a50e7e1a9c49e873f03ee16142eb85d108c204ee2cc93a323fe3ef204dc04300262f5c19483230136373c1a9835102760ec41d183b51456358c0d382f90452184413a8176834f2f5c04d804306460ca40098dcf06a604ec1d88a2b06a20d1c1798e6f21820944828413b8d161614ab282ed05e608c411481b304ea3384126409b8086004c2c283290646198404d834f06a2332c78d801124c61f9474684651a1204ac0939019077d026e04d83290086004c33091d714564344748813b1d62192c7c2413b8cc23a441798f8481370ca402180130cc20c8c96e8a2b1d22434404d82f30276004474689d708c2122c81c8d0882770bcc758858522c20d4c8d982492815026e33091348087004c021834f06a2069c1948bd7002604ec021809b04de12fc1a7832323ae46dc51581b10462184457a822d11e906c617c86d31326394c02494471d4e06c48ff81d5291109be25f81210256049c17794531456259432f8af50d5242ca04dc3290026010c09d826f128a472404d426f845a4d143f6409b86460ca45eb801300860d3c09d809b097e1364515818104de1cb40dc81b322b633848d98de10b86461a137c26f0dba0bb430d426f85f24db4114914f04ea06c4126c65f1d2e185204dc121024e0bcc1778f731ef6350c32f9063283a026c13a872d22b608640da863719c2153c28c413b80860d3c009813b1c020ee4665812b1ded07ae00b94d68277004c021813b069e0d440d3c57f02d7175c2e880f5091a130a09dc01325ba0ca4191811194560326330813a8087004c1918043019204448ea86a7278e4d5c8fc860d0c262292088c0c90086004c5eb83290646044417682310452184430581e71cea475c51593b482230324021801317ae0ca41918d61236e28ac08882f90da6264c1b78e5300923a843199489281a0ca400980431ac20c8c5eb80c91456044417c91b70da6264c72980491d4218cca44858906a607b425f913b26ae09bc76a818107be16942bc872f0c1a05ac2558f1515fd05ae2e18f6b1f6a3a42088cd6126ae46dc09382ef1a8628641228e328193010c0098323022205ac0fb857f0e7e1a9c0d98fc7213a069c06491c8834f0be43698bdf238905ae0888013008613645eb8329145612fc0b582ed046208a411682750cbe3a3447a834521fd05ae021801309b20ca4515811106464a2c17c865f0da637044c941118026010c26c8bd706520c8c090812705e60bbc7bd8d431ee6186c32f872d04ea3c7c9ee84cb02d6472400986a703ee0bbc09081270652197c9ee811082d7197c51584bf02d607b40f986330352370432f86fd07d214647818589041e3b5457f8fd915f905ae60f84bf14561ca432f811506ba489498e82190c6e0fa48c388ad1ee23a2c0b5875317d104460908127201d03261798e5b26a9010e00983290646475c02191c91456197430e404380260c8c25f81f70afe1cfc35385d103b612347bf401380260d0c09b804280d319840bf4051a3624eec01693508087004c1a78bd706520c8c03480c9008604440f580512386328c34580b9076a4e0c51582e7199609d416382f3045a0e2402984a51119014600980c900860444034834306a20d3c194853b034e1a3c6528050834f010c06481a705e6013c81d9094834f004c1a783510192010c088853b00d22f5c19181a705f20c8c19482e5019240ec034837a83d7115422941a785de01342a089070742436c9318e7d07c2014c3b7817d8d52537a088c45b08b1010e064806900260d445eb8043194647ac05c91f51bfa52ac26f92970d9e17a474b935108d2333c646905480870324034801306a20ca402191510d1e3294515834321fd010e03483290646277402194e700260c8c07a824d0026032402182f317ce539c191929700d20d0c1a78329034e122c8d380111a5610c402885a70a7a05f40888f6b1bc23c1c0f5902680a328ac87f4043819201a40098351069e2f5c1948323008634ac17c90870022390c746824100a1093699681428483118422f8cca80a334ac02895590222424a021c06906520c8c4ee801300d20324120848b01ea0d441948323049a1cbc33a844f0fca433416d8cf72a7a033415b82bd29d6004484982b90086280c44a42b98a462364188424d8916004c07a94c084830ca419181a682f3258411686dd1dcd051e15c8d04819301a4009834f17ae0ca419180c9049a090416582ed05e64a5c3a28231045208b43098275199615741c4805313ea12940bc888d1332173c2b99137028d1296670854b0a3105e60bc90b51b6a36cc0ab8f3887130dbc93183e08597090412680c900d2004c1a8834f17ae0ca419182c70e5a182434685d705960be456782e506f7) (ReplayFast.packedGroup 6 0x51e00980a10e7e39b400982fb260a0bd417293390da61b7c0a3926301021b74050873f1e7a0d6c3a48cf501e2145ca1382db02ee0af4a9e91b1237a006c1f08645017225141888275068f4efc896431180260bd405082fb0e7e0d6c67a94270da61b7c3a48517236202040bb953d034e09d6825942b118505ae2bd816a834f11a498c801301423cf498683c307f10286009830f0141033e37c88e88143004c14080cf28ea0d5c116822501421a3c38082e3289a51e4009827519320c447a581a70f0e0842188c07706224b0a0d3c7010596069a13ac0cf28ea0d5c1168661044a0284347870105c651e400984d30b0225040929069288a16ec1a38f272696276c13a9297281e42ea1abc0cf289a51e4a3a80a100261c04171835704de1e1c74b91bc86af134c092820b1f623ae4119431180fa02dc06294c108d109be17192a6849b367ca7f8a848483392c46140cf849a09bc00983570622033c12082fa819f197c0098d5f019d0c4605083570622093400983df07ba0e8417d82f705ce05dc4cb866100220e24746431180f601dc0408d4906210e86126835704de028400983a100960bc429b80c98cc203221d0c3df00260e841c4d0391ed90d5e126826f0142004c74483b506ae0bec17b929705ce05dc2348377132e0e221abc0a104de093474483b506ae366c067929700960e8c23443b5802a01dc03e808108d2250c5d643a386de2eb41f0822d24c5033e00982f50dbe1b4c0674357849a09bc05080130dfa0f7c3f283a1252e012c1788357045a326474f435785e21bf41ab43a180260bd40bb9565071319844ee4357a54e0bc44ca8fb10dc2040474b424d84de0e241ab824c8713005401480b7018a02044a194dd0cc20efc81a435784de004c1c482f705ea012ca7e835687131bf44c9437ba1be2e021abc6fd1e96545a137c0a100261604137831106ae197c6cd838906f60bdc0bb8f3e86f70d5c6cd8581025a0494651837b07c2365466780bf044a2314394863a86f716041d08be707b60dec67f809329b90e262c0831105f60bd464d812d02ee0ecc1ed837b26961f947b6437b88ce11a4394868f11d64b821abc3dd06ad0c46188808086af16ec1d98f4e858f0bc466a426f8142004c1378083273e004c050826f0106197c0928ca30026028413782c71cea0d5c092865f09a6014c886814306f645c470c90ba86f7197c2c090bb252e1f94931848919fd0d5e32f92e717e21c3c5ab434784163ec476386e11ce61a3c1bf8466858f004ca5082f484df160426986fd04de082c16386610c920bdc7a7812d0b7608cc188c68f25850b1e46682f12a4509be17a8c9b0cc21922050c0130502028438082e3289a51e4a3a84bf002609bc66a82c7062250348de878723190c4600984bf014251d4a3c944d04de0b1c38082cb85c646f43c385be858f0b8c3808cd509a62504092820b1ce644146ca807b00fa36fc330863d1d1a2782137c4bf04de197c02980130cbe1aa487a4275863649fc1ab426f81425134a3c801304de0b8c9ca84bf1282548c2dd866117aa014c4ac896312aa4ccc4ae426f825e00940d340a180260a04050410f8e82146a067cca1003650341f080cf0a290286050810f049b004c32f80c9945643ca050c10f00261bf405082fb05ee1b7c17382e501910286050824d0bd209bc02582f1045208b494c81e684df1bf4050801305ea1b7c0a3810f14564132126c10f022106ee17a8dc705ca2522087c4bf0026043c32f81bb05f60bdc04182e704de004412681771181093600981bb021e020c17d865f05ee0b9c1378275002106ee087865f0142004c09681250376031c94c8d43049a0bc492590ee849b197c063929909a60bd44cb83a5237506ee087865f002612fc0dd86d305ca020c0088b39049a0dbc46041bb814204b4a348125021e197c00984bf05ea06ec6cd82b9052208946ca836f07b645f474691288573498c5f383e08377043c32f84bf208d043e00980a11e4a043c17d82f705ce06ec32482b91f924a6413742b985ee12fc00888c11ae636fc72941bb85ee0bec26986611f9208c4308929909fe26ac9b4872b037632a4078835a821f004c05084bf025a049408782f121b6548c6df86611c29043e0098f25021e0ade3308dc6821f0bd4172810f07ba22a459c410f824a1bf49f840a18026043c17d80a10483197c6af40a18026043c17b82e505ce1b4c36f82fb014203260098a2b277603241ee88bd04620204018410f8142004c087824084eb12fc2f742418cbe53f412290ba821f1bf405080131456515c0648ed30bd202049e891bd132a012c9dd810f0c6e38da0ddcd6305ce555c27d40a1802602848d5815b06ad06c632f90ba8143004c0d882fb05ee0b94050822d045606ec33085911abe0f7432440a180260bdc17382fb0102090432f826f17ce0f84050426f932e50ec39694228483004c17b82e705f612fc120864907ba05dc4cb8e1484830bdc17382fb09a619843088231132e13fc4d5872b082241ac27d863306bd06c600981b1037602020d8c1b105e20b943698125097e004c59c82410cbe09341b790ef1c29093609293f084831b4c26994ec83630494096801305ea06c411686610376436c6af41bb80f602dc0608f8b03f64d8a0d8c01305ea049409684d30102436c7d8865f0d9e06c41f0836f2376)))) (q (q (ReplayFast.packedGroup 6 0x49122f7c25d25c517265bd8b6b16ee24845b045c3a94a2e922e0cce512fa4e322dfce4d10664e322ddc2451cea3c8a2dcc2d7069e26342eb4591882639822c3d24d05ea08942c8455baad22e12123ce7d048e0b142a0454f96062434587454b85a6488a2a0cf5106b914f69e5957e8a770b4c3df45378b723b82213c4b7084d144e37e857925920f64289452f920e4fca295cacb0ad63142292c6771eb1148e61b856f159513fe3728c6687430e8462b44fb9862148462544d99ffe444c2eb44cf80623d2c080851489770e6c1c0440b88160f5c26244b3a61a38d443c887b152912ae022812e87470494096803114020e8a252c6c10361118624f8af888a7114c2b78565161d117e9ed8b4088b31bb43778b6888a729542b08a56884b159c5d9441193ca15ac52043f9871e422c66243e987a614621f0d2cf09f90f7636983d913250f6e1ce8b3887871a5c60e43bf81ea09921dac6971495047e08f89ad1bc90e8e096916487432efc12e8b30871337cc491435f8d3629221adcc370d4630d20a5c3470ace1a5c0a54357986e133c5d343478d2e30ca188cc97070a240460f42fb8e2e3b7a170c01b005e01f480d817085971bcc39a952f11390ae6a3682a085070a0c612856515590ade2cc951a82ef05dc61b4275922e09744a8426f8d0219fc60b4267930e4fba0f8c73b0e21026e0e5809a83a715ac60041bb8dba1b7c925920a83631b9487d4177871e30720a5c69b1899051e0ab90168277071c7f34111835211ba087cbbd066e2cba064c72b06aa06d2034ce6b202e052c7d140538da61b7c46940298da60ffc4c94015a41a0d72009ccd50a2d004600980530a8600440298013002a04eca3c840f0e4635d40d48f96802b0044a3a821b0e02014c009949105c65134014822d1932005403e80b7018a4edca6e8281145619847468068802b0044a2682e30e02014c009949128ea00a41168c99034e4e5466a865b064e0052014c053002251e4090870100265244a3a80291e1a4a6406180c50d5e032439e83271f2e099c30781ab0699032605b80c5098e4a6438082e314561fc430386110cbe501c06483e90c6e141c18f40c980ee01ec77c88fe80d3259c4aa895f12ae2f2c33294928053004402980132922478c06440158d5228ac33089d72165004602980130a86004c00886d905ea00541168068802b004c02980110db20bdc09d918b05ea38a43918069034e420c32d87170daa1b3436b83dd21ba49f468b810e8023014c009806929d2004c140806900a6044400a8029016e031475d94dd0cc200441df8e8c82230044009805300d2069c0a38661022205da0d3d2c5044a08ac95741118026014c0f9801100d200bc016801b022223f471094dd01a209c2088c661097e04442c1812b1d0617ba0bbc05300263db47468d7329960dbc2f7414780d2014c00981a70e560d540bb814702224b1404c82250456379a0d3cf1b02224f9414c8cd8828f19840178949279a014c009814702ef160c09588cf27c901a600982810102014c00980691b422654029801305c228aca71802d29dd05aea178a3080d301a400982810191051e515865681430cdc643940480d3014c0098cec80a7004c0508f3d00a61b6417a80690026014c36c82f505ee028439f90f1081e35d2034c22d00d1014e050873f0026014ca3a9479289a051c38082e322a208b40b594590f0e137c28b82cb042105ae8b1953c828f028439f8013028e0d64029870105c65134a3c947502d60c7c1038177281e17a47a791bc82ef014ca3a870100260b8c050816b293e0c7a0b5d4750e020b8ca26878709a654f44a0820b0c1608ca0a3c0530e020b8ca3a80a10e7e004c0a3834903e205ac133953d22a208b48b1414780a6028439f801306b60cfc0a3816b8e020b8ca26947928ea51648de8787004a0c7c93f85e9170609bc0adc59d1cb9051e2bd953d02d64ee4397405381421cfc0098f3d028e014c11690830cc242ec00980a11e7a051c029822d0cc21cfc1159151053236ac1dc815b02ee0d6a0adc0131e7a172457a801080a7051c050873f00263cf4040805306b20d7c0fc81f10136069c17b86df0da61b7428b908302b6399c0dd823126d206c20ddc73f02b6420c5f383e103f23cf40ad8e670c89069e00980a100a61cfc1af81f1013607e41ac8081028e0bc40259083037602e4114853703a6515c72a804b02b6069a0e9d0e12a7906ee79e909880a7004c050873f1cda0204029801305ee1b7436986df028e02844cc87450e7e3cf41ad80f103e20b6c04d82bd0a2e06ec05c8231128a4da432f8dd515ea27d20ddc6450571014e0a380810142004c178804b24c6014c15d834905b603d40dd92a7017214dca2b81a683771cfc2bd899e80a7498c0a3804b05e20204050873f00260d6c3a48cf5284e014c05c8537128a069c3098dab28ad069e79e865f2a7a4454212812e80a73cf433092a700224fa4a9c82b900a505de0088f111181051e050873f00260bec17a814722a205dc1af8fff159a0a9a0bbc14700260bec050873f02ee3f1c45e84f7290905de05080131e7a19840dd414780260bd417286dd0da61b7c17d80a10e7e3cf4040814706b20d7c7cf81d30fba1d2465681f9284e145c0bb953d056e02e430c917b0cbe18c40ad84c3034e09041a341a7814254f40098241034d) (q (ReplayFast.packedGroup 6 0x1a3413985f51f0e307c279834720b6449c8928e931bb200dc111836709061ea41e442ef8e021b8428b830b026d0b6e3b882b8851700a414593490dba0be42f486cf0daa1764a4294750dd61ccc05c870710fe213416d89f707aa3b5a16dc0290516521434693490db61b3c2f486dd05f217b436a944b008a3dcc39980b90dd61c1c440883b02024bfc3d79080851700a40089527210e1a341d783a90572512c86a827084db103c2394029805205ce0088651019b4aa49ac4029a8ea00a2031c93f0bd63962014c0630b7e3584381808102d2185c30d80290e521cb40b986d30b362f7c066417380220be4090859b03ee13bc8e49199097a0e220b4c6dd0bd617b495d402980c64c642df8011010246743758d610302186c394872d04da0b9c145802923921c14946887f10ee1d4489f816902e6050ca4485890bca0cdc99a8f1515b90a2e36f870b10f221dc3e087cf245244fc188871f263207dc89e82ef048e4d540d9856d00fe05741458ad124c22b8a145c6eb0e220b4c14592d104ba49845b040cd85ce07dc89e82ef03664714a0d80cd01760b6c353426d80c6186c2df86eb1ac20bd49b682f90e0a21e4407824706da1ee43a9856704d91d4e98c87530dd61c1443f87510bca0cdc7af904516650db6090872d0e4a06041b68fa50da205a40fb87bf2332456c2cf90328f7f1a9c7b08e328f731cb439490c880c751d4031436d9ebe4ec2031c08100220ebc2df839f1ac60be409083a91ac2018c2cd84ef06d9166e37589ef1dae1a6c38844ef8af21cfc864436d830205a42bf81f7233247242cf8c5b2065018e2df808100220ebc1cf8d6305f204546d086eb070635843828879101e091c7f0826d00c616fc6b08011075202041cf83af1ac60be4375870510f2091c4078383022a3f84136873f09de132c2cd85bf1ac2020400883af073e358c17c812107520f8c0c0816903ee46649e38cab0c1a232a031c36d00c516fea3a85be8f5f1a5c34d8a47189a47bc563464d8e7e166a2dfc0810e0606ec64d801120a6185c2ec86d50dba02e417c81150b7e18ec4fb8a6925ea19dc3418adc8b7f1bac383887f109a091c13683d514ba451c69c43d58d363f6a136c5bf1f8a149c7e08c4c848f0d1c3c141bb83761bac00891fd10ee1f1c123826d0c760f543d7878305ba1bf41ec8e2d0c960bfc3498589026208d428d86db0c990f568fe887910860f5453c87b915c646fc29389e68f730cec2d9838f14ed0f5638e91fd10f2210c00884d30a5e297473f905f149e279c1c18da913922ba4573858d099109b612391fd10f2210c3758b07248a09b41ea8a67252a29b439f926c87ab1bac922855d23fa21dc3e388790f9e210c930878304260b7471682ff02ba1a4c2c482351b4e3e9c10f85b322b20e0c2ec8ccd0c8a2a02136cb9104da0f5426d85990e7e49b473f91851501091e8fe88770dd62bac1238b0724890f565718571149d091e9028e6316ea0e3494741bb83760f5412393190f5e23b494a821315011ebe31d821314b9091e375870710fe213443c81bb07aa1b8c12387af107a18eca00938d14b90f5600886fd0bd2551c1ea92110e4a46f417c47afa2824bdca4b4247a90e42e4ac141bb8022134c1d589071ace14bca9e920b03761b3c123454184262b42136ca7d1725091e0968d4300220eac30d87250e521b8412389871d7a09b4a0e92250a811eae05d937e8f1f0a849408e328ea71d4c97a477f94021922399c68d29fa1ccc3d791ca8e6753f489d87330ee339947fc475392ee3b5a3a3cb9b08262ec2399c2a1053e1a340228d768c2f1a2c39986168e8b19dc56142638f56098a39dca390826289a28ac7b9208614522dfca3f147a16fc4fc4735982e31042098c568e673f0c32f428985a60a22388c6830a951c3e88790a28d5f0e6c8c046498416336a315d56d0061181e2b485671601179631585e50c0e16fc5769329172d181e5779329173117962f28bb48bcf48a441e86e70d7e30dc1ab866c8bcb16fc5db4591965a0cdc5dd4047808e453a2c5c52d2189117e73f948a888730a44868c0c860730ac2538bfc82d3307c371931908be0c0c0cb871116662c54584890b15b62c7c59384130dde0b7472684cd094e147c481887910ee35b43a387690b161ffc41085e50bce0b4416a844302d2452a181d319183e1644303830315ae2b74568864915a90c0e37682dd1c9a08ec2df887910fe21dc4408b21165224444878b0b101e1d443e3883b0a3e378c1818ee1028a4922303cb170b7e2b4a2c8c6ed0c0d117e357845f176a2bb43878b9688bf4c6422f85bf0e660b4c577445f967e2cec22f8591168d1cce37685bf0ed24bac5db46af8d5e2e8a324c5e30c911c4619b84588e1f147c99446af974a16fc59e445988b24bd2063d5790cbe031a351cc3f1fda290a22cc459248919f62938a068cd31b6ca8b4665941a2ebc5d28bc113522a0a32ecc1117fe1484513465ba7ee4aac17c4657a97e14b4552461594122ecc29686148c971bbc16e92d88c931a5420984a7203d190e253852d1b7518f620985c08c77298c19b8a4c8c572d1c5a08b3b293a2d12310c22d2a4e197c7fb461d8c3a2adc2b18aa08c3b15c42b28c088c33194478e461597662d0c53f8b95141239340f0888110763b82304ce0b13920f6c4db43d5a42219441ea4607866e) (ReplayFast.packedGroup 6 0x21fc3a886eb14e22af447989e30b1e5384aa586a105aa04cc180445f802218dc00a86e308be08941158e3f0c76099c304891f12d6239c6f789368c7718dc00a821b1c7e1bac8ac86c50bba2ff454f83d71449117e00a845f0af6086c58391fd10f2210c30183831b521b5c9d5445f8c6e005410d8b0723da1bac8ac85d90d8a18ec334845f06762c041eb89ea88bf005410d8b0723fa21e442186030dd61c0c22f8e2a8cd32c2419d8a9c8c77005410d8b070e061bac8ac85d923da06ec2e18a8108bf1c44169845e8c6f18dc3778685002a086c15687070bba21e4421860307060e3c31d81bb2a7a2aac332c3391749196ea148aaa8c774c34759931e8c6f00443428015043618dc0dd863b044a08ac34286eb23fa0ab443c85dd108624bc3018267071e2daa31bc01504364a5453389c90dd6439a16dc2db289513c61c784f08c2b16246ab45f7906e3ff22e1d3730ada15bc5294593955e2a5a2a7c2e329411506016916689af157c54c44b3845a1fb2102c4d7040912968108d9c86831c5ca1b8137092e3914391872703b6175c15d83430db2142c3668341063e05fc1ff8f3d0c6e197a221c6df2021105e340841687c3194495443d78ade17da1a3c1c52a810b9ea928bd8853717c45c542478b1240920dcc72d053606d40dc81032835091616987c2802b3d7c00a41279e2a192c2c4952881031bac6d14015894a0054182801127c651d411180610dd6091437e801107b24f8c1118e3f28ea02041ee92c70cb6049c166935c824f51d400883d90dfa04849dd86db0dae049c1ee82f517ae286426d82470e520a8410782691b4a100a123d1dd0806050c8b58518848b0044058d475088501861c285c91c7e47f443f884d0dd61e3c12285c30426306200fc3471cd1005611184a51c7e47f443c9229108621fca3a8081003e091c173893b0bf24dd405883830e521cb41668257002a0182173c2231c7e007c94e88ed002251d404082230e06134c297808305ce04b41eb82cd0c2a0ce42a743d78a820ae4394801485cf0f8417c4015853e3fe47ff8014848f38fc8fe8877227e1bac6d1914123fa21e438186e30bca091c32b954d176e24845d242478dd6170ca7293de848b47f443f884d048e1e3c3cc415b87ae127200fc01128ea020400f82450e7e2d7485585930106056a122c2cd044638fc8fe887f0ea20044a3a86eb0e06421c4a492f7271e4dd425986930d3609141ee864507b21bf433482f8848b199419c8ac6803f1cfc00894750102007c2bd88d109b20a7c11187030a5e150200fc73f044638fc8fe8879002251d43758703210e4bdc259871f003e0a8414f872d09b20be41ee824527f9007e843873f044648a400894750e06095c1078d89282a02c41ae813705ce0be44528541003e1b6c32242e785ce0f743198665291255342c4936f158d153e8fe887f0ea24e3c34d854f2a962aea30ad1fd10fe1d449c7869b0a9e552c5da454fa3fa21e437592230d362e5caa68a9c8a834a049fe44a5a8ea47f443f884d044612942a78b5f002215042978c13271a30522a0c0110446302c5af91fd10ee44fc5fc851f0a822e541098f15182651242c486fd07b24b24601454184462a448fe88790dc615022a7c4a50022153c9f1801104461a0430a8d7f14de084c2978ac08a9f12948fe8881107621dc89f887f0ea2088c2a78a2d1c7e1dc42538efd12624c942c486a30a26314a3d4c5890a251dc67e08c488d4731245bd9449187d153e8fe887f0ea2088c71f86a31afe153c55c46a3976624c45de454f92622b0a252c223094a3d7c60a454195362e5471f9476894b47f443f884d04460044252854123aa153c6bf8f5f1585153e5a18bbd271a2d745dd4541860a088c7af86eb185e2b0c97b86a2894b088c71f41bb894a4912040d4750376004429787a903761ebc04086eb0d0e087c8ac85d904461c0c2a04081a3fa220441d80810e06522c2a78b1115a61dc478a85890b1a144c587477193da2c0452a81e11dc1153e381948b0dd624345828ad10ee23c542c4858d0a26153a3d7c1bb0f5202043d78223145a2a443dc8b0711da0cdc5ca47b98f52088c34488ed066e4ca45d947af844628b45928ad90ee23c542c4858d0a262c722c8c2d32a9515061698e4708bf4c043498235846a1912221c3dd05f110561c786028377110c3818011010210540dd4443a3fa21e442187a904461c0c2218a2d08be3b5a221c6eb0f5247f443f875110f2210c11185910a821ebc2218a2f17f64afc58a47afa5b639fca9a8b008a8347f443c91bf1086150464b8b090a3a2e5a2a0ce7f0a822b8a2c8c7a9044616423d4c30501021dc23c7ced72a4227da3c6c2c906b916465838a9125ea41142c847718e0606ea3a9c13f04211cce06e920e8c2f35542eb45e5a53a2a7ca3b8b9885b7011416d44b38dc61c1c25992448b7f1b6ca648df08b373d7c1c245178cee4dd21dbc4d3074a3f741db83a51f6d13be57989b713920dc45ea43d583ee15fc48c43af8ad2363a1c4c22f1ad10db620085cc86230eac3289242844700a44a1828b1ac21fb40b493490022186420091c904463f1476b422380520a2c00895790c321a343c682230af2332c3c7422385163584014894302d24d241c180110c320ea4ab081150fda10048e486eb0e0e21e440793bd11f61aa40fe83fd07c6))) (q (ReplayFast.packedGroup 6 0x824380831a82b32b2459a815911e6306a0acc73f1592004459a815918b230d42b7827691e7087c372824491e307dc39f88bb002123ae24f84a72392313a474c0df18f5239e2a8948c8ec70d9421e92130ec6022a46cc6ed229a460a2dec1e10ad616f2469c073194d234607d853f287d233e341937a8c87148432148cd845a088a465c68726f50bfe37993a105fd232646a8eaf119117367bc91690b991f763ee89f716da14845bc48c59c26050a460c101117f280473948bd809e0124a254261a05a0982456c07700fa11b2454cb6d0ace2de2452c6190021226645f8fa8911b3404a7c8c9490b70e3c75748338676181a40ec6e724391fc63458fc28fdb27cc12e8a0e8fcb0f6437e95168fbb27dc4fe47c78a0a143410547bf8a12140c10547b988ea10cc44947afa4a61fec2418f4d0f011e6601c806b21d2037c80241539bc23c243cc8e1f02a637a23cccf091b9237323c7cded1c6505267a98dd702aa05246fa429f841e39f414f4789802e2f823b8c0bb19f90176442805c8ea741c424190788e2701f403d824113a109d613a89d08ddf01f403d8e4113a119a68f2804b045219a46c0417f8cb205fa363c7352acd08be2f6822f1b511af635492f08d4717b4346944a8d3f025ca25467d9a3a00c475b8f47052d19a636d86d50bd619963808d1d0ea600c22f6c68d0bda089c30d422f8db608bc4c3464b8b1a474c6f14643938647446f145938e02164a18ec6f106390a5e17582968c2b547c30a463ba8ee219231bc5e31a7d16de1c185b68c47013c01845e58d061a6c2f246078d061796948937a8bc330dc2b38c5083e333c44598383081a4daa060c6fb03e2382c17180c501821bec3f484d30b4a1c4c391872b0dc24034a9d8ccc8bbf3c4c112901a8b933abc9a0901e88d311a4588856f14b116562fc889e8b270baca1e44fd936a10b20fcc1f929450ef664783bd09f9144e94d8da289af181cabe8b108573085c15c41d3955e074a234c5672a19074e2c984d703a50a8e38b8a8c852f137caa241b980f601dc15141b58afe008433981f7013606e46918297252606d218fc70105c60bd411291e5202a1e1c4c48869063d0c6ea0a930f06350d56a3d8c9686071b7c75b42d584ae432a14ecbeb1cbd02562c280951f7d05ae20090f280c3049c1828060813707dc2bf873f0e2e35c414e829901563a9a030c12723ae026c00a821b00c219fc37591fd22b221e42ee8843043619fc30182d518560c0c296816a85ab147c1c78c0e80c317d404d801504361c2c43c8843214617243758e3f22161b1c2ec88770f8e0044030878307b21bf48f9409b824e0b5428e80110a2607b42ca835306aa026c9ec88fd044a08ac03d92af005a0e6c71093b70962108c234459581323c6c97d81368a27147404c85850022450c0da807919c2144c3918595034e0e6c1e993b719f6146228ec0990e7e45440fb94188a274fec78d42d5824e00449d991fd10ee21e4093801105aa144c1d392dc8a27049c89f87cf0e06522c4fb83d70a3a3f149278ed7254a1ea48ec42d58022327c2ef85f5262e1c0c8fe887f0f6a1bac289821f0a960b4c16a4513824e3f045948add1e2a16242c685131641177e2f093af0bbe1e0a2f0c14b0f05177e34d86970baf2f0419b8b3288c31a5c6d188af08c2226a234c5a52362146209dc46902763dda234c1c3038a3e82210c42108d116ce93e8eb5196e22ca2cac68f0b0a332c17993d88b1f034c48d93428b17498c8be445f8e062fdc51043d78b1619f45cf4235a63a376c0d9420182ce440a0ddcd1b0aee16647e582b683330e9c0994159896e15f41d3911f1b5255ac2eb8f9d195a11a2099c73f22a636a2093c1330332049c8fe954310fd049e0998199024e08d40dd8011193e00448fe887927a6117c0ac8665040105668fe88792a9a147c8fe88810f1221fc42686eb141a548426481e107ae045c0ac8bc088bf55345db41bb8bea08d40dd8339168d08d6008868f23fa21e4375873f22a2454c6b885950f9608d40b38a0d1fda2e9211acbaf184615bcaa64127802206640998a71193e47f443f884d0bea08d455e9521158e0044555851f0dfa0f6454191fd10ee44fc093944909b62ad211ad1fd10ee1f1c37587030e7e454436a8a830f060b7410982ff0d2608d456342018dca4f4c63641bb96ee50b42b588ec83333d7c0cc82010bea4c5c8fe887710f21b940dd438d993e00420ddcaef280242dc677845e83331bac92c820123fa21e40cc85f5262e0cec67786e527f2004443b81330376163c9858c2b071a2dda2c7c55d002212dc71685891add06ee0dd8d991749117e5778b2115ba0e3458b42d5a2b20ab612986930bb208d2100c5f5262e47f443b87c710fe1d4443c87cf0f82210c37582ad05aa0cdc9e18a7111e223cc3c182dd280a381c31185b3043e1a7c1698e2d0c960bfc0e280fd0402456414786bd0bbe037401f874a85ab3d7c52f42ad9506496452741bba3fa21e437581bb0aca36b4476867915dd06ee5739259175d04ce00a821b03761c742fa813308be1b9437591fd22b221e42ee85e4837717d400a821b08be0b5415681ba85ab17d471f42ad802a086c7d6929c8267005410d868508be1bac8fe82ad10f2220436385dd0bbe1784421883b0c060e4494e81331afe2edc3218a0c826747f443b87c7227e) (q (ReplayFast.packedGroup 6 0x52c838848520ee0fbca6887590fea41b40e081bd037e41e47e88f911c4e042405b8cab0e020c4c3e38ec682970fec05f836f234e03d483282af1c7203bc76d806f01e64004698907702ae052c2858f9102a21204839844b22d2166425f415186de02dc1e38e2701ee1efc311414b9c7203cc800907702ae03d483282af00aa03bc76d806f01aa02ec83c85af090e070463d88310302061429c85151fa103468008e392a2a05443a08f40812b1b9433f8888811f177404c9483093e1722014c0290b360342014c14b011e157401492b704da0c8c17191e51e2624fa047c0d100c202540ba808f16cd05d60ba814a812b0344030814b012a05d68298010812b1a5c04a408f811e0e1406891fb113602543e7924e8297052c0688e47011d03466cb903d002203440478175029a414c32680cf0bc105d6047869b119e2194914933f0bc103466cb8642815b1a5c38d871f065e1f4c3eb86c1015902566248567185d00a604782730aba0254a3a80d102ea41240308029107d05d61948d910db20bd2068cc1f011e1a2c952883f08e6033e169821f050d025660f808f0436025434592a5107e11cc1698286812b004460f808f04da1c6c04a883f20a6033c82486eb0296152a067c73d0caa318a04ac55d012a4124194830f1b21025604786eb24b24a92047c26d06aa033c11083e90d1e023c8248653107d023e2ae92b704da023c38b83550442026434783e905f60c8c04a86db0dba1b3c535820b063623f416b80c919a20cac0ba91b316b63c9a04ac3550b421574136822106aa1a3c047871706464adc2d983e9019e034421184db0e02168c7098a6b1cba025447e930f0c8a3d8c0a590f881a3157495b808f04420d5413680d10da21b7c271947506aa088413693b70e2e55ba068d3b711664adc38b855327aa3974380893f11fa4f6410b94cf009e02f43578614811f023c136835504420fa4067904900c220fa047c0cf0e3e0a4403088a90de61784321808f02ba49843eb80ad9146368a047c55d256e1c5c13683550442026412a808f036e07b414980ad01a20b5c20e88fd04d2108c06540ad9d4602b4459429184da0d5411083e9019e157438f864d16ce1bac516870510f21f3c1488385884a2e82149c55d1b4d0a4638b868f1c0e498412b815d11fa334412a42218bbe033e1c284d7081e0d5439e826d16361c5c6e793210a720a441498329019e0f8c11091e12b09088634a85dd0e361c6416e85c10dea08ec9c686cb109e21444218867214617ec35b822109ce1fe21c2c38509af0ca42ab8010870b0d542ae8925026e052c494435589ae0d545ac855d183e1c5c13686f70e7a3f1c5488385256e1bcc34b83290022069c425855709c248a464b901312010d562ae8c1f0e2e1bdc39e8fc706aa2a4237bd03d0dee307c136855d0e364adc4669475289a51e4548821b044a04848f682a3192d1bde03088cd1521194e9fa92a48c9b30c42b38c4a8c872e9c2b38bb88c2b40249f580308bbf177c3c186970525177e58c856716550d562ae92b704da544c2ef821b06a9177e37d951326e20b8c02585de8b67185415e85b28c2b4f64a9688fc88e72e245ce4469864a0c3a207cb270ace2c52149cb290ace2c5a148cae50ace2ba2136c29304da0a445328127213e4a8c38b91410aba4f4c49284691132232a193c2cd08e50a468a0868b0aba0a4484f92a30e2e3642149c69727a509b6136909f05233d7c9e9426d864e09b453282910ca60042148d2a30e2e45042ae8291124a11a2148ce2f155109b62ae92a30e2e45043458d9083bb1bdc38640678daa019c1168ee680cf1c9c38b83e908621a34139826d261e0a4c11382910c220a54a0a8d8919fe11c466f840d2362127c3d692830efa3d5c0b1876d25e2121401f81dd00cd0a4e136868d0ee60a4c20782a685274c3c3ba82930496058a136c22d04d9131e028816c86571614459832b0aa50fa626383e88ab7195400844c780fa02dc06289a711664edc1d484c687d31a3411681690c3609ee1d48010829b05345e1415983c2190a0a6c14d04f6156c34683e9159223d419c87f316fe056433b8c588ab71b9c3108c3487d3053413d868d0fe62dfc4e58011045a05a4379861b0752306c47586812a3e22da1d8c55f2a5509ee3f98c5518b219e45bf86592a3e1aa43798da3220240c444f94b70ea2517484b414d829a313c1d88c1b094e2cd430a8ac9010e15ac52482d303c20fa44469331208209ec64543e985a61a0c19d8d8e8763053430a8ac9189e15ac59a83e90c9a185462c951f0d52156c32683b10d16160459a8683029a18545648c4f0ad60cec16986b90c0e219435f8c5f245219ac397840d025a3f4a326c61515920534627856b166a30d4373951f10650fa662a827718b106ee447811703c255da0acc6f32a3e4b5a0a6c01102b23154a848c350fe62dfc379861515922cd45e182dd1492045c0dd8c451072059c3ca9405029a4b320ddd4270b32136c0dd8d0307d219323cac1671bf21e54a02415982b2185659a8615066e2f0a3a1cea9093e472230acb350e8623c460d87f323aa30d42b686e70d122dfc379861523311d0e6278b350fe62dfc62c8bc30e86475c61a48f58ad615946278d7118891fcea8f94750646082462c8bc30fe62cd412e86a921511fce11686a90fe50826171832328ea) (ReplayFast.packedGroup 6 0x9548388d0b1f22143428288c084ab054483781751db603b473c90ba842f05d476d80f520ea03b435a906482a341dc71c81751db603ac800815701da41940a8825e82eb38e483b800901ea41d4142906f02ea2764455821682eb0b0c05b80bf001202f412a900118c2419471c832d02ea413a142c2c3016e02fc00480bd04aa400463090651c720cb418d904f04e60a1413c902f20c2013c70e861127c10d5623a9072863702dc05f8009017a09548008c611c7241dc69889d902aa3d04080850d0a0a280417dce731c4d0b0e00480f520ea10c421c844120e6526c83742559c7200cc83b8009065a03d483a85b529a2055c3ad875f0ec21d943d2880b1c463f4417d906f04aa10c421c82c284ab0cb407a907501aa02ec4e9808b095e3d0423a825485f738e483b8033065a53443b0880b0eb61d9407a90750b6a002405d844119221ee44e9831a832306447a042e1a9d63f42167cfd105873e4c839425f9c7241c419680d5007201ac3ac80f520ea1feca4a418f81da42ea004c0f520ea41e4004817b8b5a41da0bac273050a09e40c7902e801341e40ba907100123b6c0bd900101e201941c2907280cb38e4078906500ca03d483a8479065a035412f84af100e389c3b2886b04e609e4136425f81ea41d405f843108820b3a0bdce39038203d483a8479065a035405f817b101220bc257843108721104839906f29a634ca0bdc033065a1d741aa4065a0fa019483280f100b61a8471c8033200201bc07a9075065a32ec3ac835480cb03d435a9074801305d4838907901ea41d407690650012019435a907c80cb41cc1b380eb200203b48328e3900b603d483a9079065a1a4c0bd806520dd05ee01c87b9086620244038c6904a21f843de82ab072e1c3ca564065a0e603ac80081c101da419471c80f520ea05ec83082ab04be01920bdc04901da389c14a8e1d0c2242ea004c0eb20020704076906500b603d483a8479065a035405f8009095e1ad4218907b20fa05ec830955505f64a14161417b930649bc0bd862f05c10bee05f8363059f4cdc83742c381ea41d407690650d6a41f471c887504bf187c6a5400981d6400402d80f520ea11e41968809100a4a1412f80091975097e0769065017e0abc155907d20c2097c214802f1b11097e07690650556418415782c320f905d683c817504be41cc1bb82cf1db603b483282af055641f4830926f0587024c1618e26859f0b3c3b3875d02a2419407882fb1c710b3e83c81751c72097c83982cf20ca03c41e842cf86ee0abc83e926f08620b3c43543d184be41cc05780f520ea11e419680d505f61d643b0882b101653521e3c1851fa10bee8008033065a0d5212fc0f520ea11e4196825f1012201c3ae87e10f7a0bec83280ed01e23b6c8008e3900660d56a68907685f70abc15582cd1c7242ec83e832d01ea41d473c906f007210cc1b294ad072e0944387425f865a03d483a80d5095e10e42198edb20de03b483282af078d05d602b8edb01da41940a8c0f520ea1ad483e82fb20f5015e07a907520f211e419680d500de05d47c88057038e05420bac0f520ea41e423c80d5017e02f405b83552002097c71c906500aa0e14839837707a227ec7e8817520d90f1e83e8e7920f505d60848e390066419419680f520ea035405b93e11c4e0fcca2f875b0eca05d435a83c687e704246988ce10e02141c83b8e7302aa3d021e8c32d01ea41d406a8805095e1ad49f083c7888241f473c906e870b38e4019906501ea41d419680bd0e6609cc13c818f1c4d0d5683c81c100de03d483a8479065a035419781518fea20c44028539095e10c421c8150865f015471c432d81ea0cae83a8329a0ee0fdc71c431b9e8209560c8907282a345ec839414b87e638e207ac0d501ea03bc76d8e390066052c83e825502a201ac1438e3685f702fc05e86ac82a3052c83e8e3902a20a1c83b42919c3a4182143c3f507de41bc83d8e7920e105460a5907d01e640040a881c120f2381483642178a1641c20a8c75b0eca38e4079900101de3b6c07a9065017a05447a0818d1a0e344c4c88217205d063e696906082a341dc3ad87650eb21fec12a814b20fa38e40778edb006603cc80080f520ca035405d8151052241c41498431031e2f8c200906f28ca41e40c88089065a0a1a0c8c181030a3f4408183d0831f03d483280ef1db638e40a5907d04aa1d6c3b2829320ee1d7c3d280f3200234bc218849f097e1a042d3874d031e06446714293a09e372c139827904da40ba148c14b20fa03d41bb829101ea0ffc85d4151a0e604e483890730eb61d940a5907d1c7203bc76d80f520ca4f8473c815120dd0a466c690ba850f2644817827304db0b0c83042559c7203cc800822182ae41da0a5c14b20ed05461698d108297052c83780f520ca0abc71c805501de3b6c019806f01e6400406a83f529a21d640a89079090e07043fa415181aa03d40778edb01e640040a5906f1c7200cc1fa94d11c4e1d6c3b29065017a05447e881851322022410bd06104e634b20a8c75b0eca1d640a5906f01ea41941578e3900aa03bc76d803300de03cc80080d502a21fd483681bf1f2204240ba843d20e607b62a8921e82eb1c540454151817602f405b8485090241c483989af0aa235348d6414b81ea41941578e3900aa03bc76d803300de03cc80080d51a62))))) (q (q (q (ReplayFast.packedGroup 6 0x3afc40d85310b6a16b48009079039e07ea06acc9f07c641d4272805700060ff471c906f13924b7401c90e922f63fe43ad90731de61f7c06a408da1d210cc1b28f190eb5010e02b8003011a03ac09581571912130483c8d1f11ca010a0abc0eb025641cc1f1906f06ca139402b8ccd035e3b6c01f843d072a1f8c09cc7610267517c71c412b811a0446001811081d7023400180eb0223122426240eb81d638e41f1808d000639dc838907709ca41cc0889079091a1312088c36700ae53d405e900101eb3ffc76d40f1a4ca14ca075c08d097d03561b28394815f02f471c408d811a34c43c580ae817b0fbc05bc13928bd02362728003011a400483b80af074e112c71c9073016e455c83840b780ae000c1f7836729ea460483c40af89a61d52046cc9f0b02015c046844b20ee41cc3dd84f50aa641e49bb8fd10a7e28d450a8529050228e2046c7292072122408891aa80af004402b90011c72276483b81551e8204040e58cf3016e419402b90011c7227640e5808d20ea02f425a800320da2f2483082ab0b8a41e42d3907702aa3d043a480af1db6035c02a8d311fa2509c1a390731b8a109a05ec057200238e44ec907702aa3d043a4940900ae400471c907702aa3d0400189d9039607ec0d08fd1035606043a48701015e3b6c01980d7011a41d4698833d06260d3477192b120e645b483c82e70ec641bc22d93ff0c263302057c057200202bc046907500ae40040018e39017a07ec83b81551e823ffc25b8010817b015c80081cd20d902be0d480ea811b023402b900101aa3d04656804503523ffc71c80af000603c40e59189026607ea057c08d00ae40040018d31017a02bc7a040bd9ffe06a42318465017a1cc2046c08d01e3276471c40ed88724462046c0572002072c046874101d73d0406ac0af1c7102362c980572002072c046834905c64072068cd3106e60dd4a03408d811a41bc76d8057200238e401980d1030241dc4ec83f702aa3d043a480eb01aa42ea075cd311b8a0dbc8398d1520e1035602b900101a202348378e3920ee05547a089d90e921c04026810107ee060476d803320ca34c406a83fd20e23454839807d1a3a03ac26d86b5205a41f2075c07d1a620bea06ac0d50256286a06ac6111c4d034676d8003011a41bc71c803300ae4004698907b00220f8c1fe907713b205540e58f4103f61d2402691890b4e1cfc5a5950909a61c0444283a70b9a51d4640907304e61cca046c14b016e023205ec1cb13b102de02b80b5a0020d24836408d9c723b6c83280b50fc238e48328edb016a110401f808d00f601f4830907304f20d9439983950a4241da05ac4410ece21ac6e586b504e609e4817826d20f9023671c8057200234c49428e27015e3d04025949520e227643a4870102ae141c10582c7099d019623d847920fa126c83c4057844238e2004c4410ed5000e05d800900ca02dc02b8edb1c7203b4832800320f2019480080f520ea035405a9061011a0a5471340b5838216c423c80b50f4a07a2046c009017a023205bc2e301a1015e001907900ca400407a90750b6211e419680d5016e12bc403876500ae022c0198e3880af03ac7a080652002015c05d8181030a0b8205bc0f520ea110405b906e81d703d483a800320f2019480085b108f20cb406a803b031a07cc83780b7220e022a05bc05701ea41d405f8431087234cc8394065801202fc05d80bd138e03c476d906500ca09cc13c9061011b0854135406580ca1d9c05d80bd017e271c76d8e390066015c07a907501aa33ac7f7808d20de41cc2188d3280cb01947a080bb017a02fc4e38edb1c720cb43ae945f015f055483b406580120bc40788e2680af14e402b80651fa202bc76d8185031640047a080f1016e012c71340b7801214e402b80651fa202bc76d818b1e82000c70d81810dba1b4c69891bc815f000c00486df0a7201942aa85770e5a3f4402b818101d640040c18f411e6e0bc417282da80cb002402b81810ee1015e07a9075000641e40bd8191200203c405b8edb000641e410b80af00ae0e14838806520e5085e06a80f520ea000c83c8479016e3b6c0c890011c7203c48328597006620b43b282d30111064607a9075000641e423c800901aa02ec0ef85b1038241b40c885970fb21e9ca8a81e483e711048838c90816f002405d80b720da06460859268816f03d483a800320f203ac80085b101da419471c832d01aa02fc7c895152a0a1e8c3cf875d0f5e1e6405b90710d6a41bc65f863120f9063e0c6819082eb50cc7e841578a16276205bce39065a517c0c78eda800741dc83680091c72000c0ab89d902aa400418987491e81000e83680091c72000c7c883132419000e07a9075016e40042da80d5037e000c92d81518f4607a2001c0b7200206fc19680f520ea035443e8003006d02de004832d017e02ec05e89c71db6517c3ac9253016e3e447088fd103e6445a05bc0090626042c65540378b6a055c93594d0801303d483a800902ea3b6c0a8906f016e00dc83640b79a6211ec23b847520fa41c483985030a12115c4c2403782ea3b6c0a8906f009241dc71c80eb200203d483a85b501da4194004832d01aa34c401b94d10ec21ad4405907d20f612bc63b843124ea18a201bc15120de05d476d80eb200238e400480f520ea02dc6988035006e3d04817821720fa) (q (ReplayFast.packedGroup 6 0x41dc1f58477093e00042d380570a62205c40c87fb1012518483980f70b32021207bcec30b9d0216249948d1a6a10c476d80dd095d001671c80f7006e0004002907507f63cf409184f5010a3b740c8408587f6122c00184c2800b001476d80f706de00dc0008065086210e4839917b20f60ff415b406580ae41dc1fb945f0ec2202c3af87a50eb61d9406b80370002169c257847908f611d483c907d20e633e403e82931fa2419471180652001001683b803700ae000c98a8ff908ba115c218907520e611d471c80e307ee068440488070eba1ef4042806b205e001494b8295083642ec73c824081ef015c07b810102063e447e881c3030a3b6c95a8785101638e40d0c03708ba41d40018ff920ee00042d380e307ee03420c2c1011f22040c7e8836f00ae06141f18e39197a517a0c2c1011f22040c7e881c3020e041407b907700ae34c495a91a30ebe38e4a2f83f702f741d483d848b0c6904461fa907681a310c422b8355095d00ce06b805728be00cc3af90790f4a438a045d06113224192021c3f720ed00fe7e8803f0002169c02b83f501aa32d4659945f086241d4839875f09121e9471190010b8a1d243808ea5284e45ec28840378a86000602b817b07c6000401b906f01a2010c0c0808b0862114476d803f1c720356a2f80d71961022e000811101a1010e06880010006010c2288ff8808738e476d800101a2122401b906f02f60f8c00180d507fe41c41b18185098a012c10d817b07c6015ca2f875b0eca035c01b906f007e010c0148d2f0862413c0458fcf04e60cec2fa86871c3a418413c82530f6621ba0c2c0d700ae000c81784c50862413c10f8fce81ab05ec76d800101a2122406a81a102063f4400b802b02f60f8c02b945f0eb61d9406b803720de00fc00080d10912000c26281a90862113c832904f011609e4139818520c208cc8008f511fa906a60818fd102f60f8c02b945f0eb61d9406b803720de00fc00080d10912000c2628431209e022c1398185266207ec80040d5808603520d0c3e31db6015ca2f875b0eca000c81784c50862413c6e5827304fa4194998826481ab06ac09740d1a0ee41ec71c9073000205ec1f1805707fe41c4068907302f600041ff907108fa00dc837800301aa38e401c805500ea0f8c03b81a1030206a40d290011fa2037ca6892b9037a1d6483c87f5091a07640e6c2a901a50686022804323120356839803720de00040bd83e300ae000c7c881a107fe41dc8388e390072035405b94611db61fac3f78ff923461d842188e1129a210647e890010a72072463841a1a0ee06840d5c04b1b8d06867c8907302f60f8c02180571c72035407a875924a638444ad8fd081eb38e402b945f2176371c94b8eda81ab00dc837803902f60f8c02b818119663b6c0d481a520023f4465e94d081a302dc76d403782f60004200907a8003010c698907520ee00dc837804d01a241e400085b52002073c06a810123121d240d081ab0e020b8c66087c714023b148cf841c81ab3e4483a9077000216d480080d120f205ec1f1805703e641c471c80d51d7e14e48d18e111fa215448398419016e10c407a400181a241e401b906f20ea05ec02b8d31039a097c7c8800108ee11d4838907307fa01f403290ba84bf04043a488c70e020b8c6608505117d00060e681f320e200040e18cf51fa107ce01b906f044205ea000d07720ea05ec1f18057000207cc3ac957b1c7107ce3fd92530792003495a41cda0ea40040689079006e41bc026907702f60f8c71c81f304be073476d425f81ce015c0018077262a3fe4218845720e611d42578809100e1d743de94d1010a0014817841b052a230c4de906c83e738e483a900101a241e401b906f20ee05ec1f18057030200cc76d81a51fa206f415f81f32a7e3e42019c0e700ae00cca2f875b0ebe1d943d2808b242a388c21882ce83e7060471c80d120f241dc83a8057034a3f440de82bf0f4a142c75f907081a300dc837907720ea05ec12f81811c720344135900081a3010c0f98f910202097c83b90750b5a162401b906f009a015c69881a103561d247e88da7118e0b8c66080d11e1a0c8451a83c1069a14fc22a907284d7015c91087a51d7e09520f9d07520ee00dc83781f302f5097e83a9077006e41bc026817b008646247c881f39c720f8c02b81f304ab41c4110c3fd20f507ce07181c700021ebc72b41cd8086015c4ad83c713bd00de83b907500ae00dc83c85ad08f207348008e3921d24ae43b081811016085444941cd800607cc83a81cd1f22015c70891a30ebe43a471c41cd8006072c0e64037800600dc80081cf20ea073671c81cd03f500de1c1817b006e3e442858402806f38e40df907520ee039c0bd83e3007200da10bd1a529290856001843108823fe476d41cd80ae06040d481cc83e73f440d094da839b32d476d41918cc241ea0bdd07700860a045154157a3123e42095c76f0d5241f2091cfeb009a048c5d6412991862872091c36f1ac6265c17a40eb8ebe206c29840438086004206ac0571d7e342c8d190011c224ddc7e84043a0f60f8c83b804320ea139402b8c9f01aa41c4075812902464b741ce8e391d7e468c40d85310b6a16b480090791ffe073c0d08edb1fa202f470890731f2201f42168699118903ae021907b01aa41c41f1907720ea139402b80031c72) (ReplayFast.packedGroup 6 0x11dc3d78805102e12bc29a868111d9034e20680b59c72035c0194085809a479a019d07720e600047a08e39006a015c019907507ee16b403587590ebe206c05a808523e241ba05ac7fb20e6124424a907120fa1a6ca614085a0ee00cc83a85ad1c720fdc23c805700023d0401a806b0ec2202c25784310eb2494c9c98f910ebe206c03e8055000634cc29c89b7010a034c15489fb1fa2042405a83b926ae3b1406e40b59c7241dc83a83f700023d0402b803500d61d643fd8479044241c4ab983cf06d20c72042c0011e82072c0e88175200100ce83b8e390006122401984c500023d0401a80571a6210c4228844d0896113c76d906f07ea03540c69001069a41b2019d07700023d0471c8057006612dc2258f3f20de0fd4032c4e9142500ce71c800300663a6463a90bb1b8e0fec02390711db602140328fd08067169c83b80011e8200d402b906f07ea13a4075806a801b00047a0803500ae12242459073243641c2004c00d217600348328e39001203d402780570c220cac445827304f20a42006c32b1c7200240008f41001a03ec7e890750076015c06a8431087241cc1b888e720f200cc05a40f581ea38e402b832b1115003600480011e8200ec02b800d01b638e4989945e81eb09cc03f80031c4e490413e40dd844614d2006d07720ea00047a0803b00ae41cc21c8e3907ee0352004d07520de052c83a906f00ae00047a0907719221d9c3bd80dd09d231e4006800881db01f40008f410076015ca2f80d5086245ec473853901163f42072c00308ae346403e8371034e49ea019c0011e8206342d8803281b70f8c001832918ea41d2045c0011e82062c07d87590eb60dac3b2816f00023d040c58003038a41e483684931256273404540b780023d040c19077016e38e202dc0031dc6016c83282bb20d9016e0008f4101f606f43c8816f0a72000c77180db20fa016c8d8907080b706f4038805b090a039206dc2c920d902de0008f41037a540c83a80af01be48843bc907920de142c8b490710a720fbca1940af837a00047a080fb1f2238e406f8c930ef21e44837816f014b14e48b440858912169c03e80011e82000c01d80852002072476082a9015e02940e3906d1f220b044e6810920c2419413c80b7298a022205bd0770ece4a14a328dc320dd02be83b806f091201f405780db20ca273483640af8906016c9448831250a14e4a32916920dd0216037848300b600047a080570006070406c818d18f6079415487a31dc6496c0e894171f2101960008f410b4e062c83b804580023d0407d848300ae50fc29c916920de51943f38c78807f10c421c83bb00923b6a01bd0e91a4e1ee2002ce3921d21d6c8fb811c8003000401b800520de01147c88101007e41d410a953d1c7201942558eda807f00fc002906f20ee38e41fa8039010a400201fc03f20e2122c002906f20ee00042d380570ebe206c05780b71c720fd429a907b006e01147c88001007e41c42838f3d1a6218d4178828b032102de01f9071000a00dc00083791b524052057c03f20e201361ff907a808b00fc838803700ae34c4022802d020a041c0818fd1009a02bc83a80b7197a03d205bc48b07fe18d2057ce39008a040c7e8800520de015c65e90e8809b041c082802d007e41c4002906f20ee34c41f183f102f50116002906f20ee01141fa8e38808b01347e880af1c724004002906f20ee00dc00085a700ae000c01c875f0f4a388c76d8077008a4c547fc812f040a0ecc2c340af809a3f4402b8e1123461d7c71c8085800a41bc01b800100ae000c69890e928be41d476d85cb262a45447fc404d99ea013483c81c720ee001483780010b4e015c8008e3900721d7c3d28e50809b00dc70740398072534201fc001007e0014a9e403f806e00fc76d804502ae04c40428003006e00fc76d93150d1e0f14002906f0002015c69885190b32167c63891791fa2085c83a403f878a00dc00085a700ae013483a803f1f2214642cc859f0b8a53ac80080af1fa100fe0428001009a41d425b800520ee41bc1f38057007e38e483980d708fa343430f812a810b02148398003006e3fe476d800520de41dc1f38057016e38e2042c003006e3fe476d804d20ea0f1400085a700ae00fc7c880850ea6171480080af1fae3f42057d53f1c4500fe026907520ee001483783e7006e000402b8e3928be1d643fd946520f217140ec8fab2002063c01f4085800600dc7fc8edb20ee001483783e700ae32743f78138809b41dc002906f07ce00dc00085a708ee085406e94c7095d001601b800100ae000c02680052ac613dc2be85731db602bc83880ed010a41cc8b485492aa241d483c85cf0ea641f406e937723123f4409d8f911ff603f434e8fde81db02bc05ed07120ee0fbc71c40af800200142be84f706de0884a2940859c7200dc00180052ac63b6c83b80570179001683b803700ae0014838808520ea117476d80ed015e41ca076c0851b8641d2042c00520e241dc01b805700060fac04288090eba03b4839812302663b6a091c4571ff102160029071010a048c83b83eb08ee127c02680010b4e015c71c80e3034212bc76d843128be514c1e0875f0812206c30880150a69048e01b901481db41dc1f58e24810b41c483b83eb08ee00dc00085a7000602141b8820520e6346476d80dd01d9021627a84e520e2))) (q (ReplayFast.packedGroup 6 0x14839800d20f639e483e848100023d0401a800b2002015c001843120ee0fdc035876110161ad425790650b5a41e40e7849704ca04a2004c039006e41ec0059001000a00047a08cf7133200cc76d918f001218340c0818b0f1251ac7e84033800200e42d3803720ea0014839800d20f639e483e8481001640047a08d3108ca00cc0c093d70346171c7e888d120f100ce2d38e39008600ca01dc2232a3d00e601b9075001a41ec73c907d06de0014839800113323cf401f8c6b0772088c1e14037801a000c24584c31a62000c006848b0016400422d8c7e801b003401b800b2002072c0008c64806f0004a3c403380164004002907300023d0402b803501c600dc035906f0ec2202c257843108723a0476d400d9f2241c4002907300023d0402b8e39006a02f4a3087eb0fde468c3b09387282d002e197800b001a41d42d880e7000a41cc23f81c100ea00047a08057007231ec0c081831fa2003483a80e7000a41cc005847f038201d40008f4100ae340c0198f908073003401d8edb008241bc024803900ee000c15480451f220154042805b20fa0abc0239064810b003483883ed000a41cc1b39285001a55cc83a405b86de31cc24c86fd0c7232e42838ef080ab003400590750b62039c0e0805702a1011e006803b1db6010483780491a620acc836906124ce1194231834a808b00047a080f90016003483a85b101ce070402b81e90f46496c3c04041801a002c83a85b1000a41cc02b80408073002c00690750b6200148398057007241bc020c0371c7100e612a83e3001a00ec76d800b20ea16c407381c1000a41cc02b800306ce00e483790772ae61fac94287a51012011415f4039800a41cc1b3800b001a41d42d880e708fe10cc2578809250a55ca019c0f923690036019800520e60034837800b08fe070403a803920ed00ce053800d1c7200cc71c906f001600047a0805720ee16bc27483f5142e55ac509403380023d04006906f0082002c02b83e300d61d7c40d90770b5e47c2006c00b038200047a08057008e00347c893cf24b61e8c01980a703c500ce005800d1f2200047a080f9000a41cc23f81c100ea015c01991b4801b011c71c805b1fa201e40e8907701be01540029073001611fc0e0807500ae000c2d7800d039a23a202dce3901be00047a08047000a41cc00581c100ae14fc9be836b0f3e078a023c0011e8206040c6845d1db5002e002907300023d0483c9077001611f4240907120fa011c71c803529a21d64929850b279e3e42023d077050e38e2005c00b20d901160c080d11a3100e671c805507ea037c92f8038801741dc83c800520e600047a0800303b601142468bc920c2002c837804109d20d9471c805507ea037c01c87590eb61d743ed87df072a10f476d8077137a41f4469841f037a06fc29c8fd1243e3e42005ce3920f2076c0018045091a2f248309077000a41cc03a80011e82015c06f800b07de0a1c838907d0a160acc76c8f908017037c0008f41006a41e40ed8003008a12345e4906120ee53443ad876500163b6c0c68089132209cc66e906480171d6c8fb87590f6e00047a0803503b6000c2468bc920c20014839805700ee316c22e89bd04e6060483e941300160462022d07720f2001483980011e82015c00190750076039c2da8edb00ee26f483e8e39006a00dc1fb94d120de1d643b086b500921edc405906501a2027c933804704e6418481781ff282500ee0008f41031a0022019c0df1c710016002907901163f4401d8edb20ee10340018e3900660294070907520ca12242288085008e41c41f7805b030245fc022405b80023d0402b845d002a41bc27480f128c90016000803b1db6016c22b906f1e82022c7e880fb08a241d40008f4120ee015c002405b80b6006c9af405b815241bc2a6849300023d040458fd101f600ec76d907700ae000c698809d030231e43bb836b00b640040d68171260e523c29c816f03863e4483683170c65016e0008f4120ee022c7e880fb00ae31e43bd81bd243241d402d81d9015d02a601d80e51db5022e05490790aa207540458181247d022e045907520ee00ec76d80a920f2124c2a88d3520de00047a08057016a3e4407c8c790eee1feca3193ed20e102d605481ed20f102a6206808b20ea029671c80e30065022e01d8edb00061224228808b03020292045c00300763b6c22884890116029604e801b0851022e01d8edb011641e4228848920ee068c80084290b5e00047a0805706c20dc41bb906f20e213a41f380a881171544772403ba0ee00047a0807f0076022c80080d9031a034c0049079014a3f442a8916920de13a405a8f910236169c67d40b59f56343c67d40a581164004069907900023d040c6800920ee03ec0de80af03b2016c3bd9501016e41bc3d0916924aa55c2045d07700fa00047a080571c72035c06d907107de517c05a8fd103161de40458009014a41ba05ace3900ae41dc06d907107de517c3af881b0eb61f7c3ac87fb081a02d483c80011e82154406a916920de13a41b18e9d079a14cc1cc848511b1035620680b520f2154471c907701b641c41f7849301ae00047a09075001206040c981951f56468406a8f9081b7103405a90791c7241dc06d93ed1fa1036e1bb80d700023d040c5877901da036c83740d580ae169c06a90790aa233e4016919481ab) (q (ReplayFast.packedGroup 6 0x9c2027c225009600ac26987e501060f6a025cccd0e5a013c0dc8d2b00960bc439582f30156161c02e83d301e6100a025c04b009f327c01593c52a7a365c16c86210cb2102c203404b999a1cb496e8c9f1a561cac01593c52a7a272415381af1ff2100c05d8741054e3ffc00a8d97029a3fe41e280bf01fa1bc48c6951f2a661b1c2ed8625109a227c92e403f8056365c36684d30db21b545e692030fca05fa015c4d30e020b8ca3a801100561b545e6813700961c04434803f2a0d012e0c4803f827e0302015d47505c6022c00880130e02134c105877f031204fc7638e0b009e0e748cf95250b1205044a08383005616944cc857b05e600fc24f840102d6171446481471cd500fe9ac86290c5a348c14c8e2d0e25004e38084d32a7a333469589c90e4e012c10580d10c920f4c01f8013191a100a068c4d3031254948d4813f0282467c2d2401980320b6a060c30f244e04da045c2e312c20b8c04589410d1a08b41528eea81171c9c7a186d500ce1c5c391868d05c6134c79a84f9074a04dc045830f05de0c2c18483df29720d0472281db0372494426c81ef071209a4113933a8117134c18781370daa0392015c2e309a600ac06083a50756034439186d50fd2022c09b80e585de0c2c44340d181821a3401582e309a62504a8c860b054a0342060c11905c625c43808469064a544c06080e4823300ac171870109a61cb439587270b02160c27b89411402046417487f7117a0ef208cc5f30c92006600c82b88057333439591e0802f04fc26f818902360a5c7a38a3b0236047400b802b004a00b408c867c823b046c0168017004a00ac305867c8237046c09f870109be0624175947505e60c3c108411b82361504380813f28fa0bcc08e411b805a046c0928a1a823b137c1758593061e190208dc01709be04fc175802d004a00ac3808b39236e51f42678541232e019c1a08cc282331814006410982123092088c525289e0fa499141099472148461e4033a9be39f40194105841e39f415040db998a1b1406d40fd9c8a0d7207dc21b1ed1027e19b809e81f31b946364081810242fc04080112a22135c32a821b141651ec50440f58af6374428040f18d2e233a040ca0f01e221dc89f8081141903c68fe8a0e81db13543e584ee81d7089415340e78cd217a46c040e589a6082c1d140e38ac62f6a070c11702b1037e73a829e81bb0eac11740db8ada13c206cc5611991035e2b0934680bf128402f40d58a4a0dea069c3510b7103461d583b68027137400940cd85c6356a062c6810b21030e22f865c817b3e3427d40b78ada0fe205ac2e307b902be33b88ae815b25c439591928153129c1d74045901e208402240a78cf619c2052c96f19c610cc89c409f8d06223a04ecd97177202745d9806128ea47f410d88791086428c5db409d9b2e2ee404e8ae90d061bac00882d30e22023c34986ab1769011e2dd8046813b004434688cd045a2ee432a84b3247205e491882da811f1a6c993408d8caa42fa045c64f03b902261079209054102165658ab708262a8203ec73b149501ee3a38bc480d7289ca1c89e480cb4a84a3f88e280b71a5c2c2868f011d016619c887280af00442bd92031a4501561ec86fd28fa4fca029c3d90dfa146c02986d70db6079a026c6e52336223c89c821b102a199a024c25d015a49e2023c23b0001010e98b86770d0219fc60a86770cfe30bc02180470e361c2c43c880f1042011433b867f187e21e440785850e36012408a84ed09e6132c1c1944319e24edc2448423034e168c17993d9077e22e2024c0990b0a06dc0ae88790f9e19dc33f871d177a4984a3c942c808b13342a3404380860114a98867f0cee1bac5618fed187d011e2939530808b19fc33b8c2e808719fc33b9531185e1c6c29380450e1621e440784ed0d86010a022c67f0089010e293870510f2203c33f871b00860e0c02284f28087149c33f8043008b045c3a240438e0a15dc38b86750b42348c33b867f1586220441d88790f2e1c6c33a871d189216f40f0849f033e346c03f94f680831bb47a28626807f335428840399b2e00e201dc55b066900e66168f5f185500d633b86831651001601a8ecb001a0c3c334803500020bf403c807b00da01dc03e8efb1cd6429c8758fe901ae0ac4002803b1f4643e40e180fd24e5001601a8ecb0072000403d90a7056239ac03b8efb01ae01e47f4807d21d6016485f803b000a1bbc720850b11aa43cc87b852d068d00ee06280c3006a3b2c359403980fa031403d89c5217645f47204035801a0f8c10380350c3e0f649ad82fd007201e403e90eb21ca3fa41e587eb234604f47d1831521ad00e601a85e9001a081c9ad8037861e360201ac00d1cea49dc061830f0cd10036066800d217e00ea006c00d0d5200ca006c00d24c645f4a6c94de8067434c74a825120b9003685f868d24723b9c2f482430446002ea8f817c8013091c8149130800b51c487c40038dce181a000c003001a0004110906e800341dc00183e300023d0471c8035001a0014839805709d202340269074800738e4001906f0222000c83780011e82015c83b8d2b00c9000e004803720ea38e402b907707ee000c83c85ad142d000e01b90751c7241dc1fb8033001200341b7800b20020014839800100ae000c0e78503142207ec9d2803e806738e401b907501c6) (ReplayFast.packedGroup 6 0x28cc37380110102029c51c871700e602e482983e900de0d7c05940738102291403980ad93e6033c52540a780be28cc2b080a680df104402f8028808b01140f888371a79017e525830d148a017c513805b13e6033c040405f88620ed452588dd148a17741c58a1f015a28cc037805e815b15b4053406fa7c648cc176806e814f04441da8a4b0dce02bc513807b014e29141c7885b116a4c4451c809b0159029e11680a6815f02040578a4507d202ce4f983370c0d02be13b805b13e502b608883b51496289c0538a450bba0e2c50f93e31466216c24f91c92621029e6b08a3300f601f600895790c3205346dc832313f901ee2b686e7010227cc3f682d3066e3b2440e866f0ea2359203ac9f301021fb419b915480d727cc10f8a270d1201ac8ea8a33071e0b4c3a1406b93e601d496e838300d501d65138a33071e01ae10f8a270d124c441698ea880bf29144f98a2700be475447989e480bf27cc02f83370101017e02b8a41144e15a45228a4b0bba19e437288d710e622244008853103e01d4519807b13e6087c27f83830722272496e8a3900fa476c4f2806b22be029c6ae844509a2096412d816100bd01ee5228a4b144e01d40128a3280eb29042b486790dca21cc42393ac80e7016c525407186a62e1a037d24d1a6e089414e406d8cee20f202bc05700da1c1c375805680db01b443c807100ae01844dc8057119a01ba038d229015901be43c922900ea01cc6b5805700c221e43e089b912221a0c02b8223043602ca036c8790f8201b4a3a821b017d01b643c8843015e19fc9148d25122201ec036807100ea01bca26832305c651d4a3c822504363b3c2fe81970bb21bfc37080bb1fc63bd40d2844281771bfc9e8837d006102be43c87c100ae02ec4669475043602fc0578910817f1a0c05940bb815e26e2059c06f00e60a22057c05700ea01cc69491fc815b01d40398d6a81171b947d740858b124f9a041c2f3034d01ee3c9922f00f6505409b407b8f2648d403a8073198e353c44892571aa5015e03d950f00ea01cc4e7808300ae263c042885d1ad5015e03d808b137e020c02b408b939e349442f87d70116253a041c72d0e4a19d44e7808311ee01ec03a806f00e602b44df9149122a0cec6b582d3128d02b633a89cf010623dc03d807500de349442c885f10ba214c42287c51006227c05689150d1e25e42b88d452146127c10d8f0528ea16249b08932815b01bc039833b0519022e04188f700e201cc19c8332810b01ec39f807100ea209c0fa8f291341020e045808300f615fc0fb873f00ea01bc8ea851d131e25e44e780850ada19ec3fe8445088e127c1c78935137e076c8a493bd24021e4a045c915139e021443180f0810b01d40398f5a810701ec33983231266273c379807500e63eea03dcd9711b6020c03d8d971342157c038807500de00446ae88290f3a02144c7800923ae245447b833b03c2066a042c07b0106365c4d0807100ea357441388a1104620442c6855f099a1484276811528f2476449940839b2e26ca03dcd971366020c03d88f700ea01cc8eb898f00521b9c4e781111ad6214c4398085137e0fa448a8337129d021613b805b122901ee4d9856b00f624544e78085137e01d40398d510672253a042c01100ea55e430c8323032e24cc2e089ce810701d4037807312f2351c3fe88351ad6273a03dc683067615ac038806f00f6263c37387210f3a067408b88da80f700442b5807100de15d446d81e103361e7439086e51e8626fa02ac07b00c247f443c884300aa1a1c2fa80150436180c1c1801105c6004a03dc38d00ab00a434382730bea01843809475002251e4a26821b293e0454119820d00aa47b419b83d70e16442c43c86c5101e13b45d1805d87b2451202ac0290d0e23b2027c33d2179012e19e8a88807f1a6c45840258012004200cc6f3015d002e67b85991b86442407b40098056002401293f30105002600582250c12475c025839d07560e0c01f8c9f0056134c59c92cf27de25c4396872b00121bf402a95250fee3d3c27e8ce10b1246b48b985d91a32390c00c8061009e017455c8fb9153501766da88df049e145a027cc491486132456140199c7e074c10d86c70bfe44e4420881f106a013c00c8acb188e10dc2a2404f810a0ce403d40198d2e19aa004c00b044a012c1ce8b39075600fc26992cf0c921be430483ad00624fbc02791d70cb21be420485090a1e044c91f81c9023e00245208fc51479002e02583ad073a00ac29780831a7600ac297808300960e7459c91d700960eb464f800b28d23fe47ff80190056483429791d7193e0054027804b07560e0c6cb835d03f21b1c88e951f05aa035200cd1d701d9002e015852f120e475c02583ab007e327c26980ed05ca00541c1931b00ba0ff400586f90e1a1ca400c400b81be002a02ec0df002a4eec36786f90432053412b86590d52547c06a8cd721961cd2027d1d700960e7464f802b09a610041fd845d0a9e013c00a82f5120e14bc17c93bb01be1b3c37c8bd716720864134875717a1013e02583fb0a9e475c22e8401073a0eac01f8c9f07c600ac26982250c1245a4027899912e20bdc0568bd700ba0154646952480bb1924374849f00ba3524166834f05ae123c3d5923f0166022c06a951f112a23848158f6f1fea44ac29f9432811738fc3b4405da186)))) (q (q (ReplayFast.packedGroup 6 0xc8ca3a8115036a086c85191590d8a00a451b8c23187614b42764083811a01a42fa86eb0076266c32c80af0cfe01841719479064651d40418d79043602449bc40af811a01a43758b1f24b2310a034c0af01e602348fe887b01e200ec371932f00d23d7c5908e47066e1a6c4378c430022475482993b1184501a604691fd10fe1d4407880f7164230ec062801100d2414c60340f79ebe023207ac323000903ce05780f1011a2ebca588ae681e3233404640af811a3d7c61f408d811a00ec057930923aa4ea2057c0f116462ec419b80af1882087c0468c090d0a1b94169808b2336363c3e28441051d03c601d80f123ae3092078c0f116e21bcc0468c09015e31041c78513188d03c6a3a8c47007603d404680f3184a30240578c410bba0c8ca3c8115036a03c207ac0af1882023460480f3184a0e3c10d8b710de603d4420913f1b46311a07ac08d181202bc62086850c0503ce8eb803a81e3042479d40af815e08b44529475029a36e45b840af815e2c8c5d88c4704ba1a5c19b808d1c2e302416980e52752179c3378ec910ca3592057c6e701ca3092046c08d188209ec62386970076023462083e916461a0c34589a3015e176436a85bf184a2ec4373833704ba34fc9e38028815f2ec4008808d18821a2c30d821b188e00ec1f48b2320a614ec0a6408d807602345918bb1019e311a046c05b188d00ee6cb803a80db03cc026403b815e0044036803b0c3a327c141406d815e01b433f8c40807702bc046803b05a62c8a01dc03b015e01b462086e510e603c46048c470d2e0292079c11701b503c634785f9188d0236057806d188200ec07c88650d721a5c623406d81e601b4a93801080db03cc11680af007602340088619246219541418c25029a547c62386e700da19dc31b886504ae0c9c35c408d802203c407980af0076186407a808d184a0534373889681eb19dc3408c0681e702bc01d801101e62c8c55b806f05a60a0c61286e70bca0534829865118121f0c10d800c81e7023400840f19c6a2fd42b88aa2815f03c401d80af265e23b2057c0af01e203cc07a801120a601a207ac0af071a2a9a079c71b015e03c437591fd002221e40479259193e03f2057c0f101e602bc7d340f381e600ec47640f381e200ec38d86eb27921a0c58140f181ee00ec47680fb01e203cc347804127ea310a079c041180a2aca078c03b11da03ec8fe8879108603c400a821b21464c7a078c0f3007623b42ae80fb23fa21e4078868f01ea4fd407ec03b156a33bc61140f5802212dc34788ad0dfe0b8c07a829b0f960e9c11f86d704c210aa07dc011119a00ec07b88ed240a327c55340f7802603ce07888cd0076049c5b78bab00221e0c3238e0701e623b49028199154d03ce3318c3e81e3233437580f1024e2eac558853d187200440048c210a3e010ca7240f1919a1b8c8fe887901e22eac558853d002651da078c011007619fc4768029193e074a047cfa7193e114a034d32f00d20b4ca58808f188500ee07b83390076365c5d8403b81ee0ce401d8bab01e6049ca3a80f1175d03de01d8ab11b2e2adc09391fd28ea21e410d884321462ad201dc0f7119a08b407d833900762ada07dc03b176103de0798a5706722b9a079c337067629ea078d1fd10f2210c10d90a31756233457340ed8cf2177407d947480d33d7c5904013a8ea08b47909475045a0894a3c944d00d200c4076837505c60044009812e81db51d4112944d00d200c4076832328f20b8c1878b8e81db51d4112822d1b2e0c8ca2682e30cb235e475b4069a8ea08b4112832328f2513433a82e3020238fc1049191061e1a94a988eb7238e50d44d2833f0c5a07ec03440e580de004206fc697186d0116290804481a315e4347809908460e6c23740458b1a0112066c59526cd02962ee80a4818313342c685b7130102fe01a851f1c7902ee15e878c8167098c4ce40418d36176c33f8041011e092c8f640678afa019c8a440afa9624c7a02bc0570e9502b660e8b0d04ba2e6a002c6510009029e9cc82f8813f134c6404081861e3ada03ece75020901ee5628c4b0b522efa03ac307021618ca039cee72abe197a037d527061a01bc7058eb9122e23e44d1897b04ea252a037cd6709a60494613812d1a860eac6d48c9f019a480c9058941132e0f4c1c084030f5612243a085a50a3101ae34b8aca80bf027c4018d46809b017c513806f148a1b9402689f300d6087c12289e4809b017c513806f148a1a14008808111ba01cc4fe944d064651d4a3c822500ea099c0da8a3313ca44841c78339009901d603989fd28ea086c0378a4500be4c44a178a4a80e70ed4379806f148a017c51386850102423c45b889b262201cc2ee8a4a80e7210c37288710baa331426583831b5228ca037c08100fa27cc039814d06be01ba039c05f144e01f44f98689002201cc1888a3314960ed403d4073802201f44f982d300be289c34488dd043608a40398a330dce15b403a8a4a80e7194490889871a41017e008805f148a414c0a6807313e608b4a3a8db913f901ce008805f148a414c0a6835f010201be467886524524cfc525405f810202b433f86e500be2794040868f00de086ca3a89fd0de637bc51c857708c2292a037c08100be279419c80a700de01ca053c68f0102017c4f28339002206646b8828300e74e2c525405f80be) (q (ReplayFast.packedGroup 6 0x134c00b80010aba159401d804f25da25c4005953c809f0e340204043805e005c0008aea8083000400b802f15d6010c017804111da005c01780010ade00f2020c0010081010e017931680832c4ca588c2e807b2b0ca588a5a805f005c00086e323fa21e47af8ac3004a30bc2b7804328ee2ef200dc57900461a3c04c8f1b01e2034466580eb00e1005e000801723fa21fc3a886eb005e008400880011ebe26ec624803d28ea51e4a268b4f1486089408a8121019630bc0218709003600ec60a82a3094e4c94629403da3fa21dc89f800116f6476410994490b12314c01d83d90dfa4b22017c001060a00bc1698f5f165d00be8fe8877227e4c5c8f486eb0002145c3b48c49021e16ac47640179ebe2ef200ac2310445000603080010056018401791fd10f2203c4218041002e005400b91fd10f2210c01e821b21462e62020c40501b500f600b802f23fa21e442180ed28ea086c0289479022a00041128323289a0b8c2fa8e3f23fa21e4421821b0bfa176440786e312e6010460c86ff203600ecaa490b7181e06d454f402f805e0b8c00092470cfe47f443c8843004651d410d8225214617f42ec898b1d6d00be00b867f23fa21e442186e3002a086c851802f261a20f2017c017002a47f443c88430436428c38f8054804f2d9401d401780c2005c0088c9f000201a4013801b202a51e200dc39b005a161404c80d1276e00f41bf801b005e0b8c0404027805e327c171868f05f2405404c944a802f01848fe88791086009c000868f009e35c4008804f096e15f40008c9f00c201a403c80af00f6025c018868f002e119c8d891952005005e00880170001013e0008011193e0184034807900f6025c00b80010022327c030806900f202bc03d8097006200040498011193e1a3c02f87170aee51d4a3c8323252e37dc02791732902163a03dc0010022327c030806900f202bc347944b00f63c3c041857700bf00ec0148703000247f443c94790026017c476865706720f5a041c68f219e11c404884b90646012c4c4407b800208ac00b801080f30c8c0d340698022327c000868f00f201dc0dc8ba928f23fac064916080bf04544078de300ab2e94aa68aaa802f005c097862a800301848fe887910860004013c0552145000633f802700c247f443c884305fa17d43819475289a0c8c10d949f0466387491b8603000207f410680b3214e196402f87b10fde080c85391fd10fe1d4445390a907ca18c4850405fa3fa21e4421923710fe1d443da82fd047a0b4404f938e80ab086ca3a40538aa600ea013c05500c247f443b913f0bea0044a3a944d00a6539c119833f067a009c4c688ef06461cfc774911f28b1014e39f947506460b8c1ac949f29ce0c64998901c80a31a1420a4023861e008c09b403d85e612a2011c3450686131c0b18c7d064632ba010c0230d4e46640ed857f002207dc6cb8021046a14744d3803d002a01348e4898d058a1e3a01ec023007a008439f857f125900f601086a703ee1cfc0b6805102c631f405d8e050eae3ba2011c011134e15fc2a191990b3e034a00ec019285e05da00cc019007600445df804d003a2b142b2833902ce014c02f8b7d0de60b7493087d10faa1f243cd91b9060200f40a6813118620f6428c85890045017e008870105c651e41919475289a2d447f28ce91c1201a40a787871eed014e5df80190076007456281670022312c03d80e116fa30c43809479064651d4a26806916a233a200ec01900a600748974053803200ec00891d718621584a398bbf00be0c8c5be86f300a61cfc04d81f711762cc4aa98337253d014e5df82dd0de6006401d8c310ac2312c05e805280bf006401d91d7186215842a18c4b00be011407140538e9e36bc0a2880d1ea9006600c8ac50e2e00445df89c109b603cc5be8701280e0b8ca3c832328ea51341068083190201344ad8c3128e61e1c18f8013284e15bc0299477189602f42fb40f381e603ee6dc814c81e72efc16e84db00224e043a781310311011e17e80470299006600c91d71106312c02f8a448033026c62580f3182e09bc25391d71862013462b80bd01f651e400c8b7c81f715a434b811529c22194436880f245220ec2768efd0d8a25b404240f79b721cdc3d4814c81e715e438b89c101323c6c347801101e20344079835101d62e1a079c7171e3627041a980f1802203440d3409b802203c404d947516fa36e45b2814c81e300748ea851d01c730c401d8c57182e1cd477f80e280bf2cc402f80f3158a4b7c618811703c20cec2d380bd0ace51cc07080f10e4200ec2c4879d23be49c2079cbbf25be30c42b3947316620cdc439888910a644fc96f85a718ae0e8434b8d6b1f2a10342c493e7225d017eaa98c171862159ca398b3100be2b14043833b0375017e07994732aa62efc6188567166216242d3912f0af2369c0ae833710de204444487cd27ce103460b80bd00be2a3c03f81df1d4e045427686c9066103ce59894730b4e02f460b8bbf066e105a078c33b05bd02be1129086813f0abc15a8252812312c4210408d8db60c0a041c701223601a6004809e80bb15dc01dcd970075012616e8048807701a401d8041011900ee008808d00d201842fa808300765134a3a805d0be208ca02ec6ff289a51d4124805c807701a433f808d00c247f443c880f10861bac01d8b4f28f2) (ReplayFast.packedGroup 6 0x6c37986190032012c2178069071e144c009404b80221b6408a947905ee061c36c81150096028c17b404b801e3d1c0af8d970e4e1cfc0b6818300d64bc493e80bb131a4b4c2e9400fa33204540fb873f001e0d749aa91c903ee15fc0d981d50e7e185c31f93c703d631ba007d355239203bc39f857f03ee185c0d981d50042269c025800f096e07ac6c5400f801e150a070c53902e1037e29c842c8077155401d40db8ab200ea06ac5990075034e270803a81a3138c01d40cb8af200ea064c5730075031626d803a817f1c5c01d408d92261b5c046409989ca0262037c4a500dd02660148561012335c401d4087914a027a041c8a50031002e005808309de0262041c38d0017020c00c800b010d020e00980bf043e020c030856f00a9020e043808301221c5c21740bf81221c5c04380830d2e428c4218865119e02fc2b7842f00c102fe21780548017020ca53800b0121020e041838d005102f681880128167038402640018002037a023c001008d00660008018815b000407240a9800202b2037c00100dd01ae000806a809b000402640a18002044204fc0010299026e00082748133000430e409580024caa049c00106ad02460008282811f00041ad408b80020932043c00122410216000951e810700049774081800225ea03dc00117fd01e60008b6280e70004586407180023042036c00112e901a60008aa080c7000455f40618002298202fc00116d901560008b18809f0004595404580022de2021c001173501060008af0807b00045a4403780022e9a01ac00112a10096000894c8047000456f401d80022a1200dc00114e500560008aac8027000400e801300762f1400d8acb002a31440178025186e1b9c0118def1701008e000801d002a31440178bc5002600ec00d8acb02ce0ce400889d11f9a1624a3a944d28f208947a58912802b0004009803b00362b2c2b28011178a00742d38009186e1b9c00a401b80020044009803b003a00840118c510abe013400d8c1d094e00d4a3c8b4f022a30dca5a864a806b000400e802118a2008c008804d00363074253801300762e043798db90762053497494b4805f000401780670a4900be000944e80370004009803b003a10bc64f8c51005230dc02280e11595004e0008bc500362b2c19c80250a4630dc3738717003a004c439888f108e205400a873f085e15cc60e8fc700da006200ac0010026004400e8015005e1864a8f40138002004400e85250026186407d8b80805f00040088acb003a005481b822d28ea2e0200dc001003a2744017801b002100be000801d0042314460e84a7260e00940148c3713a20134a5a8011005e00d427584f30d860454a3c80f7170100d60008c511026203c400883710aa3bf42068084805f00041c1838f003208b430c85ed02d201ca012c025003b000459b8bc5066e004400e8acb005e01bc61b85230dce00f460e82450bca086c0a6800d8ca20032017c001166e00640178e2f029900be000801d13a200bca3a944d28f20c8c17194e71bbe04bc1878940805f00bc00e801100022d9406a401d80020074008803500de00a401e932b006d00f6000801100de30dc3738b37178a0cdc82985e5029900de0008011006a01bc61b86e7003a314459b8bc5066e00a44398751018a307201ac01d005f000459b8019043e1b9496f8c5100222f1419b82d31c5e05340548c1d193e00a443981b10c0e1ed4156401d803a4724000932323aa30dc3738011166e2f1419b84b7097a30741ea856d02ba1794050814d01ea2e0200ec00123aa004459b801925be087c8e4849f096e0b4c00e8ea8802f08ec6a0401580022b2c19c852b0032022c3ce86e518a2005461b8009193e2cdc60e84ef010e112401d838302ce4be46954015800214ac56583390032025440f8c5109ca080401d8017005e1bf41ec801503c20132017c0010a562b2c19c801901f2226c780814c802f0004a5a804c802b136c23585890a21001e0008697166d000600a8001061a001c00a8001184e0042003c6eb002a001c00b8011193e074c98c802f2489005600a81730001007e114935a802b005400380291f8a005c8a391fd08b221dc2eb913f29621a5c8478ada802b001c8fe8881107621e4410880f0052000437188cd002a0b8c1919479022a00f401a883d006e010400f806300750106381948b066e0f5a00fc011000a47f443b913f10f2203c6f1801f007100dea3c803d0242000419180150446001c2c28dbd1a8600da01ac121002a2334008867526323cc401a80bf1c7a03041d48da11a8600ec2118380807b00440008323000a51e408a822304520054466800723fa21e440780290dc600bc41e93191e6202fc71e8de309da00ec26587171a361992017cf5f2801001e00b8305000200441118015005e00f400385731ae2183c2cc8cf717c635ba01ec0012a120042003c6eb00020c1400b8007002200540179319248a00f419d8e4729624d3456386930d5500f601d8001060a005c0038011002a00bc98c86eb248a47f443b913f1b46297c32d8fed13e100be39f868b07523c3c91d88ba800f088c10d80110e7e47f443f87b5005e1a2c35291f5000e4e5c047402f8aba00447a185c329624c3200bc8cd0001002e00884b70ae616646b740018002005c017803d0016010c020802f11da0e34583400b8082))) (q (ReplayFast.packedGroup 6 0xa439f81f70e32003c02a80930002033c024801900be0056a3a94790646082405580050b1642a2007c013002a003ca3a822d003251e408a82250436513400b80110d2e428c420913f20621ce401885890102023200ac00f28ea08b400c821b004a005c04a807b006e004c000942f00de0294033833900420052007c01b043608b400c800f004e017a007c00f003608b400c821b004f1bcc05e400f803608b400c821b002e004403c838f00a22124421881510ca009c022800f005600ba013c9310025006e00b802d114a00640138079007a004c02f838f0ada216c85784a706720114010801a804f02840168033007200844528019004a005c0088095007e004caae8026807f002c0349037008500e6010800b004a025400a8001206e00da019c6f3002e00cc03d80670002025445b4033805a229400c801700660284036807100521bcc04a804300720b74847880f059622dc44e8239046e128c25687c9009a030c1808d83026a03fc1c3839300ad00ce01680330077028401cc89b211d00ce4528019071e00a400880952932045405840318d821b0c05b402d802e027c017802d003236e4022805f007e01e2016c02f0052027c00b8095009a02146dc80450fba01e4253853703c201fc00d4025802e1b9c35f947300f608b445280ad28ea027c01c805f0d3628a200bc68f004a1b9ca39822d114a51d404f808f00fa1aa400b805e804b0094206805b015e00cc02e803b008e01dc0258031005a034c048403180623dd4068804e8097011c03b805b015e00ec019805d00261a5c012840d0022086c1168019009610ac1c1839b0c0200c442080d1227e014c2c48738809708b400c821b0026127ca1740478066004c012840d00b602bc347944b008e086c116849f285e006201dc68f04561a7a019c0130d2e0094206805b006610bc7a3890510c100ce0098033043608b400c869700b6002c34785f92716227c01d858d0e7100ee04e833900c500ce0098025081a016c057868f00220a94a25809700661b7425d8d62806751d402d868f05f201340978107020200cc01d80cd003100ee00888a50fe2027c36792ff04760192019c01b007a0114aa7805e804b016c00580950066004c34b8025067221cc4b788530032339404340258026009402e805b00220254062804b0b1200ec681933d25aa027a025c697012a4b0404f88a5003217746c9885704361bcca3a803c8067016c009806b0066006ca3a821b045a364c00c40339b721bcc04f80330105009602d868f00220254012804b016610bc25b857d0032004c0358d930146086c166824b026e51d404487748097018c4938012804b016c0058095009602cc00c80130bba1a5c4b793910672216442e9229006e0094422882710ca2424851901f0d72209406c83870726087423c80e905a205840b280568097002c04a804b007200dc2c6833922ba01d2025c04b06720182025c0951112012c40f816700b1016e02d801280ff1a6c37891c129c216242c68865019603143ff8053081a111442a807f07061a8a05ac09d094e010a059c0110172414c04286bc815b229401740a7806e15b4021405b87d2016c00c40a395f23a3a050c6970025025633b801281233e6406d406f8bba01bc35b901f10ca10eca66406f887e10d2027c10301b5011e347805d08d900ae06b8026801300446cb80092a12011c048802b09a61f92004c0910056134c3f28d970012327c015809f00de00642ed869b1c5e013c0398a29004502464b8872709a64e946958d670012365c01580910dfa4fcc9cc890681230064372800b0706327c04a809f20be211c0458872805700ac04884a500210246056802b8e0200ac2698091025a51d4a088c8081231c0401584d305c625c46958727014d01d606c854502ce0052033c4a700710186059809c80b3027480580368097158484440078142001c35c40338d2e368c9159390805f011c34680610066012c15280dd01460a8412b80470d1a02440338021001e00bc04f80130bc6002c34686a9010a01d4336806900f6010c42986e700b1028e01980470d1a012c15280dd01220184010800b00ce003c166802f22fa01d4042806900f6010c35c86e70c7501d600980e1010a104c7b280af05b50186023859d045a00cc25a804700ce1a3439f86a900c21b542f58d230192037c0ad4061896a1a34773861b2a660db41cf849d01be0322019c65f0065012e11680468067011c04286a9018e08b41918032808f196400780850d5243e47b7832305e600ca007c0611b2e013408a800f008e522417b834502a5011e00780610022365c358804b022a51e402f81d7028604348c280a2801f01840088d970d62012c08a947900be01340078047069e052403a863305f204348c2809f1cea08ec83f81551c75011ea3c804700bd003e03080111b2e1ac40258115001e51e402f86f3002a1cfc45d85cf0ba20d7403d849f01920b3434080371b7237bc35d809f28e61a4c32890ac80c31ac40088d9700960454a3c805f1b72027c2c4805f0de602d417c821b003e00648ba8012808f0bdc05a80468097012c37380111b2e003c08a9479009a045c00d80610116007416e86f300161a0c43785e5253e1f2404f8589060204c4846404b9b2e003c08a9479009a045c00d804b014736e404f404b822a003c0088d9728f2) (q (ReplayFast.packedGroup 4 0x3c003808b0002025496b400b80060b8c191800f000e4a9a001c00b001e000c00c800d0046033c009400d801e001c04580010006006407c803a8007000c04f800d0021000e34d8002800f002c000800f00261a5c003947528f20c8c10d81150a86005c00c801500aa522c81892cb2145005e104832328ea004400780050d5242a46be809b01cd001e00986970022000c04f80070032003600f800c800f004c34b800b0002003c00a80230de60b7417f908f2062227c1258751000d000e0058001001e36e4011805f066e000a00ac3370bdd002e000800f0026010413b80190016027400a80b30086004c00891c90a860f848cc8323013e035431e803c802b003c020800100261a5c01b86e710660072005c0130d2e00dc3738001001e02540058865107a022c00986970b4e002c436883b000200dc373809510ca20f491487ff001e01040268521002a010c05a93331dfa032c062858900a610346a2827f1ad5005601b800f008200040098277003201342908697001621b441d886710a22194410880f006a0044829868b013e0304a5d80bf007a51d419180e68017003c02082d3012a1ae2000c029000200449d9800a800300a439f800b03ee004438c800f014e004c00080990ada1a4403980a90d2e012400a80788003004c008800b014e) (ReplayFast.packedGroup 1 0x6cb80090022003c00183230016001404f869b00021b9c6bd80551a9632a41698d588003000c00883230016001404f869b0de2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41172 : (runProg 6 (evenMask 217) (s41172,get4 s41172 0) p41172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h56 h63 h64 h68 h76 h84 h90 h93 h94 h96 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R Z7413 u28 28),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R (R Z4815 u76 76) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1856,Z5725,Z1856,Z1856⟩,⟨Z2585,(R (R Z6762 u52 52) u68 68),Z2585,Z2585⟩⟩,⟨⟨Z261,Z3863,Z7605,Z261⟩,⟨Z1086,(R Z4974 u93 93),Z1086,Z1086⟩,⟨(R u7 Z1993 7),(R Z6020 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6864 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4212,(R (R Z7796 u31 31) u52 52),(R u65 Z415 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5258,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6305,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7012 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z652,Z4562,Z652,Z652⟩,⟨Z1706,(R Z5504 u117 117),Z1706,Z1706⟩,⟨(R u126 Z2391 126),(R Z6576 u31 31),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,Z7189,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R Z7466 u52 52),(R u65 Z26 65)⟩,⟨(R u20 Z880 20),(R Z4849 u76 76),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1899,Z5762,Z1899,Z1899⟩,⟨Z2632,(R (R Z6791 u52 52) u68 68),Z2632,Z2632⟩⟩,⟨⟨Z297,Z3885,(R Z7645 u28 28),Z297⟩,⟨(R Z1124 u94 94),Z5010,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2032,Z6080,Z2032,Z2032⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6891 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u90 Z472 90),Z4330,(R Z7827 u108 108),(R u90 Z472 90)⟩,⟨Z1392,(R Z5288 u117 117),Z1392,Z1392⟩,⟨Z2255,Z6372,Z2255,Z2255⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7059 u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z679,Z4643,Z679,Z679⟩,⟨Z1743,(R Z5545 u93 93),Z1743,Z1743⟩,⟨(R u107 Z2438 107),(R Z6660 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3470,(R Z7254 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R Z7512 u28 28),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R Z4887 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,Z5826,Z1937,Z1937⟩,⟨Z2659,(R Z6813 u68 68),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z324 71),(R Z4018 u76 76),(R (R Z7701 u31 31) u108 108),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),Z5042,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2078,Z6176,Z2078,Z2078⟩,⟨(R u57 Z2939 57),Z6925,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4396 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5424 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2316 u61 61),Z6445,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3318,(R Z7097 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),Z4688,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1763,(R (R Z5577 u93 93) u117 117),Z1763,Z1763⟩,⟨Z2484,(R Z6723 u68 68),Z2484,Z2484⟩,⟨Z3528,(R Z7298 u31 31),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R Z7568 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,Z4935,Z1044,Z1044⟩,⟨Z1966,(R Z5956 u68 68),Z1966,Z1966⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6840 u28 28) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4056,(R Z7749 u28 28),(R u7 Z340 7)⟩,⟨(R u57 Z1254 57),(R Z5223 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),Z6244,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6976,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z603,Z4495,Z603,Z603⟩,⟨Z1659,(R Z5460 u117 117),Z1659,Z1659⟩,⟨(R u62 Z2354 62),Z6508,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,(R Z7154 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z771,(R Z4745 u76 76),Z771,Z771⟩,⟨Z1814,Z5681,Z1814,Z1814⟩,⟨(R u57 Z2516 57),(R (R Z6744 u68 68) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3635,(R Z7355 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R Z7421 u52 52),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z4820 u76 76) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5730,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2592,(R (R Z6769 u28 28) u68 68),Z2592,Z2592⟩⟩,⟨⟨Z268,Z3873,(R Z7614 u108 108),Z268⟩,⟨Z1099,Z4992,Z1099,Z1099⟩,⟨(R u71 Z2007 71),Z6036,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2792 62),(R (R Z6872 u52 52) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4228,(R Z7801 u52 52),(R u65 Z424 65)⟩,⟨Z1372,Z5263,Z1372,Z1372⟩,⟨(R u107 Z2232 107),Z6320,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7038,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z656,Z4571,Z656,Z656⟩,⟨Z1723,(R Z5525 u93 93),Z1723,Z1723⟩,⟨Z2401,(R Z6592 u31 31),Z2401,Z2401⟩,⟨Z3437,(R Z7200 u52 52),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R Z7486 u52 52),(R u65 Z30 65)⟩,⟨(R u90 Z899 90),(R Z4860 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1920 u117 117),Z5769,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2640,(R (R Z6797 u31 31) u68 68),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z306 7),Z3914,(R Z7651 u28 28),(R u7 Z306 7)⟩,⟨Z1129,Z5016,Z1129,Z1129⟩,⟨Z2045,Z6104,Z2045,Z2045⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6897 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z484,Z4344,(R Z7840 u52 52),Z484⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5294 u117 117),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2259,Z6400,Z2259,Z2259⟩,⟨(R u126 Z3201 126),Z7068,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z689,Z4654,Z689,Z689⟩,⟨Z1750,(R Z5559 u93 93),Z1750,Z1750⟩,⟨Z2455,Z6688,Z2455,Z2455⟩,⟨Z3495,(R (R Z7261 u31 31) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R Z7520 u52 52),(R u65 Z68 65)⟩,⟨Z969,(R Z4896 u76 76),Z969,Z969⟩,⟨Z1950,(R Z5839 u117 117),Z1950,Z1950⟩,⟨Z2663,(R Z6818 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z328 71),(R Z4028 u76 76),Z7713,(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),Z5049,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u120 120),Z6192,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2947 57),Z6934,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z550,(R (R Z4406 u93 93) u117 117),Z550,Z550⟩,⟨(R u96 Z1640 96),(R Z5429 u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2323,(R Z6460 u31 31),Z2323,Z2323⟩,⟨Z3322,(R Z7105 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z733 71),Z4703,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1787 u43 43),Z5655,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2495,(R Z6731 u68 68),Z2495,Z2495⟩,⟨Z3575,Z7309,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3829,(R Z7584 u108 108),(R u20 Z161 20)⟩,⟨Z1050,Z4956,Z1050,Z1050⟩,⟨Z1972,(R Z5972 u68 68),Z1972,Z1972⟩,⟨Z2735,(R (R (R Z6844 u28 28) u68 68) u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),Z4092,(R (R Z7755 u28 28) u108 108),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z5228 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,(R Z6256 u28 28),Z2151,Z2151⟩,⟨Z3018,(R Z6983 u31 31),Z3018,Z3018⟩⟩,⟨⟨Z615,Z4516,Z615,Z615⟩,⟨(R u1 Z1675 1),Z5468,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2362 62),(R Z6528 u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3376,(R Z7165 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R Z783 u32 32),(R Z4772 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1822,Z5691,Z1822,Z1822⟩,⟨(R u121 Z2535 121),(R Z6749 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,(R (R Z7360 u28 28) u52 52),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z7442 u52 52),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z4838 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,Z5736,Z1876,Z1876⟩,⟨Z2602,(R (R Z6775 u68 68) u108 108),Z2602,Z2602⟩⟩,⟨⟨Z288,Z3877,(R Z7625 u52 52),Z288⟩,⟨Z1103,(R Z4998 u117 117),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6052,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R (R Z6879 u52 52) u68 68) u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4239 u117 117),(R Z7810 u52 52),(R u65 Z431 65)⟩,⟨Z1376,Z5270,Z1376,Z1376⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6336 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7044 u31 31),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z667,Z4584,Z667,Z667⟩,⟨Z1731,(R Z5534 u93 93),Z1731,Z1731⟩,⟨(R u63 Z2411 63),Z6628,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3445,(R Z7217 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R Z7492 u31 31),(R u65 Z34 65)⟩,⟨(R u90 Z910 90),(R (R Z4864 u76 76) u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨Z2645,(R Z6801 u68 68),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z315 7),(R Z3990 u76 76),(R Z7665 u52 52),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5030,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,Z6128,Z2057,Z2057⟩,⟨(R (R Z2876 u120 120) u127 127),Z6906,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z493,Z4362,(R (R Z7849 u52 52) u108 108),Z493⟩,⟨(R (R Z1470 u31 31) u61 61),Z5301,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2264 u43 43),(R Z6412 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u63 Z3228 63),(R Z7073 u31 31),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z699 u94 94),Z4666,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1755,(R Z5564 u93 93),Z1755,Z1755⟩,⟨Z2463,(R Z6713 u68 68),Z2463,Z2463⟩,⟨Z3506,Z7275,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3787,(R (R Z7535 u31 31) u108 108),(R Z87 u68 68)⟩,⟨(R u20 Z982 20),Z4925,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1954,(R Z5848 u117 117),Z1954,Z1954⟩,⟨Z2695,(R (R Z6827 u52 52) u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4034 u76 76) u117 117),(R (R Z7728 u52 52) u108 108),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5211,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u57 Z2102 57),Z6208,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2956 121),(R Z6942 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z557,(R Z4416 u93 93),Z557,Z557⟩,⟨(R u96 Z1650 96),Z5447,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2336,Z6476,Z2336,Z2336⟩,⟨Z3335,(R (R Z7133 u28 28) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z742 71),(R Z4716 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1791 u43 43),(R Z5659 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2503 u108 108),(R Z6735 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3593,(R Z7322 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,(R Z7590 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4962 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1976,(R Z5988 u68 68),Z1976,Z1976⟩,⟨(R Z2744 u61 61),(R (R (R Z6854 u31 31) u52 52) u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4105 u117 117),(R Z7762 u28 28),(R u71 Z368 71)⟩,⟨(R u90 Z1322 90),(R Z5233 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2161,Z6272,Z2161,Z2161⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6992 u28 28) u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z625,Z4535,Z625,Z625⟩,⟨(R u65 Z1692 65),Z5486,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2368 62),(R Z6548 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3385,Z7173,Z3385,Z3385⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4780 u76 76) u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1829,Z5700,Z1829,Z1829⟩,⟨(R u121 Z2548 121),(R Z6753 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3653,(R Z7379 u108 108),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,(R Z7452 u28 28),(R u65 Z22 65)⟩,⟨Z859,(R Z4843 u76 76),Z859,Z859⟩,⟨Z1893,(R Z5743 u117 117),Z1893,Z1893⟩,⟨(R Z2610 u122 122),(R (R Z6783 u28 28) u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z293,Z3881,(R Z7633 u28 28),Z293⟩,⟨Z1115,Z5005,Z1115,Z1115⟩,⟨(R u71 Z2022 71),(R Z6064 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u56 Z2829 56),Z6887,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4316 u93 93),(R Z7821 u52 52),(R Z461 u26 26)⟩,⟨Z1388,Z5275,Z1388,Z1388⟩,⟨(R (R u107 Z2240 107) u108 108),Z6356,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u62 Z3189 62),Z7053,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z675,Z4631,Z675,Z675⟩,⟨Z1736,(R (R Z5538 u93 93) u117 117),Z1736,Z1736⟩,⟨(R u107 Z2428 107),Z6644,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3454,Z7227,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,Z7501,(R u1 Z39 1)⟩,⟨(R u20 Z922 20),(R Z4881 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1928,Z5817,Z1928,Z1928⟩,⟨Z2651,(R (R Z6808 u28 28) u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),(R Z4006 u76 76),(R (R Z7693 u28 28) u108 108),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z5036,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2069,Z6152,Z2069,Z2069⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6920,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4382 u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u62 Z1510 62),(R Z5419 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2295,Z6428,Z2295,Z2295⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7080 u52 52),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4679 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1759,(R Z5570 u93 93),Z1759,Z1759⟩,⟨(R Z2477 u64 64),(R Z6718 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3519,Z7294,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R (R Z7562 u52 52) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1027,Z4930,Z1027,Z1027⟩,⟨Z1961,(R Z5864 u117 117),Z1961,Z1961⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6834 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4042 u76 76),(R Z7742 u28 28),(R u7 Z336 7)⟩,⟨(R u96 Z1222 96),Z5216,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2119 121),Z6224,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),Z6959,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4484,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5454,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2346,(R Z6493 u28 28),Z2346,Z2346⟩,⟨Z3351,(R Z7148 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z749 71),(R Z4740 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1799 107),Z5666,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2507,(R Z6740 u68 68),Z2507,Z2507⟩,⟨Z3613,(R Z7333 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3859,(R Z7594 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z4969 u93 93),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z6004 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2777 62),(R (R Z6859 u68 68) u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4116,(R (R Z7768 u28 28) u52 52),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5252,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6292,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6997 u28 28) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z647,Z4547,Z647,Z647⟩,⟨(R u65 Z1700 65),Z5492,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2384 126),(R (R Z6564 u28 28) u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,(R Z7179 u31 31),Z3413,Z3413⟩⟩,⟨⟨(R u96 Z804 96),(R Z4806 u76 76),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1844 u52 52),Z5711,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2570,(R Z6757 u68 68),Z2570,Z2570⟩,⟨Z3665,Z7400,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z7416,(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R (R Z4816 u76 76) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5726,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2586 u52 52),(R Z6764 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z264,Z3864,(R Z7608 u108 108),Z264⟩,⟨Z1087,(R (R Z4975 u93 93) u117 117),Z1087,Z1087⟩,⟨(R u7 Z1995 7),(R (R Z6024 u52 52) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6865 u68 68) u108 108),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4216,Z7798,(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),Z5260,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2226 107),Z6308,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3071,Z7017,Z3071,Z3071⟩⟩,⟨⟨Z653,Z4564,Z653,Z653⟩,⟨Z1712,(R Z5521 u93 93),Z1712,Z1712⟩,⟨(R u126 Z2393 126),(R Z6580 u31 31),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,Z7191,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R Z7479 u108 108),(R u65 Z27 65)⟩,⟨(R Z889 u26 26),(R Z4852 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1902,(R Z5764 u117 117),Z1902,Z1902⟩,⟨Z2633,(R Z6794 u68 68),Z2633,Z2633⟩⟩,⟨⟨Z298,Z3886,(R Z7646 u28 28),Z298⟩,⟨(R Z1126 u94 94),Z5013,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u56 Z2038 56),Z6084,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u63 Z2836 63),(R Z6892 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z473,Z4332,(R (R Z7828 u52 52) u108 108),Z473⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5290,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2256,Z6376,Z2256,Z2256⟩,⟨(R u126 Z3195 126),Z7061,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z680,Z4644,Z680,Z680⟩,⟨Z1744,(R Z5546 u93 93),Z1744,Z1744⟩,⟨(R u107 Z2440 107),Z6664,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3471,(R (R Z7255 u28 28) u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R Z7513 u31 31),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R (R Z4890 u76 76) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1945,(R Z5828 u117 117),Z1945,Z1945⟩,⟨Z2660,(R (R Z6814 u68 68) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z325 71),(R Z4020 u76 76),Z7705,(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5043 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u120 120),Z6180,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2940 57),(R Z6928 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4400 u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 Z1637 96),(R Z5425 u93 93),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2318 u61 61),Z6448,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3319,(R Z7098 u31 31),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R Z4695 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1764,(R Z5579 u93 93),Z1764,Z1764⟩,⟨Z2488,(R Z6724 u68 68),Z2488,Z2488⟩,⟨Z3531,Z7300,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3826,(R Z7569 u31 31),(R u20 Z157 20)⟩,⟨Z1046,(R Z4952 u93 93),Z1046,Z1046⟩,⟨Z1968,(R Z5960 u68 68),Z1968,Z1968⟩,⟨Z2723,(R (R Z6841 u28 28) u68 68),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z341 7),Z4064,(R (R Z7750 u28 28) u108 108),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5224 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2128 121),Z6245,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6978 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z605,(R Z4500 u117 117),Z605,Z605⟩,⟨(R u1 Z1663 1),Z5462,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2356 62),Z6512,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,Z7155,Z3372,Z3372⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4747 u76 76) u117 117),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1818,(R Z5683 u117 117),Z1818,Z1818⟩,⟨(R u57 Z2518 57),(R Z6745 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,(R Z7356 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,Z7423,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z4821 u76 76) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5732,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2596,(R (R Z6770 u31 31) u68 68),Z2596,Z2596⟩⟩,⟨⟨Z269,Z3874,(R Z7616 u52 52),Z269⟩,⟨Z1100,Z4994,Z1100,Z1100⟩,⟨(R u71 Z2010 71),Z6041,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2815 126),(R (R Z6874 u68 68) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4233,(R Z7804 u108 108),(R u65 Z427 65)⟩,⟨Z1373,(R Z5264 u117 117),Z1373,Z1373⟩,⟨(R u107 Z2233 107),Z6324,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7040,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z657,(R Z4576 u117 117),Z657,Z657⟩,⟨Z1724,(R Z5526 u93 93),Z1724,Z1724⟩,⟨Z2403,(R (R Z6596 u31 31) u52 52),Z2403,Z2403⟩,⟨Z3439,Z7203,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R Z7488 u52 52),(R u65 Z31 65)⟩,⟨(R u90 Z907 90),(R Z4861 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1921 u117 117),(R Z5770 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2642,(R Z6798 u68 68),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z308 7),(R Z3974 u76 76),(R Z7654 u31 31),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R Z5017 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2047 56),Z6108,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6900,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z485 90),Z4348,(R Z7842 u52 52),(R u90 Z485 90)⟩,⟨Z1455,Z5296,Z1455,Z1455⟩,⟨Z2260,Z6404,Z2260,Z2260⟩,⟨(R u126 Z3202 126),Z7069,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z691,Z4655,Z691,Z691⟩,⟨Z1752,(R Z5560 u93 93),Z1752,Z1752⟩,⟨Z2456,(R Z6704 u52 52),Z2456,Z2456⟩,⟨Z3500,(R Z7264 u31 31),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R (R Z7522 u28 28) u31 31),(R u65 Z69 65)⟩,⟨(R u20 Z971 20),(R (R Z4899 u76 76) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1951,Z5841,Z1951,Z1951⟩,⟨Z2664,(R (R Z6819 u28 28) u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z329 71),(R Z4030 u76 76),(R Z7714 u108 108),(R u71 Z329 71)⟩,⟨Z1177,(R Z5052 u117 117),Z1177,Z1177⟩,⟨Z2083,(R Z6196 u28 28),Z2083,Z2083⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6937 u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z551,(R (R Z4408 u93 93) u117 117),Z551,Z551⟩,⟨(R u96 Z1641 96),Z5443,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2325,Z6464,Z2325,Z2325⟩,⟨Z3324,Z7107,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z736 71),Z4704,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,Z5656,Z1788,Z1788⟩,⟨Z2500,(R Z6732 u68 68),Z2500,Z2500⟩,⟨Z3579,(R Z7311 u31 31),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z163,Z3830,(R Z7586 u52 52),Z163⟩,⟨(R Z1072 u117 117),Z4958,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1973,(R Z5976 u68 68),Z1973,Z1973⟩,⟨(R Z2740 u61 61),(R (R (R Z6846 u28 28) u52 52) u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4096,(R (R Z7757 u28 28) u52 52),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),(R Z5229 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2157,(R Z6260 u31 31),Z2157,Z2157⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6988 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z618,Z4524,Z618,Z618⟩,⟨(R u1 Z1677 1),(R Z5469 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2364 62),Z6532,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3380,(R (R Z7168 u52 52) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z784 u32 32),(R Z4773 u76 76),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1823,(R Z5694 u117 117),Z1823,Z1823⟩,⟨(R u121 Z2541 121),(R Z6750 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R Z7365 u31 31),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R Z7446 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z4839 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5738,Z1879,Z1879⟩,⟨Z2605,(R Z6779 u68 68),Z2605,Z2605⟩⟩,⟨⟨Z289,Z3878,(R (R Z7628 u52 52) u108 108),Z289⟩,⟨Z1105,Z5000,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6056,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2825,(R (R Z6880 u68 68) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z436,(R Z4240 u117 117),(R Z7812 u108 108),Z436⟩,⟨Z1379,Z5271,Z1379,Z1379⟩,⟨(R (R u107 Z2237 107) u108 108),Z6340,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7046,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z669,Z4624,Z669,Z669⟩,⟨Z1732,(R Z5535 u93 93),Z1732,Z1732⟩,⟨(R u63 Z2415 63),Z6632,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3446,(R Z7218 u31 31),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7494,(R u1 Z36 1)⟩,⟨(R Z913 u84 84),(R Z4866 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,(R Z5779 u117 117),Z1925,Z1925⟩,⟨Z2646,(R (R Z6802 u68 68) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z316 7),(R Z3992 u76 76),(R Z7685 u52 52),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5031,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,(R Z6132 u28 28),Z2058,Z2058⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6913 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z496,Z4363,(R (R Z7851 u52 52) u108 108),Z496⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5303 u117 117),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R Z2266 u43 43),(R Z6416 u31 31),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7075,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),Z4667,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1756,(R Z5566 u93 93),Z1756,Z1756⟩,⟨Z2469,(R Z6715 u68 68),Z2469,Z2469⟩,⟨Z3510,(R Z7283 u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3789,Z7547,Z88⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4926,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1955,(R Z5853 u117 117),Z1955,Z1955⟩,⟨Z2700,(R (R Z6829 u28 28) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4035 u76 76) u117 117),(R Z7732 u52 52),(R u71 Z333 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5212,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6212,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2957 121),(R Z6950 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z559,Z4471,Z559,Z559⟩,⟨(R u96 Z1651 96),Z5448,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2342,Z6484,Z2342,Z2342⟩,⟨Z3337,(R (R Z7141 u31 31) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z745 71),(R Z4734 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1793 107),Z5661,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2504,(R Z6737 u68 68),Z2504,Z2504⟩,⟨Z3594,Z7324,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3839,(R Z7591 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z4964,Z1076,Z1076⟩,⟨Z1977,(R (R Z5992 u28 28) u68 68),Z1977,Z1977⟩,⟨(R Z2745 u61 61),(R Z6856 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4107 u117 117),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u71 Z369 71)⟩,⟨(R u90 Z1328 90),Z5247,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2162,Z6276,Z2162,Z2162⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6993 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z629,(R Z4540 u117 117),Z629,Z629⟩,⟨(R u65 Z1694 65),Z5488,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2377 126),(R Z6552 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3386,Z7174,Z3386,Z3386⟩⟩,⟨⟨(R u96 Z798 96),(R Z4782 u76 76),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1831,(R Z5703 u117 117),Z1831,Z1831⟩,⟨(R Z2556 u117 117),(R (R Z6754 u28 28) u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3654,(R (R Z7393 u52 52) u108 108),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R Z7454 u31 31),(R u65 Z23 65)⟩,⟨Z864,(R Z4844 u76 76),Z864,Z864⟩,⟨Z1894,Z5745,Z1894,Z1894⟩,⟨(R Z2611 u122 122),(R Z6785 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z294,Z3882,(R Z7634 u31 31),Z294⟩,⟨Z1118,Z5006,Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z6068 u31 31),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6888,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z462,Z4321,(R Z7823 u108 108),Z462⟩,⟨Z1389,Z5285,Z1389,Z1389⟩,⟨(R u107 Z2241 107),Z6360,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 Z3191 62),Z7054,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z676,Z4632,Z676,Z676⟩,⟨Z1739,(R Z5540 u93 93),Z1739,Z1739⟩,⟨Z2429,(R Z6648 u52 52),Z2429,Z2429⟩,⟨Z3456,Z7241,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R Z7503 u31 31),(R u1 Z40 1)⟩,⟨(R u20 Z926 20),(R Z4883 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1929,(R Z5819 u117 117),Z1929,Z1929⟩,⟨Z2655,(R (R Z6809 u31 31) u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z320 71),(R Z4008 u76 76),(R (R Z7695 u28 28) u52 52),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5037,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,Z6160,Z2071,Z2071⟩,⟨(R (R u56 Z2902 56) u64 64),Z6921,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4384 u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u62 Z1520 62),(R Z5420 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2299,Z6432,Z2299,Z2299⟩,⟨(R u126 Z3302 126),Z7081,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z705,(R Z4680 u117 117),Z705,Z705⟩,⟨Z1760,(R Z5572 u93 93),Z1760,Z1760⟩,⟨(R Z2478 u64 64),(R Z6719 u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3521,Z7295,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R Z7563 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1030,Z4931,Z1030,Z1030⟩,⟨Z1962,Z5886,Z1962,Z1962⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6835 u68 68) u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4043 u76 76),(R Z7743 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5217,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6232,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2961 121),(R Z6961 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4486,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5456,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2347,(R Z6496 u28 28),Z2347,Z2347⟩,⟨Z3352,Z7149,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z751 71),(R Z4741 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1802 107),(R Z5668 u117 117),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u57 Z2509 57),(R Z6741 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z7334 u31 31),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3860,(R (R Z7595 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1080,(R Z4971 u93 93),Z1080,Z1080⟩,⟨(R u7 Z1987 7),(R Z6008 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2780 62),(R (R Z6861 u52 52) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4196,(R Z7777 u31 31),(R u1 Z392 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5253,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6296,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u121 Z3048 121),(R (R Z6999 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z649 u93 93),Z4548,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1701 65),(R Z5495 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2386 126),(R Z6565 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,Z7181,Z3415,Z3415⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4809 u76 76) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1845,Z5712,Z1845,Z1845⟩,⟨(R Z2581 u52 52),(R Z6759 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3666,(R Z7407 u108 108),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,Z7418,(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R (R Z4818 u76 76) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1867 u68 68),Z5727,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2589,(R Z6765 u68 68),Z2589,Z2589⟩⟩,⟨⟨Z266,Z3866,(R Z7610 u52 52),Z266⟩,⟨Z1088,(R Z4977 u93 93),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z6028 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2789 62),(R (R Z6867 u52 52) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4221,(R Z7799 u108 108),(R u65 Z421 65)⟩,⟨(R Z1367 u31 31),Z5261,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u107 Z2228 107),(R Z6312 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7018 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z654,Z4568,Z654,Z654⟩,⟨Z1718,(R Z5522 u93 93),Z1718,Z1718⟩,⟨(R u126 Z2394 126),(R Z6584 u31 31),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z7192 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R Z7481 u52 52),(R u65 Z28 65)⟩,⟨(R u90 Z895 90),(R (R Z4855 u76 76) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1918 u117 117),Z5766,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2634 u52 52),(R Z6795 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3895 u76 76),(R (R Z7648 u28 28) u108 108),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),Z5014,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u56 Z2042 56),Z6092,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2837,Z6894,Z2837,Z2837⟩⟩,⟨⟨(R u90 Z476 90),Z4338,(R Z7829 u108 108),(R u90 Z476 90)⟩,⟨(R u90 Z1424 90),Z5292,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2257,Z6380,Z2257,Z2257⟩,⟨(R u126 Z3197 126),(R Z7064 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z683,Z4650,Z683,Z683⟩,⟨Z1746,(R (R Z5547 u93 93) u117 117),Z1746,Z1746⟩,⟨(R Z2451 u127 127),Z6672,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3472,(R Z7256 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,Z7515,(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z4892 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1948,Z5830,Z1948,Z1948⟩,⟨Z2661,(R (R Z6816 u52 52) u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z326 71),(R Z4022 u76 76),(R Z7708 u108 108),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),Z5045,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u120 120),Z6184,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2945 57),Z6932,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z547,(R Z4402 u93 93),Z547,Z547⟩,⟨(R u96 Z1638 96),(R Z5426 u93 93),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2319 u61 61),Z6452,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3320,Z7102,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z720 7),(R Z4696 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R (R Z5582 u93 93) u117 117),Z1765,Z1765⟩,⟨Z2489,(R (R Z6727 u68 68) u108 108),Z2489,Z2489⟩,⟨Z3534,(R Z7303 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3827,(R Z7578 u28 28),(R u20 Z158 20)⟩,⟨Z1047,Z4954,Z1047,Z1047⟩,⟨Z1969,(R Z5964 u68 68),Z1969,Z1969⟩,⟨Z2725,(R (R Z6842 u28 28) u68 68),Z2725,Z2725⟩⟩,⟨⟨(R u7 Z342 7),(R Z4068 u93 93),(R (R Z7752 u28 28) u52 52),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5225 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2136,Z6248,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6980 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z606,Z4506,Z606,Z606⟩,⟨(R u1 Z1666 1),Z5466,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2358 62),Z6516,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3373,Z7162,Z3373,Z3373⟩⟩,⟨⟨Z780,(R Z4749 u76 76),Z780,Z780⟩,⟨Z1819,Z5685,Z1819,Z1819⟩,⟨(R u57 Z2524 57),(R (R Z6746 u52 52) u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3642,(R (R Z7358 u28 28) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,Z7437,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨Z2598,(R Z6771 u68 68),Z2598,Z2598⟩⟩,⟨⟨Z270,Z3875,(R Z7621 u52 52),Z270⟩,⟨Z1101,Z4995,Z1101,Z1101⟩,⟨(R u71 Z2012 71),Z6044,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2816 126),(R (R Z6876 u52 52) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4234,(R Z7806 u52 52),(R u65 Z428 65)⟩,⟨Z1374,Z5266,Z1374,Z1374⟩,⟨(R u107 Z2234 107),Z6328,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7042,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z663,Z4582,Z663,Z663⟩,⟨Z1726,(R (R Z5528 u93 93) u117 117),Z1726,Z1726⟩,⟨(R u63 Z2404 63),(R Z6600 u31 31),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3441,Z7204,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,Z7489,(R u65 Z32 65)⟩,⟨(R u90 Z908 90),(R Z4862 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1922 u117 117),Z5772,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2643,(R Z6799 u68 68),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z309 7),(R Z3976 u76 76),(R Z7659 u31 31),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),Z5019,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2050 56),Z6112,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6903,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4354 u117 117),(R (R Z7844 u52 52) u108 108),(R u90 Z486 90)⟩,⟨Z1464,Z5298,Z1464,Z1464⟩,⟨Z2261,Z6408,Z2261,Z2261⟩,⟨(R u126 Z3207 126),Z7070,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z693,(R Z4658 u117 117),Z693,Z693⟩,⟨Z1753,(R Z5561 u93 93),Z1753,Z1753⟩,⟨Z2459,Z6708,Z2459,Z2459⟩,⟨Z3501,(R Z7268 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R (R Z7527 u28 28) u108 108),(R u65 Z70 65)⟩,⟨(R u20 Z973 20),Z4922,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1952,(R Z5843 u117 117),Z1952,Z1952⟩,⟨Z2665,(R (R Z6820 u31 31) u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z330 71),(R Z4031 u76 76),(R Z7716 u52 52),(R u71 Z330 71)⟩,⟨Z1182,(R Z5208 u93 93),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z6200 u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z6939,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z553,(R Z4413 u93 93),Z553,Z553⟩,⟨(R u96 Z1642 96),Z5444,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2332,Z6468,Z2332,Z2332⟩,⟨Z3328,(R Z7126 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z739 71),(R Z4714 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1789 u43 43),Z5657,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2501 u108 108),(R Z6733 u68 68),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3589,Z7312,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z194,Z3831,(R (R Z7588 u28 28) u31 31),Z194⟩,⟨(R (R Z1073 u93 93) u117 117),Z4959,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1974,(R Z5980 u68 68),Z1974,Z1974⟩,⟨(R Z2741 u61 61),(R (R Z6847 u28 28) u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4100,(R (R Z7759 u28 28) u108 108),(R u71 Z363 71)⟩,⟨(R u90 Z1316 90),(R Z5230 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2159,Z6264,Z2159,Z2159⟩,⟨(R u57 Z3020 57),(R Z6990 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z620,Z4528,Z620,Z620⟩,⟨(R u1 Z1678 1),Z5471,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2365 62),(R (R Z6536 u28 28) u31 31),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3382,(R Z7169 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u96 Z787 96),(R Z4774 u76 76),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1825,Z5696,Z1825,Z1825⟩,⟨(R u121 Z2542 121),(R Z6751 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,Z7370,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R (R Z7449 u28 28) u108 108),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z4841 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,(R Z5739 u117 117),Z1885,Z1885⟩,⟨(R Z2607 u122 122),(R Z6780 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z291,Z3879,(R Z7629 u108 108),Z291⟩,⟨Z1108,Z5002,Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6057,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 Z2826 56),(R (R Z6883 u52 52) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z440,Z4247,(R (R Z7813 u52 52) u108 108),Z440⟩,⟨Z1384,Z5272,Z1384,Z1384⟩,⟨(R (R u107 Z2238 107) u108 108),Z6348,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7049 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z670,Z4628,Z670,Z670⟩,⟨Z1734,(R Z5536 u93 93),Z1734,Z1734⟩,⟨(R u63 Z2417 63),Z6636,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3451,Z7220,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R Z7497 u108 108),(R u1 Z37 1)⟩,⟨Z917,(R Z4876 u76 76),Z917,Z917⟩,⟨Z1926,Z5781,Z1926,Z1926⟩,⟨Z2647,(R (R Z6804 u52 52) u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3994 u76 76) u93 93),(R (R Z7688 u28 28) u31 31),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5032 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2061,(R Z6136 u31 31),Z2061,Z2061⟩,⟨(R u56 Z2888 56),Z6918,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z499,Z4364,(R Z7852 u52 52),Z499⟩,⟨(R Z1472 u61 61),Z5305,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2267 u43 43),Z6420,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7076,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4668,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1757,(R Z5567 u93 93),Z1757,Z1757⟩,⟨Z2472,(R Z6716 u68 68),Z2472,Z2472⟩,⟨Z3512,(R (R Z7288 u52 52) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R Z7548 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z4927,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1956,Z5855,Z1956,Z1956⟩,⟨Z2706,(R Z6831 u68 68),Z2706,Z2706⟩⟩,⟨⟨Z334,(R (R Z4036 u76 76) u117 117),(R (R (R Z7737 u28 28) u31 31) u108 108),Z334⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5214,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u121 Z2115 121),Z6216,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2958 121),(R Z6955 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z561,Z4472,Z561,Z561⟩,⟨(R u96 Z1652 96),(R Z5450 u117 117),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2344,(R Z6488 u52 52),Z2344,Z2344⟩,⟨Z3339,Z7145,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z746 71),(R Z4736 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1794,Z5664,Z1794,Z1794⟩,⟨(R Z2505 u108 108),(R (R Z6738 u28 28) u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3595,Z7325,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,(R Z7592 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z4967 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R (R Z5996 u31 31) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2772,(R Z6857 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z370 71),(R Z4108 u117 117),(R (R Z7765 u28 28) u108 108),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5248,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2171,Z6284,Z2171,Z2171⟩,⟨(R u57 Z3033 57),(R Z6995 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z632,Z4545,Z632,Z632⟩,⟨(R u65 Z1695 65),Z5489,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2380 126),(R (R Z6556 u28 28) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,Z7176,Z3390,Z3390⟩⟩,⟨⟨Z799,(R Z4801 u76 76),Z799,Z799⟩,⟨Z1833,Z5709,Z1833,Z1833⟩,⟨Z2560,(R (R Z6755 u31 31) u68 68),Z2560,Z2560⟩,⟨Z3661,(R Z7397 u52 52),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,Z7462,(R u65 Z24 65)⟩,⟨(R u20 Z868 20),(R (R Z4845 u76 76) u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1895,(R Z5748 u117 117),Z1895,Z1895⟩,⟨(R Z2612 u122 122),(R Z6786 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z295,Z3883,(R Z7639 u108 108),Z295⟩,⟨Z1121,Z5007,Z1121,Z1121⟩,⟨Z2024,Z6072,Z2024,Z2024⟩,⟨(R u56 Z2832 56),Z6889,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z464 u26 26),Z4326,Z7824,(R Z464 u26 26)⟩,⟨Z1390,Z5286,Z1390,Z1390⟩,⟨Z2253,(R Z6364 u28 28),Z2253,Z2253⟩,⟨(R u62 Z3192 62),Z7055,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z677,(R Z4636 u117 117),Z677,Z677⟩,⟨Z1740,(R Z5543 u93 93),Z1740,Z1740⟩,⟨(R u107 Z2432 107),Z6652,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3458,(R Z7244 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R Z7508 u108 108),(R u1 Z41 1)⟩,⟨Z943,(R Z4884 u76 76),Z943,Z943⟩,⟨Z1931,Z5821,Z1931,Z1931⟩,⟨Z2656,(R Z6810 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z321 71),(R Z4010 u76 76),(R Z7696 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5038 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2074,Z6168,Z2074,Z2074⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6922 u28 28),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4390 u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u96 Z1584 96),(R Z5421 u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2308,(R Z6436 u108 108),Z2308,Z2308⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7090,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4686,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,(R (R Z5573 u93 93) u117 117),Z1761,Z1761⟩,⟨(R Z2480 u64 64),(R Z6720 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3522,Z7296,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3808,(R Z7566 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z4932,Z1032,Z1032⟩,⟨Z1963,(R Z5918 u31 31),Z1963,Z1963⟩,⟨(R Z2716 u84 84),(R (R Z6837 u52 52) u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4044 u76 76),(R (R Z7744 u28 28) u108 108),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R Z5218 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6236,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2962 121),(R Z6969 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,Z4488,Z599,Z599⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5457,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2348,(R Z6500 u31 31),Z2348,Z2348⟩,⟨Z3353,(R Z7150 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z754,(R Z4743 u76 76),Z754,Z754⟩,⟨(R u107 Z1805 107),Z5670,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2512 57),(R Z6742 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z7346,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3861,(R Z7596 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z4972 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z6012 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2781 62),(R Z6862 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4200 u93 93),(R (R Z7787 u31 31) u108 108),(R u1 Z398 1)⟩,⟨Z1341,(R Z5254 u117 117),Z1341,Z1341⟩,⟨(R (R Z2186 u108 108) u122 122),Z6300,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7003 u31 31),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4558,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1703 65),Z5497,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2388 126),(R Z6568 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,(R Z7184 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z811,(R Z4811 u76 76),Z811,Z811⟩,⟨Z1847,(R Z5713 u117 117),Z1847,Z1847⟩,⟨(R Z2582 u52 52),(R (R Z6760 u68 68) u108 108),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3671,(R Z7409 u52 52),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R Z7419 u108 108),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R (R Z4819 u76 76) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5728 u117 117),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2590,(R Z6767 u68 68),Z2590,Z2590⟩⟩,⟨⟨Z267,Z3868,Z7613,Z267⟩,⟨Z1098,Z4991,Z1098,Z1098⟩,⟨(R u7 Z1997 7),Z6032,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2790 62),(R (R Z6870 u68 68) u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4224,Z7800,(R u65 Z422 65)⟩,⟨Z1370,Z5262,Z1370,Z1370⟩,⟨(R u107 Z2230 107),(R Z6316 u31 31),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7032 u52 52) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z655,Z4570,Z655,Z655⟩,⟨Z1720,(R Z5524 u93 93),Z1720,Z1720⟩,⟨Z2396,(R (R Z6588 u31 31) u108 108),Z2396,Z2396⟩,⟨Z3434,(R Z7198 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R (R Z7484 u52 52) u108 108),(R u65 Z29 65)⟩,⟨Z897,(R Z4857 u76 76),Z897,Z897⟩,⟨Z1919,Z5768,Z1919,Z1919⟩,⟨(R Z2635 u52 52),(R (R Z6796 u28 28) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3907,(R (R Z7650 u28 28) u52 52),(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),Z5015,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u56 Z2044 56),Z6100,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u63 Z2839 63),Z6895,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u90 Z483 90),Z4340,(R Z7839 u108 108),(R u90 Z483 90)⟩,⟨(R u96 Z1427 96),Z5293,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2258,Z6392,Z2258,Z2258⟩,⟨(R u126 Z3198 126),Z7067,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z687,Z4652,Z687,Z687⟩,⟨Z1749,(R Z5549 u93 93),Z1749,Z1749⟩,⟨Z2454,Z6680,Z2454,Z2454⟩,⟨Z3475,(R Z7258 u31 31),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R Z7518 u108 108),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R (R Z4894 u76 76) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1949,(R Z5833 u117 117),Z1949,Z1949⟩,⟨Z2662,(R Z6817 u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z327 71),(R Z4024 u76 76),(R Z7710 u52 52),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R Z5047 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u120 120),Z6188,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2946 57),Z6933,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z548,(R Z4403 u93 93),Z548,Z548⟩,⟨(R u96 Z1639 96),(R (R Z5427 u93 93) u117 117),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2320 u61 61),(R Z6456 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3321,Z7104,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),Z4702,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1771,Z5653,Z1771,Z1771⟩,⟨Z2490,(R (R Z6729 u52 52) u68 68),Z2490,Z2490⟩,⟨Z3572,Z7308,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3828,Z7581,(R u20 Z160 20)⟩,⟨Z1049,Z4955,Z1049,Z1049⟩,⟨Z1971,(R Z5968 u68 68),Z1971,Z1971⟩,⟨Z2726,(R (R Z6843 u28 28) u68 68),Z2726,Z2726⟩⟩,⟨⟨(R u7 Z343 7),Z4080,(R Z7754 u28 28),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5227 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2141,Z6252,Z2141,Z2141⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6982 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z609,Z4508,Z609,Z609⟩,⟨(R u1 Z1672 1),Z5467,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2360 62),Z6524,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3375,(R Z7163 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4770 u76 76) u93 93),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1820,(R Z5689 u117 117),Z1820,Z1820⟩,⟨(R u57 Z2525 57),(R Z6748 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3644,(R Z7359 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R Z7440 u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z4824 u76 76) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1873,(R Z5734 u117 117),Z1873,Z1873⟩,⟨Z2599,(R Z6772 u68 68),Z2599,Z2599⟩⟩,⟨⟨Z287,Z3876,(R Z7623 u108 108),Z287⟩,⟨Z1102,Z4996,Z1102,Z1102⟩,⟨(R u71 Z2013 71),Z6048,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2818 126),(R Z6877 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4237 u117 117),(R Z7808 u108 108),(R u65 Z430 65)⟩,⟨Z1375,Z5269,Z1375,Z1375⟩,⟨(R u107 Z2235 107),Z6332,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3119 u122 122),(R Z7043 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z666,Z4583,Z666,Z666⟩,⟨Z1729,(R Z5530 u93 93),Z1729,Z1729⟩,⟨(R u63 Z2409 63),Z6604,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3443,(R Z7211 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3753,(R Z7491 u28 28),(R u65 Z33 65)⟩,⟨Z909,(R Z4863 u76 76),Z909,Z909⟩,⟨(R Z1923 u117 117),(R Z5775 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2644,(R Z6800 u68 68),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z314 7),(R Z3984 u76 76),(R Z7663 u108 108),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),Z5029,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,Z6120,Z2052,Z2052⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6905,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4356 u117 117),(R Z7846 u52 52),(R Z488 u76 76)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5299 u117 117),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2262,(R Z6409 u28 28),Z2262,Z2262⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7071,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z696,(R Z4660 u117 117),Z696,Z696⟩,⟨Z1754,(R (R Z5562 u93 93) u117 117),Z1754,Z1754⟩,⟨Z2461,(R Z6712 u52 52),Z2461,Z2461⟩,⟨Z3503,(R Z7274 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R (R Z7529 u28 28) u52 52),(R u65 Z71 65)⟩,⟨(R u20 Z976 20),(R Z4923 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1953,Z5845,Z1953,Z1953⟩,⟨Z2694,(R (R Z6825 u68 68) u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4033 u76 76) u117 117),(R Z7723 u108 108),(R u71 Z331 71)⟩,⟨(R u20 Z1183 20),Z5210,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2091 57),Z6204,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2955 121),Z6940,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z555,(R Z4415 u93 93),Z555,Z555⟩,⟨(R u96 Z1649 96),Z5446,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2334,Z6472,Z2334,Z2334⟩,⟨Z3333,(R (R Z7128 u28 28) u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z740 71),(R Z4715 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1790 u43 43),Z5658,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2502 u108 108),(R Z6734 u68 68),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3591,Z7320,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R Z7589 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4960,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1975,(R Z5984 u68 68),Z1975,Z1975⟩,⟨(R Z2743 u61 61),(R (R (R Z6852 u31 31) u68 68) u108 108),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4103,(R (R Z7761 u28 28) u52 52),(R u71 Z364 71)⟩,⟨(R u90 Z1317 90),(R (R Z5231 u93 93) u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2160,Z6268,Z2160,Z2160⟩,⟨(R u57 Z3022 57),Z6991,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z621,Z4532,Z621,Z621⟩,⟨(R u65 Z1689 65),Z5482,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2367 62),(R Z6544 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3384,(R Z7172 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z788,(R Z4777 u76 76),Z788,Z788⟩,⟨Z1827,(R Z5698 u117 117),Z1827,Z1827⟩,⟨(R u121 Z2547 121),(R Z6752 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,(R Z7375 u52 52),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R (R Z7451 u28 28) u52 52),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z4842 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z5741,Z1888,Z1888⟩,⟨(R Z2608 u122 122),(R Z6782 u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z292,Z3880,(R Z7632 u52 52),Z292⟩,⟨Z1114,Z5004,Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6060,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6885,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z453,Z4248,(R Z7817 u52 52),Z453⟩,⟨Z1386,(R Z5273 u117 117),Z1386,Z1386⟩,⟨(R (R u107 Z2239 107) u108 108),Z6352,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7051 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z674,Z4630,Z674,Z674⟩,⟨Z1735,(R Z5537 u93 93),Z1735,Z1735⟩,⟨(R Z2423 u43 43),(R Z6640 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3452,(R Z7223 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R Z7499 u52 52),(R u1 Z38 1)⟩,⟨(R u20 Z919 20),(R (R Z4879 u76 76) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1927,(R Z5784 u117 117),Z1927,Z1927⟩,⟨Z2649,(R Z6806 u68 68),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3996 u76 76) u93 93),(R Z7691 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),Z5034,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2067,Z6148,Z2067,Z2067⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6919,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z514,(R Z4380 u93 93),Z514,Z514⟩,⟨(R u62 Z1509 62),(R Z5308 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2268,Z6424,Z2268,Z2268⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7078 u108 108),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4675,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,(R (R Z5568 u93 93) u117 117),Z1758,Z1758⟩,⟨(R Z2475 u64 64),(R Z6717 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3517,Z7293,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R Z7557 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4929,Z1023,Z1023⟩,⟨Z1957,(R Z5858 u117 117),Z1957,Z1957⟩,⟨(R Z2713 u120 120),(R Z6832 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4041 u76 76),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u7 Z335 7)⟩,⟨(R u96 Z1210 96),Z5215,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2117 121),(R Z6220 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),(R Z6957 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z564,Z4476,Z564,Z564⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5452,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2345,Z6492,Z2345,Z2345⟩,⟨Z3341,Z7147,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z748 71),(R Z4739 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1796 107),Z5665,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2506 u108 108),(R (R Z6739 u31 31) u68 68),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3596,Z7332,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3858,(R (R Z7593 u28 28) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1078,(R Z4968 u93 93),Z1078,Z1078⟩,⟨(R u7 Z1984 7),(R Z6000 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6858 u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z387,Z4115,(R (R Z7766 u28 28) u52 52),Z387⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5250,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2180,(R Z6288 u52 52),Z2180,Z2180⟩,⟨(R u121 Z3046 121),(R Z6996 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4546,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1698 65),(R Z5490 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2382 126),(R Z6560 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3412,(R Z7178 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u96 Z800 96),(R Z4803 u76 76),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1836,Z5710,Z1836,Z1836⟩,⟨Z2566,(R Z6756 u68 68),Z2566,Z2566⟩,⟨Z3663,Z7398,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7464 u108 108),(R u65 Z25 65)⟩,⟨(R u20 Z877 20),(R Z4847 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1897,Z5761,Z1897,Z1897⟩,⟨Z2613,(R (R Z6789 u68 68) u108 108),Z2613,Z2613⟩⟩,⟨⟨Z296,Z3884,(R Z7641 u52 52),Z296⟩,⟨(R Z1123 u94 94),(R Z5008 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z6076,Z2030,Z2030⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6890,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R Z465 u26 26),Z4328,(R Z7825 u52 52),(R Z465 u26 26)⟩,⟨Z1391,Z5287,Z1391,Z1391⟩,⟨Z2254,(R Z6368 u31 31),Z2254,Z2254⟩,⟨(R u62 Z3193 62),Z7056,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z678,Z4642,Z678,Z678⟩,⟨Z1741,(R Z5544 u93 93),Z1741,Z1741⟩,⟨(R u107 Z2434 107),Z6656,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3469,(R (R Z7253 u28 28) u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R Z7510 u52 52),(R u1 Z42 1)⟩,⟨Z958,(R (R Z4885 u76 76) u117 117),Z958,Z958⟩,⟨Z1935,(R Z5824 u117 117),Z1935,Z1935⟩,⟨Z2658,(R Z6811 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),(R Z4012 u76 76),(R Z7698 u31 31),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5040,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u120 120),Z6172,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2935 57),(R Z6923 u31 31),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4392 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u96 Z1585 96),(R Z5423 u93 93),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2310,Z6440,Z2310,Z2310⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7092,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4687,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,(R Z5575 u93 93),Z1762,Z1762⟩,⟨Z2482,(R (R Z6721 u28 28) u68 68),Z2482,Z2482⟩,⟨Z3527,(R Z7297 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3809,Z7567,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R Z4933 u117 117),Z1038,Z1038⟩,⟨Z1965,Z5950,Z1965,Z1965⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R (R Z6839 u28 28) u31 31) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4054,(R (R Z7746 u28 28) u52 52),(R u7 Z339 7)⟩,⟨(R u57 Z1253 57),Z5220,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6240,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2963 121),Z6971,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z602,Z4492,Z602,Z602⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5458,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u62 Z2351 62),Z6504,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3355,Z7153,Z3355,Z3355⟩⟩,⟨⟨Z758,(R Z4744 u76 76),Z758,Z758⟩,⟨(R u107 Z1808 107),Z5680,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2515 57),(R Z6743 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3633,(R Z7351 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z247,Z3862,(R (R Z7601 u31 31) u108 108),Z247⟩,⟨Z1084,(R Z4973 u93 93),Z1084,Z1084⟩,⟨(R u7 Z1992 7),(R (R Z6016 u68 68) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6863 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4208,(R (R (R Z7792 u31 31) u52 52) u108 108),(R u1 Z402 1)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5256,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2187 u122 122),Z6304,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3059 121),Z7009,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4560,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1704 65),Z5501,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2390 126),(R Z6572 u31 31),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,(R Z7186 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4814 u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1850,Z5715,Z1850,Z1850⟩,⟨(R Z2584 u52 52),(R Z6761 u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3672,Z7412,Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41172 ok41172)
