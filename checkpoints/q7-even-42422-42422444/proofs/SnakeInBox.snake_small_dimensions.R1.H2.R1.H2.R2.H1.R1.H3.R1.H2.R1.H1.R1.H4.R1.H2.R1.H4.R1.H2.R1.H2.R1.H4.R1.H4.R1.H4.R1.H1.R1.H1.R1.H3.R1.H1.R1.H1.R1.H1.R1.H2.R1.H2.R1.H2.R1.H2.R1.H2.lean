import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s39689 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 1008911880453079196) (lf 7822338327135587500096) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4765294659) (lf 7453160220494521352200) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479630) (lf 999887085186564128) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 352267) (lf 981890281211904064) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 9371954912317672259668) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259986953) (lf 7305577262904345001996) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 909828291610361904) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812127763) (lf 1144050654123114616) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 1103469879568367636) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714439) (lf 7231844334202947633172) (lf 16040714439) (lf 16040714439)) (node (lf 16175177905) (lf 1071975465952804952) (lf 16175177905) (lf 16175177905))) (node (node (lf 1286173) (lf 9150566939844758159404) (lf 1286173) (lf 1286173)) (node (lf 105016045559979) (lf 1103500667370799146) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385289) (lf 8191210135125922136086) (lf 5973385289) (lf 5973385289)) (lf 3187075))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 8265060189303468556360) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 720650714149552136) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958062240) (lf 8191210142822503530532) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 95118293049477) (lf 1117002667811340360) (lf 95118293049477) (lf 95118293049477)) (node (lf 26391299260428) (lf 9150666044325327929434) (lf 26391299260428) (lf 26391299260428)) (node (lf 972888033719779464) (lf 7969687071156861091852) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906463915) (lf 972885284000301124) (lf 15906463915) (lf 15906463915))) (node (node (lf 3556941829) (lf 8043645193033766928412) (lf 3556941829) (lf 3556941829)) (node (lf 8855301943827497320592) (lf 1103472078725873686) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174882961) (lf 972878684514615316) (lf 16174882961) (lf 16174882961)) (lf 1859795)) (node (node (lf 103914654638221) (lf 1035937872303685684) (lf 103914654638221) (lf 103914654638221)) (node (lf 864795044787617948) (lf 1103489673596534846) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6510288969) (lf 8781623039076013375510) (lf 6510288969) (lf 6510288969)) (lf 3195149))) (node (node (node (lf 4630618117) (lf 918828887084204043) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 9371927884122838220872) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 792708308187611144) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139264549) (lf 101166210678822) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1302673) (lf 1117012562409111559) (lf 1302673) (lf 1302673)) (node (lf 8707709974640019669132) (lf 9150666050922397696102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8043708269824413548682) (lf 792710507210866700) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177901) (lf 882809987549134910) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675913) (lf 9150539909450900865052) (lf 1543675913) (lf 1543675913)) (node (lf 12416606375) (lf 1103473178908606496) (lf 12416606375) (lf 12416606375)) (node (lf 14698569923) (lf 6125039690877872898070) (lf 14698569923) (lf 14698569923)) (lf 2040055)) (node (node (lf 6375596055) (lf 1117018059967332404) (lf 6375596055) (lf 6375596055)) (node (lf 17114341567) (lf 1103512764146368586) (lf 17114341567) (lf 17114341567)) (node (lf 51683154083914) (lf 8781541976481743814682) (lf 51683154083914) (lf 51683154083914)) (lf 3277089))) (node (node (node (lf 73735) (lf 126452897726516) (lf 73735) (lf 73735)) (node (lf 11879637129) (lf 9150593979034708475980) (lf 11879637129) (lf 11879637129)) (node (lf 98531217785703672605851654) (lf 8781541966586139164680) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616103) (lf 891813892698193962) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473613) (lf 1117018060974129252) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 1103490769484300296) (lf 16040468655) (lf 16040468655)) (node (lf 1062962225558880396) (lf 972854492306014220) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735727) (lf 8781623064364780814404) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85232590957989897477251082) (lf 9150422824656682041388) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1107989974287270038) (lf 1103492970386636836) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1098995421161226388) (lf 8781397859094644441110) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1941693)) (node (node (lf 6509830173) (lf 8855355991966666555450) (lf 6509830173) (lf 6509830173)) (node (lf 4362469408) (lf 5534689829625983565832) (lf 4362469408) (lf 4362469408)) (node (lf 8523620447) (lf 101165808025632) (lf 8523620447) (lf 8523620447)) (lf 3211569)))) (node (node (node (node (lf 286731) (lf 3244363) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 8486484164185122619456) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 8781325793804024987656) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621381278) (lf 8191120070829955956772) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 1400971) (lf 1080969472745799744) (lf 1400971) (lf 1400971)) (node (lf 12550774955) (lf 8855473099850629562452) (lf 12550774955) (lf 12550774955)) (node (lf 57730333745161) (lf 666609717644263436) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642341) (lf 7969849220534656024624) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161191059) (lf 8043555121041219354652) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 1103478675661520916) (lf 12953460911) (lf 12953460911)) (node (lf 16174932173) (lf 8191075026037589147668) (lf 16174932173) (lf 16174932173)) (lf 974899)) (node (node (lf 18143888187405) (lf 9150620983040286703660) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 1103489672657010736) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120967257) (lf 882787997316579350) (lf 8120967257) (lf 8120967257)) (lf 3252619))) (node (node (node (lf 1597579) (lf 126452897726475) (lf 1597579) (lf 1597579)) (node (lf 29140078338053) (lf 9150503904843137646664) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926090784102505085681668) (lf 828753600028393480) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024035) (lf 7969903257133114802212) (lf 6913024035) (lf 6913024035))) (node (node (lf 6346382602072256233604) (lf 1035940071326973963) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059301) (lf 9371972933313251541088) (lf 103915460059301) (lf 103915460059301)) (node (lf 99739700883462732043010058) (lf 7231844329804901122060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15235375275) (lf 972886383511928902) (lf 15235375275) (lf 15235375275))) (node (node (lf 46732801122309) (lf 7527172387765978988572) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 134702523662358) (lf 3557187603) (lf 3557187603)) (node (lf 1080977173958426768) (lf 7305793440084505690132) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 2040053)) (node (node (lf 846764701413228684) (lf 981901273039798324) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 69823350956091) (lf 134702925938750) (lf 69823350956091) (lf 69823350956091)) (node (lf 136904298930389) (lf 7969714100451206758426) (lf 136904298930389) (lf 136904298930389)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 1035922479140667403) (lf 9463472261) (lf 9463472261)) (node (lf 1324114368627269638) (lf 9371954905720602493000) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 125908377182341) (lf 999900281473581064) (lf 125908377182341) (lf 125908377182341)) (node (lf 57181383442468) (lf 8191246172719034187814) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1433739) (lf 1144034161180262490) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 1103458883646619656) (lf 3288719399) (lf 3288719399)) (node (lf 42336164282380) (lf 999900281742016524) (lf 42336164282380) (lf 42336164282380)) (node (lf 1957999) (lf 891817186803892286) (lf 1957999) (lf 1957999))) (node (node (lf 5972877321) (lf 9150566931048665137180) (lf 5972877321) (lf 5972877321)) (node (lf 16577454265) (lf 1103489671583268896) (lf 16577454265) (lf 16577454265)) (node (lf 48933972254741) (lf 7453205264187376533526) (lf 48933972254741) (lf 48933972254741)) (lf 2039929)) (node (node (lf 12819112095) (lf 1144050653250650164) (lf 12819112095) (lf 12819112095)) (node (lf 12819325087) (lf 134705073422430) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 7305658338692754096160) (lf 122610245066955) (lf 122610245066955)) (lf 3162407))) (node (node (node (lf 1122439) (lf 136347495333899) (lf 1122439) (lf 1122439)) (node (lf 12416491657) (lf 8855473095452583051340) (lf 12416491657) (lf 12416491657)) (node (lf 127007486173379) (lf 999873891047030792) (lf 127007486173379) (lf 127007486173379)) (node (lf 4353927054535982596134) (lf 7305766430581369323562) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 9731940489) (lf 1080990361923141643) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 1103512759717183496) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 6124994653782087483412) (lf 7449731147) (lf 7449731147)) (node (lf 17114718415) (lf 909835983359918150) (lf 17114718415) (lf 17114718415))) (node (node (lf 102814874558611) (lf 7527172396562072010796) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581241) (lf 1103512761596231716) (lf 1581241) (lf 1581241)) (node (lf 7986733145) (lf 7969759134248457289750) (lf 7986733145) (lf 7986733145)) (lf 69826908110942)) (node (node (lf 6510092321) (lf 9150566947541339553850) (lf 6510092321) (lf 6510092321)) (node (lf 106115691389089) (lf 7305577260705321746440) (lf 106115691389089) (lf 106115691389089)) (node (lf 8523604059) (lf 8191237162221244547104) (lf 8523604059) (lf 8523604059)) (lf 3162431)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 9150593972437638709312) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 7969687068957837836296) (lf 14161600707) (lf 14161600707)) (node (lf 53332622901280) (lf 792723701350400036) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 42334217805837) (lf 1144019867529101376) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 8412724223781565628506) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 6272568601973985820684) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860044900) (lf 891809490222497840) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 12013756563) (lf 900805692213329948) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 1103490770289606676) (lf 11879686289) (lf 11879686289)) (node (lf 15101173961) (lf 7010501419716539875348) (lf 15101173961) (lf 15101173961)) (lf 64877763379250)) (node (node (lf 17594132365324) (lf 1116994970222805044) (lf 17594132365324) (lf 17594132365324)) (node (lf 846779546229620890) (lf 1103503966308384816) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 991321) (lf 891795196571336726) (lf 991321) (lf 991321)) (lf 3326211))) (node (node (node (lf 7158066364012550996100) (lf 954848891969896476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 8486457146985404858440) (lf 11611185315) (lf 11611185315)) (node (lf 125907571876035) (lf 747672311913824264) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 7305703377987562766374) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046286980775231620) (lf 1035944469373550603) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 9372026976508780085344) (lf 103915728511117) (lf 103915728511117)) (node (lf 120410416455883) (lf 7969732107153134878732) (lf 120410416455883) (lf 120410416455883)) (node (lf 129757540335786) (lf 972888582535184458) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 116558702747794) (lf 8412616103305648078876) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550824099) (lf 1103492969447112726) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 8191246162823429537812) (lf 1728595) (lf 1728595)) (lf 8523817079)) (node (node (lf 2214846491) (lf 1008926169741606964) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719620923834398) (lf 134703328591940) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123159866671304) (lf 765696606027989018) (lf 123159866671304) (lf 123159866671304)) (lf 3293455))) (node (node (node (lf 10000375941) (lf 1116987274916986924) (lf 10000375941) (lf 10000375941)) (node (lf 1433767) (lf 8855473093253559795784) (lf 1433767) (lf 1433767)) (node (lf 8412670170696942895236) (lf 7305793433487435923464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497435301) (lf 8781623047872106397734) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695879) (lf 1117015860944044039) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 1103469878763061256) (lf 4228243499) (lf 4228243499)) (node (lf 13758980293) (lf 7969876222341210996748) (lf 13758980293) (lf 13758980293)) (node (lf 13503584176538181550126) (lf 999903577860980798) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5972959241) (lf 8486529180390187106332) (lf 5972959241) (lf 5972959241)) (node (lf 12819259559) (lf 1103503965234642976) (lf 12819259559) (lf 12819259559)) (node (lf 48384216432660) (lf 6272631657866327261206) (lf 48384216432660) (lf 48384216432660)) (lf 8121024600)) (node (node (lf 14966579355) (lf 7822320309438543102010) (lf 14966579355) (lf 14966579355)) (node (lf 17114325167) (lf 5682227753418909384712) (lf 17114325167) (lf 17114325167)) (node (lf 122060489244874) (lf 7969759139746015428640) (lf 122060489244874) (lf 122060489244874)) (lf 3309863))) (node (node (node (lf 1122313) (lf 1035930175722176523) (lf 1122313) (lf 1122313)) (node (lf 96768164659336) (lf 8265123246295321624660) (lf 96768164659336) (lf 96768164659336)) (node (lf 1035941177416278150) (lf 5903624713299868942348) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108016365720846534) (lf 7453376411968333201450) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10805715081) (lf 1144040758250029158) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 1103475376589717516) (lf 1450033) (lf 1450033)) (node (lf 1695947) (lf 7969669061156398088212) (lf 1695947) (lf 1695947)) (node (lf 9372026984762097385646) (lf 8781623065464292442182) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 120407194820755) (lf 8486403088396713525292) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 1103490771497566246) (lf 1531963) (lf 1531963)) (node (lf 7986733127) (lf 882806692101259286) (lf 7986733127) (lf 7986733127)) (lf 140204310388927)) (node (node (lf 123705863954589) (lf 9150666026733141884986) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557105825) (lf 5682272789415183171592) (lf 106115557105825) (lf 106115557105825)) (node (lf 105785658228184424664121374) (lf 8191246169420499304480) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3260783) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 9150666030031676768320) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 7231844327605877866504) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321433) (lf 999900283352629284) (lf 15101321433) (lf 15101321433))) (node (node (lf 86321394720901) (lf 1026930675532202056) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055082509) (lf 9150612001129799385178) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270277) (lf 7969669056758351577100) (lf 14564270277) (lf 14564270277)) (node (lf 13282196226605860028488) (lf 8781623053369664536624) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 3556941843) (lf 7379535384781250838556) (lf 3556941843) (lf 3556941843)) (node (lf 12953460881) (lf 134700107366420) (lf 12953460881) (lf 12953460881)) (node (lf 15101173905) (lf 7969759133148945661972) (lf 15101173905) (lf 15101173905)) (lf 2007219)) (node (node (lf 103914386186389) (lf 954873077803057204) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 134703731900490) (lf 12685107357) (lf 12685107357)) (node (lf 66526426865737) (lf 909809595080851478) (lf 66526426865737) (lf 66526426865737)) (lf 3227913))) (node (node (node (lf 2483101701) (lf 1116978478555529244) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 8412697192288196706376) (lf 15369347237) (lf 15369347237)) (node (lf 117111747322053) (lf 7969759126551875895304) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859779) (lf 891813892429758502) (lf 1859779) (lf 1859779))) (node (node (lf 647215) (lf 1117009265149542484) (lf 647215) (lf 647215)) (node (lf 6936768500368374268044) (lf 9371981942711529554020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698520779) (lf 828755799320117260) (lf 14698520779) (lf 14698520779)) (node (lf 1941709) (lf 1071975470918910040) (lf 1941709) (lf 1941709))) (node (node (lf 1237015) (lf 9150503880653881835548) (lf 1237015) (lf 1237015)) (node (lf 3557179412) (lf 134702523695130) (lf 3557179412) (lf 3557179412)) (node (lf 680003) (lf 8191327227616722354196) (lf 680003) (lf 680003)) (lf 1040503)) (node (node (lf 2080595991) (lf 1117015860944044084) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405471) (lf 134703462809670) (lf 106115691405471) (lf 106115691405471)) (node (lf 1117015867454554312) (lf 999900282681540634) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244315))) (node (node (node (lf 13221666949) (lf 109960491499572) (lf 13221666949) (lf 13221666949)) (node (lf 11879637157) (lf 8486457149184428113996) (lf 11879637157) (lf 11879637157)) (node (lf 5302198343) (lf 7453376393276635529224) (lf 5302198343) (lf 5302198343)) (node (lf 9003074083391570215076) (lf 7305703380186586021930) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842271574581133446) (lf 1144037459715145824) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 1103478674856214536) (lf 7449600047) (lf 7449600047)) (node (lf 15906480325) (lf 891789699013197836) (lf 15906480325) (lf 15906480325)) (node (lf 16175194287) (lf 8781541999571487998020) (lf 16175194287) (lf 16175194287))) (node (node (lf 50031738724379) (lf 9372062967922403770396) (lf 50031738724379) (lf 50031738724379)) (node (lf 16577454247) (lf 134702523777060) (lf 16577454247) (lf 16577454247)) (node (lf 119311307415701) (lf 7969732112650693017622) (lf 119311307415701) (lf 119311307415701)) (lf 1121531563521802424)) (node (node (lf 8191210140627843104918) (lf 8486403096093294919738) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356162593) (lf 828739306377019400) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 891813892027105312) (lf 1826911) (lf 1826911)) (lf 3244331))) (node (node (node (lf 900799099506311300) (lf 900825487650652224) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1400875) (lf 8412724220483030745172) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 6493920523659648335884) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720617126) (lf 972870984980430890) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1319057) (lf 1117024657037197323) (lf 1319057) (lf 1319057)) (node (lf 62126769446957) (lf 1103492968776024076) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893198023) (lf 828747003763834900) (lf 13893198023) (lf 13893198023)) (node (lf 62129789796400) (lf 8191327257303536304202) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 8043492070650799079562) (lf 9150539918246993887276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34088820293674) (lf 1103478677137915946) (lf 34088820293674) (lf 34088820293674)) (node (lf 531476438982475798) (lf 999900282413105174) (lf 531476438982475798) (lf 531476438982475798)) (lf 140204243271870)) (node (node (lf 123708011454621) (lf 8265042170506912530496) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194305052832) (lf 6493929528659879837704) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 140202833862863) (lf 8191264183819008819232) (lf 140202833862863) (lf 140202833862863)) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 8265006124671624773776) (lf 8412634137495366893632) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033730115) (lf 7969669054559328321544) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708908190) (lf 828753601907441700) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 614411) (lf 1026926277217255488) (lf 614411) (lf 614411)) (node (lf 11745468587) (lf 8486529211176512684116) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 7453151215494289850380) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642343) (lf 972878686393663536) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10134659219) (lf 774704901304713244) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333661712) (lf 1103472078591655956) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040845519) (lf 7305631310497920057364) (lf 16040845519) (lf 16040845519)) (node (lf 132507124990128) (lf 1071978764487688286) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 18143888236565) (lf 9150593961442522431532) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399648939) (lf 134701583761450) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901717) (lf 7305793441184017317910) (lf 8120901717) (lf 8120901717)) (lf 3195139))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 8412634141893413404744) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530505183301) (lf 6493992579054663139336) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 7969885242734605287460) (lf 1859683) (lf 1859683))) (node (node (lf 112710479093893) (lf 1117002668079775816) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 9372026973210245202010) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 6051252709085342334988) (lf 1663051) (lf 1663051)) (node (lf 16040878283) (lf 999906881764573252) (lf 16040878283) (lf 16040878283))) (node (node (lf 5704687637) (lf 8486367050803601473564) (lf 5704687637) (lf 5704687637)) (node (lf 1466419) (lf 1103473178237517846) (lf 1466419) (lf 1466419)) (node (lf 16175079569) (lf 999900282278887444) (lf 16175079569) (lf 16175079569)) (lf 1859763)) (node (node (lf 103914386137229) (lf 1080973869248479284) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 1103492972131467326) (lf 1564735) (lf 1564735)) (node (lf 8120967257) (lf 6051252716781923729434) (lf 8120967257) (lf 8120967257)) (lf 3244301))) (node (node (node (lf 2483200005) (lf 981879286095626284) (lf 2483200005) (lf 2483200005)) (node (lf 1324083581831888902) (lf 8412724213885960978504) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 125908377247941) (lf 882806691161735176) (lf 125908377247941) (lf 125908377247941)) (node (lf 55531981545509) (lf 1071957877524906022) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1433745) (lf 1117012563415990362) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 9372026979807314968678) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 882806691430170636) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 7453376422963449479230) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972877333) (lf 8265123215508996046876) (lf 5972877333) (lf 5972877333)) (node (lf 12416606359) (lf 1103478676466827296) (lf 12416606359) (lf 12416606359)) (node (lf 14698569875) (lf 828750302432985110) (lf 14698569875) (lf 14698569875)) (lf 17114783975)) (node (node (lf 6375858207) (lf 1080990361923141684) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117039) (lf 1103503968992739416) (lf 140200686117039) (lf 140200686117039)) (node (lf 51683154083866) (lf 7969732118148251156512) (lf 51683154083866) (lf 51683154083866)) (lf 3195173))) (node (node (node (lf 188423) (lf 126450682724363) (lf 188423) (lf 188423)) (node (lf 12416508041) (lf 8486529206778466173004) (lf 12416508041) (lf 12416508041)) (node (lf 113812943986883) (lf 8191327221019652587528) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731273252903) (lf 972878685991010346) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731785) (lf 1117018059967332363) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 1103492968507588616) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 8781623033578455236620) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 999906876395864132) (lf 17114718439) (lf 17114718439))) (node (node (lf 85232590957989897410068490) (lf 7379562415175108132908) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107986675349635222) (lf 1103500666968145956) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1098997070629994644) (lf 6494019608349008805910) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 16376496316)) (node (node (lf 35736342732817) (lf 9150503897146556252218) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691421873) (lf 5903624711100845686792) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510338079) (lf 7305766425083811184672) (lf 6510338079) (lf 6510338079)) (lf 3244337)))) (node (node (node (node (lf 548875) (lf 3260747) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 8855419045659984740416) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 6051225685288554807304) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530023070) (lf 765702103586127908) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1663115) (lf 1116998269764829248) (lf 1663115) (lf 1663115)) (node (lf 12550791339) (lf 9150621005030519259220) (lf 12550791339) (lf 12550791339)) (node (lf 468422744657674308) (lf 8781316788803793485836) (lf 468422744657674308) (lf 468422744657674308)) (node (lf 62129454227529) (lf 7969876242132420296752) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403111059) (lf 8412490002516081475612) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 134702523645972) (lf 16174686383) (lf 16174686383)) (node (lf 15101190345) (lf 720657311219318804) (lf 15101190345) (lf 15101190345)) (lf 811091)) (node (node (lf 17594132414484) (lf 9150666019036560490540) (lf 17594132414484) (lf 17594132414484)) (node (lf 855787295844221098) (lf 1103490772168654896) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 794713) (lf 7453376400973216923670) (lf 794713) (lf 794713)) (lf 3285391))) (node (node (node (lf 1335443) (lf 774704907143184412) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 8043735289215570313288) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 7231871349203642138632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 8781623046772594769956) (lf 15504023779) (lf 15504023779))) (node (node (lf 7526974222789667537028) (lf 1117004865827602443) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 9150621011627589025888) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175202411205714526218) (lf 7305631306099873546252) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857723248842) (lf 999907981276201030) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 117108525670547) (lf 7822320292945868685340) (lf 117108525670547) (lf 117108525670547)) (node (lf 1532083) (lf 1103486372377247766) (lf 1532083) (lf 1532083)) (node (lf 1080987069697327248) (lf 882786897804951572) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 2007269)) (node (node (lf 846763051944411276) (lf 1008922871206674484) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823350956079) (lf 1103490773510832196) (lf 69823350956079) (lf 69823350956079)) (node (lf 136903762026697) (lf 8191075029336124031002) (lf 136903762026697) (lf 136903762026697)) (lf 3211535))) (node (node (node (lf 10000343173) (lf 1116987273641295879) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 8486529204579442917448) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172896167502018) (lf 101164197412872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 55531914428452) (lf 8781541983078813581350) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1695883) (lf 1026943869403299936) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 1103463281693196296) (lf 4228259887) (lf 4228259887)) (node (lf 5167988748) (lf 101164465848332) (lf 5167988748) (lf 5167988748)) (node (lf 69826572574823) (lf 8781541996272953114686) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214764553) (lf 8486511165991677591580) (lf 2214764553) (lf 2214764553)) (node (lf 12416508055) (lf 1103490771094913056) (lf 12416508055) (lf 12416508055)) (node (lf 48384216547396) (lf 7969714098252183502870) (lf 48384216547396) (lf 48384216547396)) (lf 66528373178456)) (node (node (lf 14966595743) (lf 7379562422871689527354) (lf 14966595743) (lf 14966595743)) (node (lf 17114325179) (lf 134706147213416) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066907) (lf 7969741125347505913888) (lf 122610245066907) (lf 122610245066907)) (lf 3211559))) (node (node (node (lf 1237127) (lf 136348770959412) (lf 1237127) (lf 1237127)) (node (lf 12416589961) (lf 9150621000632472748108) (lf 12416589961) (lf 12416589961)) (node (lf 927851487757353094) (lf 1071931485487693832) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143526599) (lf 7969849217236121141290) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715085) (lf 1117019160485757030) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 1103463281961631756) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 828744804740546580) (lf 6375989319) (lf 6375989319)) (node (lf 17114718383) (lf 8781560015069509140550) (lf 17114718383) (lf 17114718383))) (node (node (lf 120407060603027) (lf 7822320301741961707564) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 1103478676869480486) (lf 16711688377) (lf 16711688377)) (node (lf 6376071191) (lf 7305703369191469744150) (lf 6376071191) (lf 6376071191)) (lf 69826908110910)) (node (node (lf 53330676293649) (lf 9150593969139103825978) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691323553) (lf 7969660047360073564168) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825364451407) (lf 882793494874718240) (lf 69825364451407) (lf 69825364451407)) (lf 3211583)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 9371954901322555981888) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 693629116385280008) (lf 15235342531) (lf 15235342531)) (node (lf 6510329888) (lf 882806693040783396) (lf 6510329888) (lf 6510329888))) (node (node (lf 80999653353768227677749252) (lf 954873081494143048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 8486511200076538052698) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270279) (lf 6493929530858903093260) (lf 14564270279) (lf 14564270279)) (node (lf 13282160193960349040712) (lf 8781541988576371720240) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14161240211) (lf 981870486713958428) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 1103492969312894996) (lf 16174686381) (lf 16174686381)) (node (lf 16174915785) (lf 7969732111551181389844) (lf 16174915785) (lf 16174915785)) (lf 2023669)) (node (node (lf 88521223397525) (lf 900825483422728244) (lf 88521223397525) (lf 88521223397525)) (node (lf 855786745484361882) (lf 134701986414640) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287332425) (lf 8781541974282720559126) (lf 53332287332425) (lf 53332287332425)) (lf 3350935))) (node (node (node (lf 1089541) (lf 954848892238331932) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 8855392028460266979400) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289283) (lf 8781397851398063046664) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892579) (lf 7969786164642314584102) (lf 1892579) (lf 1892579))) (node (node (lf 253969) (lf 1117009263874179079) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 9372063005305799114848) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893214411) (lf 8191093036038052151308) (lf 13893214411) (lf 13893214411)) (node (lf 130857051963562) (lf 1071967774337515594) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 116558232961156) (lf 8486403079600620503068) (lf 116558232961156) (lf 116558232961156)) (node (lf 12550824083) (lf 1103500666028621846) (lf 12550824083) (lf 12550824083)) (node (lf 696403) (lf 891794097059708948) (lf 696403) (lf 696403)) (lf 8121147495)) (node (node (lf 2214846487) (lf 1080983764853276724) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719070832476190) (lf 1103492972668338246) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 136354476007636) (lf 7305703371390492999706) (lf 136354476007636) (lf 136354476007636)) (lf 3326223))) (node (node (node (lf 11074117765) (lf 102263641554996) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 9150620998433449492552) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 7969876220142187741192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260036) (lf 999890383721447462) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1433759) (lf 1117015861950873696) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1103472077786349576) (lf 7449468971) (lf 7449468971)) (node (lf 15906480331) (lf 7453376395475658784780) (lf 15906480331) (lf 15906480331)) (node (lf 16175194343) (lf 7453376426261984362564) (lf 16175194343) (lf 16175194343))) (node (node (lf 48380659286036) (lf 9150611967044938924060) (lf 48380659286036) (lf 48380659286036)) (node (lf 12819259543) (lf 134700912672800) (lf 12819259543) (lf 12819259543)) (node (lf 119311307530437) (lf 6493992586751244533782) (lf 119311307530437) (lf 119311307530437)) (lf 136905708437720)) (node (node (lf 12819095703) (lf 8043681238323460374586) (lf 12819095703) (lf 12819095703)) (node (lf 17114325151) (lf 5903588682303826657288) (lf 17114325151) (lf 17114325151)) (node (lf 122060489244826) (lf 7305703374689027883040) (lf 122060489244826) (lf 122060489244826)) (lf 3326247))) (node (node (node (lf 9740205138888510980100) (lf 1116994971229945914) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166211170440) (lf 8855419056655101018196) (lf 101166211170440) (lf 101166211170440)) (node (lf 1035941177349128326) (lf 6051198665889813790732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720846502) (lf 7969885246033140170794) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879456905) (lf 1144040757645852683) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622125) (lf 1103478675124649996) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695943) (lf 8191029990041315360788) (lf 1695943) (lf 1695943)) (node (lf 1974385) (lf 999907975907491910) (lf 1974385) (lf 1974385))) (node (node (lf 120409073901723) (lf 9150485875051465343020) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576115755) (lf 1103500667102363686) (lf 34638576115755) (lf 34638576115755)) (node (lf 6375923735) (lf 891813891356016662) (lf 6375923735) (lf 6375923735)) (lf 140204310257855)) (node (node (lf 123708011454623) (lf 9372062984415078187066) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 5903633718300100444168) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195727) (lf 891800694129475616) (lf 123710025195727) (lf 123710025195727)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 9372062987713613070400) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 7305631303900850290696) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 101166076461092) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 95118293082253) (lf 1035937874518523976) (lf 95118293082253) (lf 95118293082253)) (node (lf 26391299309604) (lf 9371972930014716657754) (lf 26391299309604) (lf 26391299309604)) (node (lf 13490495625) (lf 5903651734897633214476) (lf 13490495625) (lf 13490495625)) (node (lf 16040960227) (lf 909831590682116158) (lf 16040960227) (lf 16040960227))) (node (node (lf 29139004465171) (lf 8043618171436002656284) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174817457) (lf 1103512760522489876) (lf 16174817457) (lf 16174817457)) (node (lf 16174915729) (lf 7969786154746709934100) (lf 16174915729) (lf 16174915729)) (lf 2023651)) (node (node (lf 103914386186381) (lf 981894675969933364) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559213) (lf 134704671424600) (lf 12953559213) (lf 12953559213)) (node (lf 5973385289) (lf 8781559988681230073878) (lf 5973385289) (lf 5973385289)) (lf 3293449))) (node (node (node (lf 4630585349) (lf 1116978477548142603) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 8486484168583169130568) (lf 15369281669) (lf 15369281669)) (node (lf 125907840344261) (lf 828759097586614280) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 909828290939273254) (lf 1859747) (lf 1859747))) (node (node (lf 81605370723245044590002182) (lf 1008926172627337306) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 9150666049822886068324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198019) (lf 7969759128750899150860) (lf 13893198019) (lf 13893198019)) (node (lf 1941677) (lf 122058139566174) (lf 1941677) (lf 1941677))) (node (node (lf 10671546515) (lf 8043735265026314502172) (lf 10671546515) (lf 10671546515)) (node (lf 29140413874196) (lf 1103489671180615706) (lf 29140413874196) (lf 29140413874196)) (node (lf 14698586323) (lf 972858890352525332) (lf 14698586323) (lf 14698586323)) (lf 974951)) (node (node (lf 4228112411) (lf 1144037459110920244) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117051) (lf 1103512763877933126) (lf 140200686117051) (lf 140200686117051)) (node (lf 1794139) (lf 101165405372442) (lf 1794139) (lf 1794139)) (lf 3277083))) (node (node (node (lf 13221798021) (lf 112155286732811) (lf 13221798021) (lf 13221798021)) (node (lf 12416508069) (lf 8855392030659290234956) (lf 12416508069) (lf 12416508069)) (node (lf 6912811079) (lf 7969885227341442498568) (lf 6912811079) (lf 6912811079)) (node (lf 1099008066820014244) (lf 7969786166841337839658) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1187857) (lf 1035953267681312868) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 134702523547656) (lf 11879702699) (lf 11879702699)) (node (lf 13758931085) (lf 8781541968785162420236) (lf 13758931085) (lf 13758931085)) (node (lf 140203907735783) (lf 909834883848290372) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 50031738740763) (lf 954857684640104492) (lf 50031738740763) (lf 50031738740763)) (node (lf 16577257623) (lf 1103486373316771876) (lf 16577257623) (lf 16577257623)) (node (lf 1098997070630109380) (lf 828753600967917590) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 136905573990584)) (node (node (lf 1318945) (lf 8855337977568157040698) (lf 1318945) (lf 1318945)) (node (lf 4362584112) (lf 7305541231908302716936) (lf 4362584112) (lf 4362584112)) (node (lf 6510338139) (lf 909828290536620064) (lf 6510338139) (lf 6510338139)) (lf 3260715))) (node (node (node (lf 1138699) (lf 900825487919087680) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 8486511196778003169364) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 40136939708425) (lf 828743704692031500) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 8781623050071129653290) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1450129) (lf 1117024658312331376) (lf 1450129) (lf 1450129)) (node (lf 62126769446929) (lf 1103500665357533196) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966972619) (lf 7969687075554907602964) (lf 14966972619) (lf 14966972619)) (node (lf 7584202800) (lf 972888577166475338) (lf 7584202800) (lf 7584202800))) (node (node (lf 8043618172539944263818) (lf 8265123224305089069100) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34088820293658) (lf 134702523826218) (lf 34088820293658) (lf 34088820293658)) (node (lf 531476438579724310) (lf 101165136936982) (lf 531476438579724310) (lf 531476438579724310)) (lf 140204243140798)) (node (node (lf 123708011454609) (lf 8412616123096857378880) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194036617376) (lf 828744803935240200) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202833862815) (lf 8191327234213792120864) (lf 140202833862815) (lf 140202833862815)) (lf 3162439))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (node (lf 1008911880453079184) (lf 9150503900445091135552) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033746499) (lf 8191029983444245594120) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621479582) (lf 828755800930730020) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 1155211) (lf 1035933476472012864) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 8855464092651374805076) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166948361) (lf 7969660049559096819724) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243913) (lf 101166881767472) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403094675) (lf 7527046286976412385308) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 1103473178103300116) (lf 11879702701) (lf 11879702701)) (node (lf 13893214409) (lf 7453205263087864905748) (lf 13893214409) (lf 13893214409)) (lf 974947)) (node (node (lf 18143888236557) (lf 8486529189186280128556) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399583387) (lf 134702523875376) (lf 103916399583387) (lf 103916399583387)) (node (lf 729173) (lf 7453367393773962166294) (lf 729173) (lf 729173)) (lf 3219847))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 55528357404707) (lf 8486421118188385828936) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042054213) (lf 828752500516749320) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 891802893152731172) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552835717) (lf 1144024265575612488) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511147) (lf 9372063002007264231514) (lf 103915728511147) (lf 103915728511147)) (node (lf 50033081294923) (lf 6272613637970259607564) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040878251) (lf 107764488405060) (lf 16040878251) (lf 16040878251))) (node (node (lf 29139004465157) (lf 9150449837458353291292) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959857203) (lf 1103475377260806166) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069697327304) (lf 101165002719252) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 1728691)) (node (node (lf 720662262378037388) (lf 1117002666804314164) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244527) (lf 1103500668712976446) (lf 35738356244527) (lf 35738356244527)) (node (lf 8120901705) (lf 828750302701420570) (lf 8120901705) (lf 8120901705)) (lf 3293453))) (node (node (node (lf 4630683653) (lf 1008900883859898412) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 8855446071655795523656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 891813890416492552) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 7453376409769309945894) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695889) (lf 1117012562409111563) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 9372063008604333998182) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 891813890684928012) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 7969885257028256448574) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214780937) (lf 8412697168098940895260) (lf 2214780937) (lf 2214780937)) (node (lf 12819308711) (lf 134702523744288) (lf 12819308711) (lf 12819308711)) (node (lf 981901281160872082) (lf 7231844335302459260950) (lf 981901281160872082) (lf 981901281160872082)) (lf 2089207)) (node (node (lf 10805829787) (lf 1117019159478976564) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117023) (lf 134704670769240) (lf 140200686117023) (lf 140200686117023)) (node (lf 51683154018330) (lf 8191093047033168429088) (lf 51683154018330) (lf 51683154018330)) (lf 3227941))) (node (node (node (lf 319495) (lf 136347495333895) (lf 319495) (lf 319495)) (node (lf 12416589989) (lf 8855464088253328293964) (lf 12416589989) (lf 12416589989)) (node (lf 127007083520195) (lf 972852293282758664) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808136231) (lf 999900283755282474) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473609) (lf 1117018061242564708) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 1103500665089097736) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 5903633724897170210836) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 7969903275824812474438) (lf 16040911055) (lf 16040911055))) (node (node (lf 102815008792731) (lf 8043645201829859950636) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107989974287171734) (lf 1103503965503078436) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6376071251) (lf 7305676347593705472022) (lf 6376071251) (lf 6376071251)) (lf 2089087)) (node (node (lf 53328528777233) (lf 8265096210403906191418) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691421857) (lf 6124985639985762959368) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825498701903) (lf 7969849211738563002400) (lf 69825498701903) (lf 69825498701903)) (lf 3260721)))) (node (node (node (node (lf 286739) (lf 3342667) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 9150566950839874437184) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 7305604282303086018568) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 7969786163542802956324) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 1116998268757737483) (lf 1155085) (lf 1155085)) (node (lf 12550758563) (lf 9150666041026793046100) (lf 12550758563) (lf 12550758563)) (node (lf 13490512069) (lf 5903633720499123699724) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 7453376415266868084784) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013723795) (lf 8486276978811053899804) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 1103486372243030036) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174932169) (lf 6272631656766815633428) (lf 16174932169) (lf 16174932169)) (lf 811059)) (node (node (lf 17594132414476) (lf 9372062976718496792620) (lf 17594132414476) (lf 17594132414476)) (node (lf 855787295844221082) (lf 1103492971191943216) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901705) (lf 7969885235038023893014) (lf 8120901705) (lf 8120901705)) (lf 3293443))) (node (node (node (lf 1597587) (lf 85770967089180) (lf 1597587) (lf 1597587)) (node (lf 55528894275589) (lf 8265096218100487585864) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681115941660810297348) (lf 7305658325498614562824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876195) (lf 828755801064947750) (lf 1876195) (lf 1876195))) (node (node (lf 7527046280383705464964) (lf 1008922873824018516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 9371981940512506298464) (lf 103915460059277) (lf 103915460059277)) (node (lf 12175256455500821782538) (lf 7969714092754625363980) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 130857723248810) (lf 108864000032838) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 117108525670533) (lf 8043681221830785957916) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466531) (lf 1103489670912180246) (lf 1466531) (lf 1466531)) (node (lf 1080987069697294480) (lf 7453376399873705295892) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 2007253)) (node (node (lf 846764701413179532) (lf 1035944469373550644) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 69823350956063) (lf 1103500669115629636) (lf 69823350956063) (lf 69823350956063)) (node (lf 136904298930377) (lf 828753601236353050) (lf 136904298930377) (lf 136904298930377)) (lf 3244303))) (node (node (node (lf 11074084997) (lf 1116987274648551468) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 8855464086054305038408) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 7305766411889671651336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57181383196708) (lf 7969903258232626429990) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1302663) (lf 1035951068658057312) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 1103464381204840456) (lf 7449485359) (lf 7449485359)) (node (lf 42336164282380) (lf 7305766414088694906892) (lf 42336164282380) (lf 42336164282380)) (node (lf 13503521126143398363182) (lf 7969903271426765963326) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5972959253) (lf 9150593952646429409308) (lf 5972959253) (lf 5972959253)) (node (lf 16577405095) (lf 1103492970118201376) (lf 16577405095) (lf 16577405095)) (node (lf 48384216547348) (lf 8191075027137100775446) (lf 48384216547348) (lf 48384216547348)) (lf 8121139304)) (node (node (lf 10671579287) (lf 9150449853951027707962) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866543) (lf 5460866824533992112136) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245001371) (lf 8191102054232423186464) (lf 122610245001371) (lf 122610245001371)) (lf 3227943))) (node (node (node (lf 1368199) (lf 864793392096739386) (lf 1368199) (lf 1368199)) (node (lf 828759099600830600) (lf 9150666036628746534988) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486430125394151096454) (lf 5534689831825006821388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 7969876238833885413418) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456909) (lf 1117019159478976523) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 1103464381473275916) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 7305586274501646270484) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452495) (lf 8191327255104513048646) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 120409073885339) (lf 8043681230626878980140) (lf 120409073885339) (lf 120409073885339)) (node (lf 2039993) (lf 134702523793446) (lf 2039993) (lf 2039993)) (node (lf 5973270551) (lf 7453277321781414592534) (lf 5973270551) (lf 5973270551)) (lf 69826907979838)) (node (node (lf 87046201075363972919820304) (lf 9150611983537613340730) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115557171377) (lf 8191020976244990836744) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523604047) (lf 7453376406470775062560) (lf 8523604047) (lf 8523604047)) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 9150611986836148224064) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 6051252706886319079432) (lf 14161633475) (lf 14161633475)) (node (lf 53332622901280) (lf 891813892295540772) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 81000833945388945089052676) (lf 1008916276754251848) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 8855446081551400173658) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512009) (lf 7305586270103599759372) (lf 13490512009) (lf 13490512009)) (node (lf 13282196222757368004680) (lf 7969903263730184568880) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7748434236364146507923) (lf 1035913683047710748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 1103500665894404116) (lf 106114751766673) (lf 106114751766673)) (node (lf 13758963857) (lf 828753600833699860) (lf 13758963857) (lf 13758963857)) (lf 2007267)) (node (node (lf 88521223397517) (lf 1116998268757737524) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559227) (lf 134703329247300) (lf 12953559227) (lf 12953559227)) (node (lf 66526963769429) (lf 7969903249436533407766) (lf 66526963769429) (lf 66526963769429)) (lf 3178761))) (node (node (node (lf 872488965) (lf 1035913685262712860) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 9150539933640156676168) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 828755799051681800) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 855785095410728998) (lf 15504007363) (lf 15504007363))) (node (node (lf 647185) (lf 1117009264881107028) (lf 647185) (lf 647185)) (node (lf 103915460010125) (lf 8855473108646722584676) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410282221763) (lf 738667311682322444) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974509) (lf 999917876880851032) (lf 1974509) (lf 1974509))) (node (node (lf 954848892909928580) (lf 8855337961075482624028) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 29140480991253) (lf 134700241584150) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107603027) (lf 8781541973183208931348) (lf 6107603027) (lf 6107603027)) (lf 991351)) (node (node (lf 4228128799) (lf 1117012562409111604) (lf 4228128799) (lf 4228128799)) (node (lf 12953575611) (lf 1103500669249847366) (lf 12953575611) (lf 12953575611)) (node (lf 136354006204616) (lf 7969786158045244817434) (lf 136354006204616) (lf 136354006204616)) (lf 3162395))) (node (node (node (lf 13221601413) (lf 105562176487476) (lf 13221601413) (lf 13221601413)) (node (lf 1892519) (lf 9150666034429723279432) (lf 1892519) (lf 1892519)) (node (lf 8412670172896167501956) (lf 8191237149027105013768) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099008066820260004) (lf 8781650069469870669862) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1695903) (lf 1117015860944044043) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 1103473177297993736) (lf 4228243495) (lf 4228243495)) (node (lf 13758980237) (lf 7969885229540465754124) (lf 13758980237) (lf 13758980237)) (node (lf 17114734831) (lf 7969885260326791331908) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269787) (lf 9150620974244193681436) (lf 1269787) (lf 1269787)) (node (lf 12013854871) (lf 1103475378200330276) (lf 12013854871) (lf 12013854871)) (node (lf 119311307530389) (lf 7305649325995941199894) (lf 119311307530389) (lf 119311307530389)) (lf 136905708437688)) (node (node (lf 14966579351) (lf 8265042167208377647162) (lf 14966579351) (lf 14966579351)) (node (lf 9371810785588751483038) (lf 6051162634893771505672) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 122060489179290) (lf 7969786161343779700768) (lf 122060489179290) (lf 122060489179290)) (lf 3162411))) (node (node (node (lf 13490004101) (lf 1116994970222805003) (lf 13490004101) (lf 13490004101)) (node (lf 101166882275464) (lf 9150566961834990714964) (lf 101166882275464) (lf 101166882275464)) (node (lf 1646665) (lf 6124985642184786214924) (lf 1646665) (lf 1646665)) (node (lf 1071983720075411622) (lf 8781541985277836836906) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187977) (lf 1117024657037197319) (lf 1187977) (lf 1187977)) (node (lf 62126769446959) (lf 134702523580428) (lf 62126769446959) (lf 62126769446959)) (node (lf 1827023) (lf 675621314945531924) (lf 1827023) (lf 1827023)) (node (lf 62129856913457) (lf 8781650087062056714310) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120409073868947) (lf 9150503889449974857772) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576115739) (lf 134701315325990) (lf 34638576115739) (lf 34638576115739)) (node (lf 7986536471) (lf 909828289865531414) (lf 7986536471) (lf 7986536471)) (lf 140203773386943)) (node (node (lf 106113677893777) (lf 7822320312737077985344) (lf 106113677893777) (lf 106113677893777)) (node (lf 869299194305118384) (lf 6051207670890045292552) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140202833862875) (lf 8781541979780278698016) (lf 140202833862875) (lf 140202833862875)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 7822338331533634011208) (lf 15235113123) (lf 15235113123)) (node (lf 42336097181763) (lf 7969714090555602108424) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321377) (lf 7305766427282834440228) (lf 15101321377) (lf 15101321377))) (node (node (lf 112710479126669) (lf 1035937872303685643) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299309580) (lf 9150621008329054142554) (lf 26391299309580) (lf 26391299309580)) (node (lf 119310502109321) (lf 6051225687487578062860) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960203) (lf 972881985465417790) (lf 16040960203) (lf 16040960203))) (node (node (lf 3557007381) (lf 9150422815860589019164) (lf 3557007381) (lf 3557007381)) (node (lf 16174686353) (lf 1103466581167652886) (lf 16174686353) (lf 16174686353)) (node (lf 16175079625) (lf 855785094202769428) (lf 16175079625) (lf 16175079625)) (lf 2023635)) (node (node (lf 88521223348365) (lf 1008916274136809524) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559197) (lf 16443179112) (lf 12953559197) (lf 12953559197)) (node (lf 8120901717) (lf 8191327228716233981974) (lf 8120901717) (lf 8120901717)) (lf 3326217))) (node (node (node (lf 1409392645) (lf 1116978478823964700) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 8855419050058031251528) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 7305703361494888349704) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 972878685722574886) (lf 1876069) (lf 1876069))) (node (node (lf 1187979) (lf 1026940571136852058) (lf 1187979) (lf 1187979)) (node (lf 8707655931444491223180) (lf 9372026978707803340900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698537163) (lf 765688909446594572) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 1071978769453793374) (lf 16175177957) (lf 16175177957))) (node (node (lf 86871553228934) (lf 8265096193911231774748) (lf 86871553228934) (lf 86871553228934)) (node (lf 3557064724) (lf 1103500666297057306) (lf 3557064724) (lf 3557064724)) (node (lf 14295916739) (lf 8781623037976501747732) (lf 14295916739) (lf 14295916739)) (lf 17114800375)) (node (node (lf 6375596059) (lf 1035953265466703924) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 1103500669518282826) (lf 12953575599) (lf 12953575599)) (node (lf 52232909840411) (lf 882790196339834906) (lf 52232909840411) (lf 52232909840411)) (lf 3293467))) (node (node (node (lf 7231862348606289805445) (lf 116557292929076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11208532105) (lf 9150539935839179931724) (lf 11208532105) (lf 11208532105)) (node (lf 6912794691) (lf 8191246156226359771144) (lf 6912794691) (lf 6912794691)) (node (lf 1892455) (lf 792726999885283370) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 1035953265466703883) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 1103486371437723656) (lf 11879702695) (lf 11879702695)) (node (lf 15906480269) (lf 7969903243938975268876) (lf 15906480269) (lf 15906480269)) (node (lf 132507192058031) (lf 8191327254005001420868) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85231410240267290920763402) (lf 1116987273641361452) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855785096216887446) (lf 1103489671851704356) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1098997070630109332) (lf 7969741119849947774998) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2007277)) (node (node (lf 35736342749213) (lf 9150485882748046737466) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362584096) (lf 7969624018563054534664) (lf 4362584096) (lf 4362584096)) (node (lf 69825498701915) (lf 972878685319921696) (lf 69825498701915) (lf 69825498701915)) (lf 3309867))) (node (node (node (lf 106507) (lf 954868683179196480) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 8855446078252865290324) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57730333745223) (lf 7010429357724455305228) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243941) (lf 882806693846089776) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1204243) (lf 1144050653250650119) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 134699570495500) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 6051252713483388846100) (lf 16040714443) (lf 16040714443)) (node (lf 7584153648) (lf 8781623067663315697738) (lf 7584153648) (lf 7584153648))) (node (node (lf 8043618171440365453450) (lf 8412697176895033917484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34088820228122) (lf 1103489672254357546) (lf 34088820228122) (lf 34088820228122)) (node (lf 1777753) (lf 7305766419586253045782) (lf 1777753) (lf 1777753)) (lf 140203706269886)) (node (node (lf 864779649745649808) (lf 8855337980866691924032) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 869298094524989600) (lf 7231799291609604079624) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 140202699612367) (lf 972865487422292000) (lf 140202699612367) (lf 140202699612367)) (lf 3211591))))) (node (node (node (node (node (lf 548871) (lf 3195211) (lf 548871) (lf 548871)) (node (lf 1008911880453062800) (lf 9150539929242110165056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13356277955) (lf 675614717875765256) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161129118) (lf 7969759141945038684196) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1269899) (lf 1035933474257109003) (lf 1269899) (lf 1269899)) (node (lf 11611234467) (lf 9150611997831264501844) (lf 11611234467) (lf 11611234467)) (node (lf 57729259970569) (lf 8191020978444014092300) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 7305766433879904206896) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12013707411) (lf 7822194192156302082076) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 1103475377126588436) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101190349) (lf 7969714097152671875092) (lf 15101190349) (lf 15101190349)) (lf 974931)) (node (node (lf 15944730714125) (lf 9150611975841031946284) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 1103486374122078256) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 8191237156723686408214) (lf 6510288969) (lf 6510288969)) (lf 3227907))) (node (node (node (lf 1335435) (lf 9060122635) (lf 1335435) (lf 1335435)) (node (lf 55528894275619) (lf 8855355999663247949896) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 7969732104954111623176) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 8781541981979301953572) (lf 6913024067) (lf 6913024067))) (node (node (lf 112711552966797) (lf 1026932871938015243) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 9150612004428334268512) (lf 97318390292621) (lf 97318390292621)) (node (lf 50032947060803) (lf 828750301761896460) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040681643) (lf 909835988728627270) (lf 16040681643) (lf 16040681643))) (node (node (lf 46732801187861) (lf 9371810766343270563868) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 1103478675795738646) (lf 3557187619) (lf 3557187619)) (node (lf 1008919579920498832) (lf 1071957876316946452) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 1108019663920054450)) (node (node (lf 846764701413228692) (lf 1117004865827602484) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356244511) (lf 1103503967247908926) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709622493385) (lf 7305631313796454940698) (lf 123709622493385) (lf 123709622493385)) (lf 3326221))) (node (node (node (lf 4630814725) (lf 1035922481355735084) (lf 4630814725) (lf 4630814725)) (node (lf 1324114368157466630) (lf 9150593976835685220424) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 125907840311429) (lf 972878683709308936) (lf 125907840311429) (lf 125907840311429)) (node (lf 57181383442500) (lf 7969885243834116915238) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1302667) (lf 1117012563684425818) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 9372063014101892137072) (lf 3288719403) (lf 3288719403)) (node (lf 5167988804) (lf 972878683977744396) (lf 5167988804) (lf 5167988804)) (node (lf 15906480301) (lf 8191246185913173721150) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972959255) (lf 8855419025868775440412) (lf 5972959255) (lf 5972959255)) (node (lf 12819308695) (lf 1103486373048336416) (lf 12819308695) (lf 12819308695)) (node (lf 1744981) (lf 7305631311597431685142) (lf 1744981) (lf 1744981)) (lf 2023655)) (node (node (lf 10805829783) (lf 1117024657037197364) (lf 10805829783) (lf 10805829783)) (node (lf 12819325103) (lf 1103512765085892696) (lf 12819325103) (lf 12819325103)) (node (lf 50033282596890) (lf 828753601639006240) (lf 50033282596890) (lf 50033282596890)) (lf 3309861))) (node (node (node (lf 581639) (lf 136348502523956) (lf 581639) (lf 581639)) (node (lf 11879620745) (lf 9150611993433217990732) (lf 11879620745) (lf 11879620745)) (node (lf 127007486189767) (lf 8781623031379431981064) (lf 127007486189767) (lf 127007486189767)) (node (lf 4353927054535982596166) (lf 101166479114282) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 3288604689) (lf 1080990363466727526) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 134699302060040) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 6051207677487115059220) (lf 6375989323) (lf 6375989323)) (node (lf 16040911023) (lf 8191264204709729747014) (lf 16040911023) (lf 16040911023))) (node (node (lf 120407194837147) (lf 9150449846254446313516) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107989973884518550) (lf 134701181108260) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6376071239) (lf 7453250300183650320406) (lf 6376071239) (lf 6376071239)) (lf 69826438225983)) (node (node (lf 53330676293661) (lf 9150539925943575281722) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389105) (lf 828743704423596040) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376087631) (lf 7305793446681575456800) (lf 6376087631) (lf 6376087631)) (lf 3309873)))) (node (node (node (node (lf 548899) (lf 3277151) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 9371927879724791709760) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 7453178234893030866952) (lf 13624729795) (lf 13624729795)) (node (lf 6510329944) (lf 8191147092427720228900) (lf 6510329944) (lf 6510329944))) (node (node (lf 42333143965709) (lf 1116998270033264704) (lf 42333143965709) (lf 42333143965709)) (node (lf 6862972516324592599178) (lf 9372062998708729348180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502125765) (lf 6051207673089068548108) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642313) (lf 7969885249331675054128) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161207443) (lf 9150359765465805717532) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 1103489670777962516) (lf 12953460909) (lf 12953460909)) (node (lf 16175079631) (lf 6493992585651732906004) (lf 16175079631) (lf 16175079631)) (lf 679987)) (node (node (lf 15944663597068) (lf 900822184887795764) (lf 15944663597068) (lf 15944663597068)) (node (lf 855787295844155546) (lf 1103500667773452336) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 729161) (lf 8191246163922941165590) (lf 729161) (lf 729161)) (lf 3318163))) (node (node (node (lf 1597603) (lf 85771235524636) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 8412670170690432434248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853827) (lf 7969741112153366380552) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 828759099599880230) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046286980976582794) (lf 1035944471588290644) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 9150666047623862812768) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175256455500754599946) (lf 8191075021639542636556) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857723052202) (lf 1071965575314260038) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 85771907383428) (lf 8265042150715703230492) (lf 85771907383428) (lf 85771907383428)) (node (lf 1466515) (lf 1103490770423824406) (lf 1466515) (lf 1466515)) (node (lf 1080987069563076752) (lf 7969885233938512265236) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 2023543)) (node (node (lf 1302559) (lf 1117009263874179124) (lf 1302559) (lf 1302559)) (node (lf 11732417495893935505438) (lf 1103503967650562116) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1117015867454554312) (lf 7969759136447480545306) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3260687))) (node (node (node (lf 13221568645) (lf 1116987273641295883) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 9150611991234194735176) (lf 15503515811) (lf 15503515811)) (node (lf 8412634141899923931268) (lf 7969849198544423469064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 972868785957175334) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433735) (lf 1035951066443415563) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 1103466580228128776) (lf 3154468903) (lf 3154468903)) (node (lf 5167939596) (lf 7969849200743446724620) (lf 5167939596) (lf 5167939596)) (node (lf 110621361578709332299202606) (lf 8191327250706466537534) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5972860937) (lf 9371954881531346681884) (lf 5972860937) (lf 5972860937)) (node (lf 16577405079) (lf 1103500666699710496) (lf 16577405079) (lf 16577405079)) (node (lf 46734747664404) (lf 720658410730946582) (lf 46734747664404) (lf 46734747664404)) (lf 8121139288)) (node (node (lf 12819095707) (lf 7527172404258653405242) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866527) (lf 5534653800828964536328) (lf 140200551866527) (lf 140200551866527)) (node (lf 120410684874907) (lf 7305676353091263610912) (lf 120410684874907) (lf 120410684874907)) (lf 3260711))) (node (node (node (lf 1630343) (lf 900822189115768890) (lf 1630343) (lf 1630343)) (node (lf 101166882275492) (lf 9372062994310682837068) (lf 101166882275492) (lf 101166882275492)) (node (lf 1035937878814244998) (lf 5682263784414951669772) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 882798992432857130) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187981) (lf 1117019160754192486) (lf 1187981) (lf 1187981)) (node (lf 8781505959783715651750) (lf 1103472078054785036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449862223) (lf 7453160227091591118868) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 972886378143219782) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008776339) (lf 8265042159511796252716) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711688377) (lf 1103489671985922086) (lf 16711688377) (lf 16711688377)) (node (lf 6376022039) (lf 7969786155846221561878) (lf 6376022039) (lf 6376022039)) (lf 140204310388959)) (node (node (lf 106113677910173) (lf 9150620990736868098106) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171361) (lf 666607518621007880) (lf 106115557171361) (lf 106115557171361)) (node (lf 8523603999) (lf 7969885240535582031904) (lf 8523603999) (lf 8523603999)) (lf 3277119)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 9150620994035402981440) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 828750301493461000) (lf 15235375299) (lf 15235375299)) (node (lf 6510280736) (lf 972878685588357156) (lf 6510280736) (lf 6510280736))) (node (node (lf 81000834017446539126980612) (lf 1026930672914726923) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 9150593986731289870426) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125705) (lf 7453160222693544607756) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282196226605860044872) (lf 972874283515314224) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1220629) (lf 1116978477548339228) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 1103503964429336596) (lf 132504104607917) (lf 132504104607917)) (node (lf 16175079629) (lf 828755799856988180) (lf 16175079629) (lf 16175079629)) (lf 2007251)) (node (node (lf 86322065875085) (lf 918844280247222324) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 134703463465030) (lf 12685107373) (lf 12685107373)) (node (lf 6510288981) (lf 8191264178321450680342) (lf 6510288981) (lf 6510288981)) (lf 3211529))) (node (node (node (lf 1409359877) (lf 1035913683047514123) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 8265123239698251857992) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182403) (lf 7305676339897124077576) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 882806693175001126) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 1117009263874179083) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 9150621013826612281444) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980291) (lf 828753600296828940) (lf 13758980291) (lf 13758980291)) (node (lf 1941733) (lf 118759604682840) (lf 1941733) (lf 1941733))) (node (node (lf 116558702747780) (lf 9150485866255372320796) (lf 116558702747780) (lf 116558702747780)) (node (lf 3557179428) (lf 1103512760656707606) (lf 3557179428) (lf 3557179428)) (node (lf 745555) (lf 7969903248337021779988) (lf 745555) (lf 745555)) (lf 8523800679)) (node (node (lf 6375612447) (lf 1144034160575987764) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405487) (lf 1103503967784779846) (lf 106115691405487) (lf 106115691405487)) (node (lf 136354476007624) (lf 972878684917268506) (lf 136354476007624) (lf 136354476007624)) (lf 3195163))) (node (node (node (lf 11074183301) (lf 109960223064116) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 9372062992111659581512) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 882780300735184904) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 828759099868315690) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695919) (lf 1117015862219309152) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 1103475376321282056) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 8191246158425383026700) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194319) (lf 891820485338775620) (lf 16175194319) (lf 16175194319))) (node (node (lf 50029859676187) (lf 9150666010240467468316) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819161239) (lf 1103478676735262756) (lf 12819161239) (lf 12819161239)) (node (lf 117112149942421) (lf 7453223278585886048278) (lf 117112149942421) (lf 117112149942421)) (lf 1121531563521802424)) (node (node (lf 14966841503) (lf 8412616119798322495546) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 6272523563778688778248) (lf 1581121) (lf 1581121)) (node (lf 120410617757850) (lf 882806692772347936) (lf 120410617757850) (lf 120410617757850)) (lf 3195179))) (node (node (node (lf 13490069641) (lf 1116994971498381370) (lf 13490069641) (lf 13490069641)) (node (lf 101166882259080) (lf 9371927890719907987540) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933166964805) (lf 6272559594774731063308) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108012517094375590) (lf 7969903260431649685546) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11879587985) (lf 1117024658043895920) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 1103490769752735756) (lf 35737416605713) (lf 35737416605713)) (node (lf 1958095) (lf 6051225691885624573972) (lf 1958095) (lf 1958095)) (node (lf 7584202856) (lf 1071965570348154950) (lf 7584202856) (lf 7584202856))) (node (node (lf 6862900449933387776138) (lf 8265096202707324796972) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 1103512761730449446) (lf 34638576050203) (lf 34638576050203)) (node (lf 531476438982475846) (lf 972878684648833046) (lf 531476438982475846) (lf 531476438982475846)) (lf 140204243271902)) (node (node (lf 123705863938193) (lf 8043681241621995257920) (lf 123705863938193) (lf 123705863938193)) (node (lf 869299194305118368) (lf 6124994647185017716744) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123710025195679) (lf 7969903254934091546656) (lf 123710025195679) (lf 123710025195679)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 8043699260418551283784) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 8191075019440519381000) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101272225) (lf 7969849213937586257956) (lf 15101272225) (lf 15101272225))) (node (node (lf 112711552868493) (lf 1080973871060746312) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741830492172) (lf 9371981937213971415130) (lf 24741830492172) (lf 24741830492172)) (node (lf 14564270217) (lf 828747003226963980) (lf 14564270217) (lf 14564270217)) (node (lf 16040960171) (lf 104465953521726) (lf 16040960171) (lf 16040960171))) (node (node (lf 5704491029) (lf 7379562406379015110684) (lf 5704491029) (lf 5704491029)) (node (lf 132504104607889) (lf 1103469879702585366) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101141137) (lf 891813891221798932) (lf 15101141137) (lf 15101141137)) (lf 2023603)) (node (node (lf 103914654638229) (lf 1026930672914726964) (lf 103914654638229) (lf 103914654638229)) (node (lf 12684992669) (lf 134706147819630) (lf 12684992669) (lf 12684992669)) (node (lf 66526963769417) (lf 972859989864153110) (lf 66526963769417) (lf 66526963769417)) (lf 3178765))) (node (node (node (lf 2483134469) (lf 900814492802809900) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 9150566955237920948296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 7969786148149640167432) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139264581) (lf 999900283486847014) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1187975) (lf 1035947767908483083) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 9372063007504822370404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504387) (lf 7969786150348663422988) (lf 14698504387) (lf 14698504387)) (node (lf 16175177933) (lf 130854232637544) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214780949) (lf 8486457122796149047324) (lf 2214780949) (lf 2214780949)) (node (lf 12819308723) (lf 134700510019610) (lf 12819308723) (lf 12819308723)) (node (lf 14295916691) (lf 999880488116797460) (lf 14295916691) (lf 14295916691)) (lf 16712130791)) (node (node (lf 4228112407) (lf 1080989262411497524) (lf 4228112407) (lf 4228112407)) (node (lf 12953575583) (lf 134703731245130) (lf 12953575583) (lf 12953575583)) (node (lf 50033349713947) (lf 7453376403172240179226) (lf 50033349713947) (lf 50033349713947)) (lf 3211553))) (node (node (node (lf 1105927) (lf 116557561364532) (lf 1105927) (lf 1105927)) (node (lf 12416589991) (lf 9150566957436944203852) (lf 12416589991) (lf 12416589991)) (node (lf 6912860231) (lf 891787499989942280) (lf 6912860231) (lf 6912860231)) (node (lf 61029942616135) (lf 882806693443436586) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731789) (lf 1117018059967332359) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 1103489669972656136) (lf 12819243183) (lf 12819243183)) (node (lf 130305886822541) (lf 8191327223218675843084) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735759) (lf 972885278631592004) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85232590831888008332066826) (lf 7379535393577343860780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107989974287270054) (lf 1103490771363348516) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9002984002601856041108) (lf 8191102048734865047574) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007229)) (node (node (lf 4362346525) (lf 8412634134196832010298) (lf 4362346525) (lf 4362346525)) (node (lf 35738289045536) (lf 630578721601978376) (lf 35738289045536) (lf 35738289045536)) (node (lf 6510338127) (lf 999900283084193824) (lf 6510338127) (lf 6510338127)) (lf 3178801))) (node (node (node (lf 221195) (lf 981890280943468608) (lf 221195) (lf 221195)) (node (lf 10994520702000933650442) (lf 9150593983432754987092) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933166964745) (lf 7231790286609372577804) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755045) (lf 891813893100847152) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812111379) (lf 1144050653854679160) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 1103464382010146836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972615) (lf 828750302298767380) (lf 14966972615) (lf 14966972615)) (node (lf 16175194289) (lf 999917871512141912) (lf 16175194289) (lf 16175194289))) (node (node (lf 8043618172539877081226) (lf 8486484153190006341676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 32438948806682) (lf 1103490771766001706) (lf 32438948806682) (lf 32438948806682)) (node (lf 6510288981) (lf 7969849206241004863510) (lf 6510288981) (lf 6510288981)) (lf 1148553160883421374)) (node (node (lf 1008894837821505680) (lf 9150485886046581620800) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1597507) (lf 7305586267904576503816) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 8781623044573571514400) (lf 140202699612319) (lf 140202699612319)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p39689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5da0bec08702f911be037846e88e301bc23850638e7e0c7a7a7c40f1e9d081e0278206a0c30bb47f047d58faa09f282fc6c30ec5409631c80309f7b13743b147db856a1d8a3dfc2cb01ce0f6417e47bb810206ec1bb87bb02b91ede04087c10f7e206c41287db0f6e40923ebcfbd0fad3d0e30e8f42a0bb187c10047ef8bd2179c3f7505b8c3e14b282cc1cb0c3607fa82bc61b040111ce0378472a0ab072c3055053892614b23ddc7bb04fd414630d81cb0c11403e7aa86088fbb1b543be47bb8fba1eea7d0c0f90a511fc640887f08f9b0b5403281bb201e1f347d047ed85aa06ec1bb8fa107661f363e688210fd920363f9880c8f6b208c3da504f80fa038414c803f01253fc613183668fa300447f887d0a09b00b4229504b820a00c2824c1c701b13f6e7ed827e9e4b013c7925047853203847cf424580ca09123d7c1d506cd02ee3d780ba8f1301943c4504581f613cc06c504381f6410627a80d8a07f200c04b503d8612036281dc0ef035940e63fd8794a03f018480f47ab8176201c3d55037880a12ba81ac0fb01b140ce1678fa0a06303ec816502f8ffa201e4128806a05b022416d80d88f53018405d87a910461e5403980031f4540ae07b81fea0530fcc0fe502780da0b7406c502584fe00340ae5023806a025a810c0e509ca1ffa80fc3011eba3e8280ec0e509d6198c3ff47b38f6602ea80dc0bb0f52208c3ca8072a0330dd438847ff890201843ff47ef81761ebc40d87ef0765405e3d480ba941f1d9c1ec85bd141d40561bb83b29f473e8c122501387460d9a808c057025d403e1bb83aea01b1e643f1500b87b20c02804c7670761401e40d87ee8f0b004405d87850f054016081900380d6075409e47bd837601fc1d7815d0fe220443de4803900602ea800c7ab01751e2e1bb80bb0f1605727ffc34507f13ff63cc87a284f70ddc13d4ffb8a6e176c2e14ff98bb62aa27fbc08104f53fd61d483da8fbb206c3ed47a58fba20443d24ff384fa129c3ee80111fe320443c647b18f6202ea7adc32506711f563ea8f5b05f93fbe192837e9fdb0da41fa4feb84be0d9a7f4c1f907f13f9e39c85e10ed93f9612d83669f3703ac7cd4fe38bd226027f0c4f701b11f2607487c89fbf0c9419b4fdd84fa3f6e05d87850fad3f6641187d49faf075c06c424b841e19941254fd590421f323ccc8210f313f4e07c861f04093f463eb8fbd05fd3e760258f528f4320943d047ad9f3a0bfa3c4c0bb0f5a1e243e682489f9f20943eb4fc583f20ff24a8c0651f8924360d8818501760254401c7a910461e7a3e4c085009202a23c9c90d122a08ac4a8478f8092012c0d54781900602ec3c987b2800b1f243e887810f1e1e5440080049f9b1eb405d47ff81761ea43d687810f121e543ff8005800a01ca7e5c0bb08c21eb47e4c8210ffd3f1e3e8881110013f1610782449f8706740fe4fc181b2009409e4fbf81260bf43d08fbd904a1f827ddc08b1f7313c406c47e78f1e1f9a002c00508c13e6e042819d1f353ede40d87ba9f6b12342274fb387d207f27d4cfa90f913ec641187c89f5f20943db47fb90461fea3c5c7b70f0b20943d5400782be1edc3dd87850f161eac40580bb000e12a27d6c3eb07a93eae3dd881b101505ee043817a9f53208c3ca4fa78e721daa7d2c78f0fa13e8e3e880bb0f1e1ec20bfc08702fd3e86107824282ff042c0bf4f9f85fa3e7605d87df10461ea27cdc05101513e6639b876a9f2f021c0bf4f958e621d327c9c6db0ef13e4639684390ab502761ce809c9f1f1cf41b547538e5216ac3a94f8d83c218427c5c15903153e26398876c9f0f0bc41ed47558e820dae394836b0ea93e162be86109f07162c7be4f8183ae0f5406b86089ee71d047b94f7f8e521d527bec1e90c213dee10a80309ef307a41ee4f778a6e170a7bac1e707b93dce394836f0ead3dc639e8778863f1ca43a9430d863e0c3406c409d83ea02740d44f6f8e2a3c727b6c2e5051d14be38d87150b521d4a292c525018a14ba7b5c72b0ab53da62c08f678a66152a7b2c017005a11327b1c21305520a3a7b0c3bb07193cb6083812e94d3103c7964a65820604ba4f0c9e114ca19f43448a6a94cb29b433f8a6893c3299c532868314c5277e4ef89e30d1227827afc2ff1ebb1f247adc8230fbd3d661cb83908fd3208c3f44f5787361d8a7aac0c501aa07fa235c06f08d53d4e03480f100f13d4606580d10061085610a82170e4d3d3e03784f908d53d3603787530e7e11ca7a5c98b072e27c27a4c06901f2127c03c4f478a0603627a2c1090a893d0e27a8f3e9e8334e4679856d1a613cfe0e586028eb31cfc3ac4f3d8bba184a79dc0f11e73071c0ff420781e201a424e80788403081c06082008eb716b43ad4f378e521d6a79ac7290e7a1d5a799c61d1e6313d42964f2f85c21bc2796c08b09f21302791c08b08123c8a795c4f30c0b01bc246840708d9180630280d50c013ca60e5861d09ea181a793c06909e612542364f2580d203d424d80789e47134427884c09e4313cc24a846a9e3f0e7c3b14f1d873a1d8a10cc219051d3c6e392871d039a073c1b04f198a16147c06c4f178e6a16443a74f15822605e253ec5890b0629f2789c53d0a7e00c2788c74f0e120cda787c2f90df93c362ed8f0b8a6e1702784c5890b1a27e2783ca110b0e27fa782c2f90535) (ReplayFast.packedGroup 6 0x2041cb9140a2b3171c45f51258dc21b7c89251579152108426451558dc203628a9c7450ef5454639a874ea29f07dc0f880d8a29b0be414e407ba25a22fc03d913b11511716093818e80f7171446785f500f6452e25c85d080f712e42e288cf0bea20a403d85d50e3a1dec0e7877705da1ba428c80d8a293169c89cc43d0ab544b603f80830a6e171a895c3a307b92cf638a86aa910f0a2435645c5a27a183403f85c5117e44e4443913f10e244ac3b1872d0e5222c44768595225a20dc0b685b31679450e3168654a27301fc0409139228144fe03f8081227d44e689e9139072a0eec3b187790e5a1ca439586d5116223b446e88e90b2a448e39a86890e95171689e85c5106e01fc04191430ec61cb489188b0a28701fc04185c700fe0204387837f225a21c41ca88868b8b44f489c807f0106448c2e288b10bb21cb43bd87630746450a8a3c39910e14516144838aa28701fc040839906fa21c28a0c871227f3fbc431513da2761ae4454513b810601f426551398e7a23b489bc589226b1cbc3a75133861e0fd2898c4cb115144be3b9838ca25b01fc03e9128a25701fc03e8399106e44a60f3818ca24f13d4892c52301b1448e29a85c6a24301944008fc91f4a3f340048244a23f021407580d8a23b02741ce80d9010a06a288dc407091e11aa88cc0550155430e07c90c2a22f1014240903988c240e40395115839603e482051138312024a888c03b01ca121c039510f8c661aaa1d7c2cb07b21ec43f883aea21b03842628041012d442e02480aaa2131b1c27051078b963c52879c105038a064c0bb50a38d6e428a7e8c17702f6044c2e84fc3852608347e84f9b81ee43cc7e142b19f36067402882b3056204dc882c72d0ec5440e2808418a203124c8779092a1ff074c09e50fd807201ca87dd0a10de1409631d9024a1f316ec30150f789ea182287ac66b0cda1c9a856c493215943ce7cd819d00a20acc09b872d07e141a60c29068a1e31d143bb50ef86860d3c876c41308221c9a3c5c08105a21e2a7edc08105a20ddc7ed50eb9f5209121f8c3f10ec543a60d08762a1cf124c23850e5a00e4192871c6df0eed40a607b9028a1c301ac0e980d8a1bf187410250dd87da1d8a814c1c72051436e35c86b0a1b31ba43bb50d78c5a194a86ac6b521a71b5435750d187aa0e6485d504980d64122867c0d303f9433637f8320a197189432550c981ae149a863c0f70a5243163808762a1871874101400d86ee0b443da8fd9217e003413f50c18d7e1d8a85fc3770376057285ec1c903f942ee1958390a1730ee406c50b785be075c82150b583ae3d1a3e2c20d04fa1f1411750b38de242c631986b0a15f1b5c06c506183a601ac83050ad827a00b423550ab8fb2114284cc503213142a627f8472a14f0b2433086f50d993d1e1768f46a14b13fc23850a38c5a1ac2850c6330ced427e35a86b0a13b074c81b509b880e13fc2354ef99dfa13bc77c50998eea4222834c29720d1425e1928378a12b13cc847509389e611aa848cfb12065423e203846aa11b00bc227508b8e521d8a7afc2c90cc21bd47af8244a1130bb43785087830204ba842c6b10c5a18ec11f47db8c32180a15bc2b70fb5420e10a823ea10301cc83fcfa9206541f63cc8072a0f713cc23950798d760aea83bc2ed057b140406c42b9857a1d8415c4fd1858e3f4413e42b580a603ac15a81a1015141d635c8762a0e700ac09e5071805608fa7b7c43b0d863dbc329506f81de136c056506d880e11427dfc0ef01511f5614a82c701023efc00187d4a0d71aec15f5069807e083404987a504f9419e0408293041a1f523ecc40d08161c9a3e2c7c50fb1411e164904581c200fc14c8fbea07f03e42935037820604f2808c1032021408e23a85b6a0430da4102436585a20ddc107827f0fb23f54121435d86ba1c7c1b2501f84923f1e7e38460a03b071c07c81fc800f020c00347d5858e1f527dfc07d1f7d405e03e9046a01701f481f4fa380ca3e8a486c0df12193d3604190209e130b2480e4f078592407a002c06700091eee16887ba8fdb01943f6427b810209ea412c2cb2015208e04190368497019c12548218e523d3240fcf091e0d20760379044903701f4811475b8e521d6a039c06100e5057603f815c84870194121409780fa025a13ec08104f9057e03f815e82c701fc0b1446180ce1182049c07d012512ae04184aa82c301fc0b0424780ca091a124c065049112a604184a8895b020c256409580fa025213fc08104fd12be04184ae8f0f20843c347c590421f1240ac823202d201641188048fe71fcc40f48138fe620523fcc7f30ff12046408881c901f204440947c790221f1a3fbc81b101d1f0640d87c08f0720943c147c3904a1fda3c8c8250f8500463c880108f1b1e3400847878f0e00423c1c783002141961bb81bb05a20eba819c06520653db60448f6c8eb31ca43ac4f2d80ae3cb27b1c0891ec53c860378f209e6703e479944c181161302058c085016102b604280ac8cab1cac32a428f81120a3a10cc08904311576396855c88db01bc236407980d201e2055c085015502a604280a8815f0214057413d80d604f2329c72b0ca5196e395865a8caf1cac32b46598e5619622b1c72d0ac5157e396855e8ab71cb42ad45618e5a15823abc7290ead3c560438f1482f3021c0bc4177810e)) (q (ReplayFast.packedGroup 6 0x4a6c0a2814b19d54a6e67f81411a854a667818762a52f05146ef5295819a02fc949c205073a07fa781c0d1017e14b435f85269cab01ac0348c05183e04fc5f64e538de239267818e531c92197c72a4f039e063bcc3308ef49e07198c3328f02a5230db422a5131873e44c2947c16d034d4a36178827099d301bc036806b028a052c6748ced0cc633d2945c06f00da1b6c33c528987764a1e1ca83f8a50b01b403583cb06560d9a941c62b0ced4a0639d8862a4ff01b403583c106b949f635386a90ce149ee1648fa2800b001412252798e421c9410f5277865649d61cb838ca4e7073409e5271841649be16b8244a4db156c099526b809203a403c52698a0211b2933c6330d65499606a80c50409498e37292618c6619c292fc4d724bb1024260525b81fe061c0af52598e8a1de292bc5cb1f2d49561cc8762a4a7018c0e087b0a4a3105c393524f817e02f420480590061493622480570cb1492e0cc8136a4930e7c0d481ad020a3e5a89fc6e30ef121760c183e090630e5489f482d90ba20b4091883090bb047c08e885c9f8301ac7e0524781220642922c73d063d490e1ca8762a4831b6c91fc7430eed48f6399874aa0f741ec250523b8e1a0cea91cc74507821dea91bc6490e0a1d3291ac53b0c3a187c2e990f311e53fa63b08fe8a46707248cc52318ec206a40d38051015921c631690a310e21aaa917c4b909c148b63158652a4571a04914c6250c8d455e32a865300b6455a8c3d1870671489e1cf86c7014e0afa912c431088200c2826c0172099488e02a80b0a163022c04490b0a4430bc437c521f985238dc23d8e38a1d743ac039521d8bb2184a90dce6719960a547425219823e47d27c9c7431f2532e614c8cb8a42f022c04385d4a42b1cf47bf5213880a1e12901c08b0112428c0428029002a1ae490150d38d6a434a908c6bd0ec5483e1158fdea41b1b24359520b8d621acc35a86f09b7317746dc52098d921daa903c6d30e05481667f8cf9030a31ea901c4e10a221142900c5a70ab547fe1cd808501120c5c8f551f7873a021404391f6a3fb08ac64e51fb99fa061463944a7894a129c3c251f98116021c2fa85d4a3ef07e40d4485f8b2a45a2419c08b010e47ba417c82f023e047442f482f905e048c41951f58a6616142a651f3824615328f8c085010e06a28f7c53b0bad47b62ec85c2a3d71b0415f51e9806a445e2729116a1a7022c04490d2a3cf0c941bd51e5888608fa8f1c5dd0b8520de1cd8836a3c314d42a651df830e32b28eecd211b6e061c66351db80aa02b2385c7050e1615da8ecc21b043a1c9a8ebc081058e1ec28ead159073e02aa8e9c609018214aa8e8c0fb0a55473e04184e71029473616a81c31f99472e2088472a39301448e3c0ed054e02b28e2c0f72387072406c51c18ba63c8a8dfc0f7039603628dec5590c3e16c28ddc50108e146e616d82a3236f084c14751b5809a01e28d9c68d0d1229428d8c6830d0e19fc52651af8d9629528d6c6871e02393c3328eeea35714d42e151a98d1219328d3d19901b2021c1c851a585f20f6a8d1cc85029231b28d0c6b30d7213028cfc5bd0951467602b8132a3373ff4049519981120b9406c51978d721ab28cac1111f2d464e3c18796a32318d47fbc7470e4d1f5e16382fd0fae3fda13ec2c7041a0a4c13e518f89da197c230458189f216028c6c3871ed9462604884ce85670acc8a0c0ed015944fe1da832b071544c605381ac91db42dc1fe48cf8c4a1922458c5330afe1532431c6250e2120de18783fc88ab1d047bf4137820a05da098c137002e04c203dc08300fa01ec22a913f119e1444898407b80fa218c41b807f031a063c03d81e1119d01ee431883700f623b42d4811f116144fe431883700fe01f40f0818ca27b1d0418f48dd8e42194a44ec53b0ab5218e89f886290e30b9c7b1486380f623b4394913d0ec5212635a87628eaf03bc2954581881e11b222ac45510e2045c44e87570e3a156c45885330b02153222ac07b11da1ca422a886310921b1c8a0876290c7227420d845510c63da445848638886218c46e48a980fa0204264c22b053d1156454841b010601f4264444b8896006c22a515981de02b28abc4090899218e040807d053e08ac431487180f623b444e915911621ca443887630a6616042a6913f023e20da438c89d22b222c4041807d0d72455a3abc07b11da1d5c03d836d11d901ee438807b116246242be9159a2b215728c5c5dd0c2123ce29d855c80f701ec47987310b061d3a8c4c07b22de23ca8c3c70d0c8d451e29d8560a27f44fc8a3518182da06aa8b1c31b0e0523a621e856288171c8432a865300b6102c22648bf88861962438c871117e045c03f80830b8e1c3c8b1487190e2462435a88e890e3461c08b88709f130a247ac487180f623cc03f807d031e20dc89f8871230205b47c485d90ba5462603d88f30e621adc46e86890e99461e08b85310a7622c48c2c5830a99460e31686aaa3030e8c1cc816d071a45fe38c8762a2fb07e41fb517b87460e328bcc5e10c1d45de39885a30e9d45d60b685d2a2e70c8c19c51718c6200c28acc07f010614c429d9158a2df1cc43a7516d86360ff28b5c2e507a945a62a687070e9d459e0f48616a2cb1c1432351638672218a8b0c12d0ac1457e318862f0061457629d85d0a2b71c742e8514180fe) (q (ReplayFast.packedGroup 6 0x304c037806b0c3a315462bcd8d028a37ba4a8c2cf12a13156111848903d622b4609861d188301bc61c8df289b3034405f84d9258214a261cc06b00de05146c84c2791ee0be44454c1380de3bb42448ef2908f007c009819f025d088e0f588ad18aa01ac034861d04462fec6238147182d088e0f58679115a315430e806f00d601a46098223108e11f45ff8147183530461cb8176908f211c11148618f221f82423c61d00d601a46038147184120d614c87ac88b3317c23b8c56844701a405f847501a214a4572929d17ba319495c801f0026361c0368069185e01bc62d86632572187460e80df00fa01ac60181b308b2310437f867518ce0994423886105ae13b461382231f4511660368069185e01bc62d86630ec2037c03e806b180606cc067802105e20b243818459052a30e4147838507321b4c608818510691166379805f08b21eb295cc06915ca01bc62d84750ec63194960847918a54a7605f801323aa45648d6c6c10ec5304e456806f00d2304c8d6928598b6314c23c8c64a3cb02fc00992d4a35b304c635c06f00d231ac628848318bd31ae0348c6a9a7f01bc0348ae515c211dc56f4c6b88ee11f462b4c138cf211d426c8c690ec631ac00f801300424a74609812e98d719e40f588ad09b211d46348c6b0ec6145c06780bf003e004c69f8c410642361e1cf812e988301bc0348c409a7f01b4034928c9883310461e847d187d34c61cd82c298d3008c009872d0e56114262ac06f00d2318c62e847d18d122b60f5867900de01a4456861918ba31a423c88cb18a9342e00f80130e5a04ca5f6c16d17cb0cac1c648cd8e8a4a12456c1eb115a11ec243806f0c323bca456c1eb115a19e2465c559253922b600f8013115a156409948ad80d6186430f8d87028a37a20f5d2c9115a07ac465848108b64bac46648cb83d64a444698069119623343438bed18c9232e23a80d1019a02fc68592a6915b07ac94888d300de01a44658be5115a16649618c5b1daa34a62438eee97cb4b2446580d1019a01bc5f68eed258e156a465c1eb2522234c23a88cb115a16642d784752522234c0378eef25ca1a1c46648cb83d619e494888d317ca01bc2ac844311961a345f68eee99d31c2419c4bed83d64a442c688d297cb11d4414c0d1017e149a33cc67903d601a40378be91a6211d406880cd017e34cc2448d2f0c324a44469852d0d0e4b84466467983d611d406880bf0cf211ec240847f25b634ec69f86190a5a3c0c69488cd19d21d8a33cc06917da11d433c9291112a16dc5f5467980d201ac5f0861d17c6051c30c8bea83d711d406880cd017e01a430686792522161c0f58bed17d614b429385af0c0614ec2b0844300d201b45f2806f17d22fbc6948663105223aa0f5c5870c1a4a4433c847500de01a40f585b718b531ae00f80130ec60e7409741eb8b0e19e40f58475252216dc23a80d1017e01a400f801300422b946138c650a4e3c0c8ce8479025e314c3b18c13873e47920f5c1eb0c2b161c30a41eb844219e423a80d1017e01b4034852d03d61bfc1384bdf8c5619520f5c4751e06034405f85270a5a0884036806925e209cc036806f0cea130c1108475252201a402f801f002607ac95f865b0b721cb43b1812f062606640d192b9105230c46358c1317be13b416b807f007e2432414c6870d1a236a0f5c06903d61d8c573847d15c907ae036806f0cea01ac03483ed25da167c8d68c67180630bc414888509da0b5c0d9820b03d63e8a978c06d044201a413852ef900e1f2a976c45b11d54bae23a80d1017e11fc77f8d290a594b9e0a28deaa5cb034406680bf00de3bb4685d2e10a5919e633c847500de342c9728489090e4b9c9758bb525d237ba975d29100de4afc5d58de725d33c0c96f52e7890e11d4948806f00d64b9c95f81451b054b9e244806f00d605146c652e588ea01bc7818bb900d6364496f92e3828a37ca685c475252211ec240847f1a1616dc76f4d0b88fe120433c847525224afc5e28f031a1637f496fd2950ec5342e23f929108ea19e4240806b08f605146cf92bf1b1119e623a80d1017e19e423d848108fe4b6c69f852d1e0634a4948876325be33a667492951a154b7e3a888ea9a53034406692e08cf311d494880d1019a02fc0378d311a6614b42938489090e34bc69492df0cf24b869458608a5bf11d4340868711c2110c2dc467991d61a3446d844310be22ba33ac6790e3619d296ec0cd017e081296dc02300261cb43958451161d4b6603792d9091211fc7564d719ae205146eb52d99d524b5e2408eb6a5ab068c05452d3a18a09d2968ce61052a39fa967c70f0e1215da966c06f00d6351c0a08d028e631cc43b452cb89721aaa964c47525894b1e29d8602a58b4a442db527b841649ea961c475252216ba960c02300261afc35e844ea57f15642dc528b8e864a2a817d02f09514af61cc83d4a577101425452b9909a219c11588e0a56f08ac32652b5819a02fc102929ea073003c0019038a5670db47bf528f87324a3a958c6bd0ca54abe21587c30f2d4ab61cd831707f94a7e0358069253d4aae39c876ca5531b143b1500da01a0bfa44ac58b0b1e2252953c06f00d601a46318c050ada3172952c7370d961da2951cc47028e2fea94fd29b253e2f9c0358069254304fc5fd529f80d64a6c0348c16a53b007c0098132a537) (ReplayFast.packedGroup 6 0x315426c876303362f444168bce833713ac0358069017e004c46591d503362ff426184d517e2100460080ff030616f42548fab02bd20b6035806918222b3445684d90ec6187c30c8c0518aa2fcc0f580cd003e00f406f8c0708f22ff45f48291073e0e5c889882d02ee1e7c2a98bf10f6a470492d85bd18012fa60348c1100d601b45fb88ad0cc613ac5668be9019e02fc6158bf5041649ec7d18bf905ae437419086ff181130ae0348c1100d601b45fb88ad0cc613ac5f4826517f20b243c444d988ea136461c4c1183d605046c18c1103d622b409f8c2b204611d4034872917fe34fc23c8c189b1314d42a54d83982222b40f5847518d2050494881170b6e2ffc30c85731ca934fe0348bff184134ee3e582449a5f186487c4d2b8da619d267ac5cd02f1314e1c08f62981f1cb45ebc7290b5d2f4603f807d0102033c0668069003e00846078bd117ae0e14147839f02ed303e03f8083017e01a4009819b23aa135460748cb98d2232a628c18903063282608cc11028207aa608c1eb028601a45728be9115a07ac23a80cd017e04fc60e8c511822314c1024c11822e0fbc94c8563182133b638e872506cd3146456847503d601a409f8c1d00d22b946288c538c3a15cc6314c5189b24b7a5f4c1eb00d22fa462881410286311a628cbe9115a01ac0348bfb08fe35da5f4c1eb022e4a7c23a806b17d22ca45ff4be980d207ac0a08adb022e4a7c23a8bfe9197136405f801309b631423e3c7c7045d22b646581eb17d222b2628d1d50ec52fa60a0806f00d6314a465c47517d231a45ff88ca97d3232c456806f08ea2fa45ff8d2898830be41f04c1183f220b25ffcced0c3e4b7a5f4c47500de31a45dc8bdb890e2eaa465c1eb1196045c96688ac8337033405f801f0026066c60880a8919722b40a581ea915b01bc03481eb00d62ffc46588ac921b062448647838102083c3c1490d81be0252465c06f00d22b8423a92e900d201bc465861f18b5232e034806f00d6050c5ff48ad827e306a423c71d0ab919e63908560883b110c46e856083d711d406880cf017e01bc036806b00d2017c00f8013004207ac45688cb083a149c78184c31a7634ac6288bff185a2fa40e092df18361d8c6208679025e2f6c0c08399033201f406f8041012a0a3c606879f186e04043da82cf02be179c486441d919622b4423806f00d21074615861f183530ae0348c2b0c3e3062615c06908f2187c610441d9856232c456806f00d234ec6978c5117d201bc0348475083a2f6c69f8763188319e48f2441d80d201bc0358bff08ea033c02f802100fa037c0208c410ec619e467a8181073206641478c0d186e0404167820f04861f2c3d08783083a0252620c6b501a202fc6204d3f81a202fc26e929d0a5134ee034801f00261cb40998aca9a5f07ac45688cb1a5715cc61c4c6b8ec6310635c8528987301ac0348bfd186311e46034c2b919622b4037806d00d230b461584791861232e63584871196211c61c861f188133d600f8013025d30e667a8c6b090e232c0378c3917724b7c6f94c3998d6121c4658c3899eb31ac24388cb108e11d4037806b1b2233b497140978532025a676c61f1e0531ae03788ad119601ac6c18bab08ea31ac781814525be379a635c06f115a232c423806b1b06187c0a28de69197211c635861f090211ec45692e7119531ae240847b115a11d40358d2b18d605146c44c6b9a163c0c96f8dea919701ac6c448ad908e232c4564c5580d601a40db81c117e522b603488ad03d601ac2b98be1090233d25f7c20b048522b64238bef119601bc034861f00d62fa44568cec98870e640bc4bef908e11d44658c6909b201bc0358ced00d22fa43b19295115b0514681489583ce185a423c47503d622b45f78895188611ec240847f18aa176476f8d3b09b2211c3b14c4397de01bc0358c4318a736342448d90988707ac4568bef112a176423a806f029234bc5da88470ec613646944895912a11d406880bf0a4e130c036806b00be007c0098c530902304c69d8e971c9e367c26884db01ca0b240e08efb18863382629c89508ea034405f8527098601bc036806b00be007c0098d2f1d1e36347238d2901ca070416484d109b63b9466a8c43a39e00d43cf90870129225623a889497df07ac23a8bef112a01bc03580691886316a5f7c1eb00de01a46358c5b15ca17645f7884708ea319423c8d3f18a531ae0f585d917de211c23a8c6b09b211d46358c690ec534ce23e848318a1211e423862097df01bc0348bee98af1d8c1f78620915b01bc03488ad18ae2fbe5f48beb08fa2fba62bc8ad18ae120423f8d3a98af01bc69784891a6522b60f588ad1daa01ac4238c57090211fc863c5731b3d315e037806b1882122462b4ed580de01ac0348ed518b615ac5ff4ed580d601a42b38c438ae6300a456c47500de01a445692d9188a311c56d8477188634fe26c8762915b22b40f54d299a523b542448ed69a53121469448ad88ea01bc4568c691a7e361e6098bb5090a2eaa609c47b090211fc76f48ad8bb211d43b188ad0c423c0a456c76301a2033c05f83f3218e431436383208cf3007c0098d868447083c7d141eb8cf222b411181eb08fe304c423848100d637f462fc1451b3d304e23a847b08fe304c62acc691759304e23f848108f611d43b184d91dbd07ae0f588ad0446)))) (q (q (ReplayFast.packedGroup 6 0x4fd63609304a7e716dc2ad53f18d7e110c32953ef8e8e4fb631b8726a7d719fc3a553e98e5a1afc92153e783ce0f829f2c72307154f8e20d8560a7c314ec2ad88f30812016422746318c6208cc32a4ce999d21d3a9efcf4f0ce94f760489128a67f1d1c12a83668047008c00d933ea7034e041ed53db8afa15729ecc53b00b64f5e02b8560a7ab05548bd44178d7a105a53dc58914f54f4e1958392a7430bc49d053d18846191a31fc63f0e214f3e02d8450a79b1ccc3a7538b84aa4e2a9e5c595279308ac78853c7824645a29e2c4270a9d4f0e38987150ce14f063959242a77f203c40053bd8946131a9ddc5e10ed14ee60b983cf0ba64ede38e877aa76b15f492253b387c24ecc15051718cb6195422391709f0f0e8c7c353b383120cf253cc58914f14ec618d83f4a75f0cac9d6c74706c54eae1108654a6ff1d1c9bf53a98b9e1c9a9d3c22b25bd4e960aa8392a74705541d18392a743076c1f0539f8e7a1dda9cec73d273716b418f539980a602c28e0c3992381494620a9250a72f08ac19e5395884e131a9c9c09109954e4638b8762a71f13f406c538d872a0cac1da838ca7171d1c8d0538981220a7a9c3c09109994e1602980aaa6f34de419d538386260aea9c0c2f1057548f633f923ca6ff095433b537d83ce0e5c7ac838b02aa0e8c89483df011a0bc415f537b824e4db29bcc70f0a9d4dde15d82bf046e03bc055537584420cda9b9c27712160b0a7f6c3b51fd94dc638f8f60a6df0f2c8a9536da532153a9b5c5330a994da62bf8aa6a6cf14cc9b2c4270a954d8e2f08610a5b7102496d50bb82f242ea9b0c3c907154d7e7ac838b039e05e29aec08d22514d6e097855ca5eb0e6c97a535981163c4c2ad855d081204ac01853578bd217029aac1e726214d4e344868d13454d4639c85e90ed94d3e0f08616a67f022c99f8030a097022c2ad855d0812412a99fc409267d4d36345864ca69711148b0534986d20d729a3d0f30c414d160cd88a090f3066c43c534388724cfa9a0c2ab054e09b299fc12f0ac14cf60e783d4a6770c949405339822e3d6a99bc1551fdd4cd60ed8616a667145406c533183b60f72997c11706714cb63878336a6570c4c161532984aa19d2993c02d003604ca992c3cb0ef94c8e07c81a8a64305647f7531f824e3d6a987c7430cf5105e20b930ea5e70874979530b86464c2a98ec68324794c6e2ca859914894c6621d922ca62f0d8498ac1cd021605e2989c0f90a594c462ed8610a61f1024329530d99d21d32985c15524e94c260f38190a60f189433e8646a60b0e5c3b142a384ea0a8c139530383ce18428c2c53323094c0618a82c2a5ff034c10252fd8b12454297dc73b0e214be61d489eca5ef0ea47f352f5861e0b0a42fc12710bd4bce1098654a5e3160c8a852ed888e4bae11e86589a4f347469387671a454ba64ab812715192c6e58b8b0d0ece2c6a973c6cb1f314b960e280d8a5c7088419e52e1824e0ce296fc12706794b6e11c865890af066c42b52d98472196a96ac9370d1224d2966c5930b2a293a964c2390ca94b1e0f3818aa5871cf43bd52c183ce286295fc48f0ce94ae60e28202a56713bc805529d8a9a4a663878338a52b164c2ca89a48f1706ec3c54fdb83763f6a915c67f09b1474e211922aa39b01948e651bd89ea474a80ac49923793c1e16890148fab03843ea4d2981ca3c1a61cc0851871243635d890c812f00fc04b478380ca1e0a609cc131a5121c63b08870a36719fc8d951c585be471213dc2d104f52096073882490471394411424b85a6092a5fac1d117e933d60e88cf4a4e7071c09e526f821649ca92bc67d119d475607791d4a187072c86151438d7a450a40dc0dd10353d861ca8f60a3071adc8c14c5583a23152629c2e518a5441e0e8910684330b8c10c51f580a608fa8f2c6650009477e0b685d4a38305b48d6c5d30e4a0e4289dc07f01023fba88dc50305ce036242dc4ff22352106420885a9153045c19e48a782da30aa420d13b0d6e210435c88a6908322a435d86b910814686195835ea227048c8fa485ba2761ae442d510b8e721da287cc55b0e3a0c7a811c73f25653eae1e092589e8f1c8c33b4f038c5a1adc32a4efba3421ab276fc72506c53b5607780ae9c9f0a4c3df4005a07200126d4c0570269314662891df1b51391e39d87350e722b126f5c74708dd367e34586850d1e2ada6c1ca8b084e29aa69fc67d0d161a245294c69949e46c45254c558226495a61cc06901d23d1a618c20b05aa090a485c0e922152416482890b084e241a615c53b0ba530460e88136981318dc0184bff8b2a1d2a5fbd0f107a92fd627d85cd0c0d2fa635c8639096e1aaa5e8c39f2359243614482ba919716142c5859114fd22b67ab81fc89b31ccc3a641eb8cca49ba0cdc06b115a30440cd81eb08fe12046cf41eb80d601a4601847d180d066e0f5819b182222b423a84d908f62f4494c44d9982207ac0cd84751e0601a40358acd0ec507ae60888ad00d601a40f5847b186107ae0cd929500d601a460888ad03d611d406880bf09b22fcc5fe85271196130c2688bcf180200f42728405121a20b63cf880509551366240875f00d611d45ff84d88337304445681eb105a066a5e8c06b18d22cb2416c4810c3e01ac26cc14b1a9d066e30c861f00d601a460888ad03d611d45668bf3180a) (q (ReplayFast.packedGroup 6 0x32c665882951c0d46b60b591acab2318242ea558f85b60b843565587ab0e450aac6c2db051d527e060949eab17385c66382991d05562635e9206ab0f1af431691571bc956160e78f96ab07102401855818812558627884c093cb55844ea859913c955862ca9560aaff035c1474bebaaf2341c5f5814519e155f631686bd0d5a1ac436b8417882e1302abdc317058555e660e8c030296352a60ec13f0282307220ac415098143fe1b190ff06bd55de2f485e1152d397e72f8c3508f63982a90c7250e465482abac7210bad5436060950c8f7b0b443de4c658a2e45623dec3770f79317e6fe8c5f18c955ce1d483dc9bcb18b435e91830d62084caa94c4f989e37940a28d7eaae314dc2998a74aadf059c2e95455825605a4a2a556d9aee311cab5c1451bb95546aa88702aad31d1cab3d54f0e4d15462a88a8eaacb17844f555638d7a554c8c155618b3e274270fce891c3e0a4c735555f940e0ea44f3555d86c6556e0878726aab3030c06083d4aaaf3a0c70b82931cc555560b5946eaaa71ac436c828eaa9f0cb4aa7506f80aa41ba2c9c9731306164c4bc555189ee149aaa7c32f0061553627a8526aa97175c0b390f6aa7b1c1c2a54a71aa7a510a46cc5e114e1232646c85db11915526789803102561572aa3c72506bd55161d4837894e317a4538554382ce175a083c10702121c9aaa0c32f06bd54fe0e483d4aa7b072c0d3553b8c5a4b2635d92c89fb7083c7ed553987524b9a924d14f01b2026c92451ad8a86174a85cc39f0c5a1aec14486ad25b642e40b691ad071e0bb43ba81d721a142e685c86bb05120e7c053823905814b6e3959536a1730a2431686bb0d621ab427e92db09810ede1db90b8aa6f1aec7ab553580a602b2a97c5852a5d54ce2c28a8caa630094a8b458d8b06163451544d389a61d8aa97c58f146954b62c28978938719fc34489c2aa5705b42eb552984560cf419b81170e1a52f42b1552785d209b2a92c98904562712a91c22b12cd548620c9448aa3f271c34589a4aa3b09d48da826eaa371a0456050138e72404aa8cc7470ce554262139508aa2f00540999446aa2b262c11589c6aa271d049cd55118a2216d2a87c73f27355436062860aaa170e641e78165071954262128a28aa07109ca815507879a1b843bc55058bf21df2a81c425143d44968928776a87b0f34a1e838aaa03146428380d8a9ff045c2ae47bd81fe1ef2a7ec7210a7a5092604c6351811093e31b824ea02714dc2f485790eda04e480954fb82da0e32a7cc221297953de2198560a9eb53447fd54f386d24ec2a78c22b29d953be2ec8610a9db0cf419b81170e1a52f42b054eb8e8e095431a84650ced53a62338676a9cf05b49c654e58b2a3c446c486450ea1538e36d9241216e1c0aa70c8050f3d537e1e58f92a9bb1afc92a54db884e10945134a21884e109451054d98b564912a6bd2c3296e180aa6ac0a30359534e2ec876ca9a305540d354cf80ae41c2a66c57f26cd52ee2ed94baa99707a4a64c58b0c2d531e0aa85c2a98b165c091929ca9870e8c8d254c182460cf2a5fc2f928e952f620d864aa977162c30854b98d7e422a8bdc72522f54cb699685c2a95b52b430854b79ee2140c96154b588c61062a59c4fb0c054cce2829332857b01bc15e54b1805e1512a57c22b066d47be0b691eea95b176489592c2a9571f6422754a9a1da11caa53c1a7035252960288132a94751642eb54a182da0e64a0c549f81aa149aa4cc2f9293152763a18778a93703542955499a8120f6c36483a31ee1525e3649408a92b232c30754938bb63df2a48c5d907464b0aa47d46f291b01540d5548b8b624912a44c25b0ced1be617c86f8a90f1764961548582460ce2a41c0c50c1152062108f68a8ff1764307424f849e19da9e3c59d278d51f6a0c81550b8651ee2ec936ea8f317643bd54778d7a196aa3ac1e907c151ce2ec9240a8e31764a19546f834e06ac07580aca8db0064017844ca8d71b7c3015469809e09c27fbc72b0c563fda8f1c53523c5519e11d865aa8cb168c5405295a52a26944dc8593135d4a56a3292950b3e2662a32c99d0b3226aaa31c0bd019614b2a30c19b22a22282a2fc087003a5142a2ed4490715516e2358674a8b313ec30449b78bc2176c4db5457817e034429554558732510c1c681c9034d514e05681aca8a30e341c780892891513e0438089071d51362818f3ea89702f4063820523e1512619883330061511e0438085035551161ec8df69b87370c1ec8e0ca6e34dc4a194c2787760fda426cc271099510e0d381ab01d60812a20c3a30ef550fe077852ca87b0b9c3bc543b883200c2a1cc6030a061de2a1bc38b286b1a94393543387761dea347c68f0ea150c62f08614a85f17842c3860ea2171784885542d873248463959210a8571d1c12a862b0ce55086298870f284150a62f4910aa84f045c97154258cee19cca11c50108d54c663619318a8434cbc2b0541f82aa171a9abc53726ad5076361844324594ece17c93b2a8370e8c9c5541986560f2c1c654179e0a09e4a0ac32b07960e2aa09c3a31fcd504639586c324a9503e17c93e6a81b15fc8bc540b8afe4d8aa04c2f90df5501e221843d0a4950162f08f8ca8070a6419e54018456192a9ffc22b26994eee39b86cb27754ff639a874ca7f7014405453f98d86194a9fbc5dd0ed9) (ReplayFast.packedGroup 6 0x8142f1882710a74bf4445482783d23e122f1c06b00d2162cabc88cd0bc64bf443345e39e2e3d022b8c8c306d249fa02fc8c32472234c46188c910da02fc066820500be15c443c85e30b56444c43e45e39e2e222a2b8c8d30ae23de219ac3350e2115c646191372881017e2c585e300de01ac034882710aa23340f4885310fe017c6a38bf30ae20f741f083a31e124b0c3a5886680bf07a441385df0bc6066c037806900be007c00985731836050468183dd07c204cc2ac83a501ca379c7e6803b20f921fe037806d00d635042b98dc890db234c2c580cd017e21b46ce923910aa08140f48d4a90db48e4469858b0bb6033405f806b00d2007c009820517d604bc0998d4b03d221b4453887e9a9701bc0358d4a9b3b234c2c580cd017e01ac0349239040a55e47ad4d4b9a9615cc6f74d79822e451a6a6c3a507b5232694888c31af2353491c88cd11924ce44394d7991a6162c948915110cd230e4618d4da5fa234a679c633110d230eafb88c301a20334304913711a601ac94895ef119233cc6a683691af13536034814106d23122679ccf300da01ac6ce83e920420d9a679c06b1caa3534684814519e535360a0814b1a99232646980cd017e01ac102888b1caa07a468481411a99230e464801f002604cc09781170afa03440668609226e4a4447f88671e8201b4453832b2026230a810c32b1e833d6c4394d9d91fe01b4035941306b92326469806b00d223246ce858b2b853676469858b2042232406880cd0c12234c037806b0bc24a9c6ce81411e81408646488d3019a02fc03580690b162fac102836f22a223fa464d13711924b748a8831f11fd232600f80130266421c46480d1019a182495388d3017e01acafa858b1b3a05148108dfaabeb01bc0358d791d6a15b4755508781a2033430495f5254e4a4429d85d311a601acb01908710724b740c996011b39580e95385890a76174c0358d9d003e004c09781932c0305146fd5087803e004c84355f58bc2234a89bd13725bb162c46951378e8a44da897c71f0e3a05b48ba8399225d44deafa9137226a580c06880cd0c125804469806f25ba07a46f852dda26e4b72afad137226a580c06880cd0c12580446980bf00da57d410281e91b9957d689a9603252257d447f5603a26a234c3a087452bdd5806948888aabff088413852979af24a5c62455fd87320e327e3c4ed04163f1aafdc4a30d5557e61159256abe705647fd513791a644dcaf955f7a522219aafac72f0ed219943a388ea9193234c2f088c8abe74a441b488d301a2033c06695f311ee1d1430488ff2bde1d1c47586f10d963af2af9c06d00d20c6c13a55f1887a4ac2af7c5e111fd57b6341874cabd71c8c38d8362abd315f48a855e78d96364aaf2c4990ac1234e94888d30b221cd4948874f11a5464e8c98072abc71b0418b8702a28b0e5c8a255e180de01b433a48878d76221a916c43d24591f4610587d118613c1e0dd8f06aaff1ad4abf55df814e4422976c6c725d922fe36188be9873075c61c490d872e243204bc0e1012d48be35c922eabbb040c93944a78106129a1d7c1b5075d500e1548f63047e0b9c8c14fc78cca3f1c0f54315a8060f82183c315060e0362aedc6750ce618d423555d984722f7aaebc72d0b6a2e6aaeac04b00f1574e3a186ef0ef1574632986312449113602c844cab9f03e47f043df85f20f7aae6c32522ab047419c46df8dbe4552ae5c11f0a9957261fa91bf85c246faae3c3c507860362ae2c3c30ef20b847f44c27872a309aae1cd21188e05046bb530181364c02aaac05500b20692823ce831c2e331c8238e3c86171af41859555073e029c11c932aab83021404584e0ab6f021c04585d6aaab1af4aaa90d6a50b304c94255558c5a5552adaceff1dda12046314fe59fca0d821a4c3490e4d555635e830b2aaa19542688de4ab671c7438f8114aafb1af43958f1caaab0c2c39594dca8bf0e640438089018e0324868945e86171af43958f1f061531963a38255284903a607480ac905318bc21b8652882f0e740fc916c86171af486b95b3086e55f4414830b0d7a3194291850f0e0650b4318862d2aa61b6432a84172b6a0884adb4829ab6655f4185942d0d7a18c4aaa87032aa218b4aa991d5105203e43298f2326b2560c2ac816b03495556a16872b0d7a56cc78e944b2aa955f635e844928cd555635e862d0ca6195421b8449044208ccabe95b72a9200c42ac9554ab7f08847ef55bd86ba096432a95bb8e461c6c1b055b9849a087a185c30b063a56cca1686bd0c5a194c32a84370892476c11082332afa379425e95b52b6f215c0cd8fdf10dd56d641995492b0603642ac91ad02d6072c0d255b3a85a561aad8c0c70c1156be1ce81f9035956b629a854eab57075c1ea55a98e8e19daa2ad44928a9559e7899566ab4f14ec29f8f96ab4b45ac0e481cf03515156a2a8030a5ff030c97f55a3838a3e5aad0c1ad035204148ce559f80b204caacec1c90349432606190c8ab3700c40b49450ab330d3c39355979c36332c14b8e66a543162c4c1529ba536305c9508be6ab2b10dc29e8560aaff1b4c356557d9bca55f420b82132afd4f7e10c93de9caf021c04483909c0b1af432a4cb99cae32e470255939cc63a0c14a8cc6ab07022cac14e0783ae0e32658ccb11cb632fc14b8e0c996332c414982991975))) (q (ReplayFast.packedGroup 6 0x740458085005200540438bf1179e301460085bd09d606f42029673095220244058fc91f6e118492d856708ea11e45f08c0317fa15642285673980a022c600808717e216f4b399217118d59ce39f808b180202145e78029002a130c2628bfd089e1d4c22955b1819656c2626c0cb0192031c05e8747189949863a38c58a26702240438c36a0470e6c8994c5984aa19dc391835e989b095433b8723187b3f041b34c23911e23ec06480bd002a009c1908851047e1f9417c8c22986f0e541c74c0d8e8618ccb39401dadc2408c6228087181a022461b8ae1019202f462c96e30e8649843ba86db189a007447d83770ec221dc9219305111e0c8442882f918795b8e62c96e32b6e5b9606580c70c155b8e38e87210e4a19dc1a28087181a022461b8c4d07265b8a62cc087181a022c62c401d810e30340448c37003a00a400a8c4d28a25b8e1bb8876adc35b8494888e50d0219f445188fb0a3a434c48080cb018e235c30485e118b931662ea8c59118d5b86477836d188945c63619170a40f0c4c36092068cf3110c33c88bea7db1d0c9f656df8bae587c2e856dd806205d4a2856db8c5a00b41448333110e428c7ac84fd02ea1302b6cc0890116428a975c6c508924baab6bc289072e243416080ed01555b56194811b06715b4e27e9088ad9b5b344d756d181e246d2b67c22104ed270e2809048937f1ca439685b4937b270c4de8683137d5b3621389a6ad97173479f56c9a04e19ca123c20b048d5b1e3868336ad8b0e8c7cc56c389aa03bc2788528ad8307e431056bf890a2ec2b5ec4d708a55aee250911981de136c88c56b9891a2ec2b5bc7a101295ad639587291382049c4a956b3805211cab58c7290e5a28d44d296af824e24dab56c75d0e055aae4a6812714fd5aa6394872d11955a9e395872d20d95a9639587290e5a5a7ab51c59d0e561cb4544851d14f619fc53c56a19282048c48b569f950e2a3433e8a8a95131cac3968a890d061a245414a898e561cb4542867f15115a764aa867d12ad5a6e394969982462712b4bc71701965a56adb8602976f15b42b58bb6ab931d1c1b354b78d7650de31986aca20f07148154c27877652dc9618f71072a309a1c4c389220e50da613d5c9184d5a4e31996918dc61ab2b47c3cb28325a369378366ad171cb478f568987a604f2b43c10700615a162e48602ad070954b3ec6e30c6659f2b40c72d2cff0d7c1b181d32aba04f2b3ec7430ce559ee1cd83c1226559e62eb8c110ba159de1159236aceb1b2437b56738dc619c2846c01921194c6631586c30ca610d498c8c64ace31b8c7d54d3184721b1469846558d8a1952b37c4430ab546fe28191bea73f1b8c9cf51df8972477ab36c50309f6443a703c1d11c0d59ae22985a7089d59a601a8f40accf0c9c19c566587b20b2c82256638ec206a2074c04901d159560299158abb301642ad53a9a7520e42abfc6c52bb133d635d8289071e0e2c391811119ea1ac26d2c6332afd327eb2a8da5193d5986361865aacbf13540289158acbb041408485d2acb71b4c887565981120b9cae756578ebe069ab2ac189193d594e2c28a8aaca30b5412455478e3a551a80fc66305aa407a6d8c08100fe36c28f2c4ed23c94abe01d8403098a4abcb27c0dd00e559362798470ac970da412a826eac93571c3bd564781f21882b22c5a9063d590e1b483fa99f7321467d81851a0d327e6538183193d36960c38da48fcb2394428822b10d51f060f687c10fc94a8e9518151187f05146bb4bf997f205440a28d6e97f32fe40a38c3eac8300ac097563f864a0ceab1ec62d0d6e58f2080c10102bd58f6ac79042ac770e740d45639a3b20a3ab1bc1cf070e3f4262ccc5d0b7a3162b1ac4050b7a12bab19c14717c158c630c81d50aba14fc09e562f852a0b1c17e562da3b23db2b15c44f005a04bab14c6630009589e2469094ac4b030406a8528ac4705dcb10c0171295587e0e88176ac3b1f9c41247d7841a0a4c3eb4d3b859e34ea833cc7918e6419c63b494b805a113a1b2cc7d18de31d41b28c768f4f1fe43d34923929607a4491561b81e258660e38204a887510c0e381a6ac2f012c5325615809604ca890c0f10409284e27c840f08e5253e33092710fa6204c349400ba2421184005800f1f45249e4a78a1303c2249a4a7c1e903be253ab09c6bd22c5232635b88c88da313bc3684d3b8f0634eab08d26b04d9583e25c85d6ac1b17d42e9560b8be613c42e8560981ca40340395607a52225d64ba9151252216444ba560580b608fab01c5a92279580627d84c0abef25e42cb898292ef168c2ce8976aa5b1644a9655f5839257be07881feabc315f489155878ca6554c2689586aaf30954aa6c74728f318cc33954579e26156aa20c5ed0175504e13c9096a5bb13c436b86aaa54f1b5c3564fd78a363f5a93fc3bf07f5421e25f85d0927b160c49e507d8cde1282810c39b062e0fe280dc05b2b051d5e26a8756a02749142be94ac9f7319943308eac9f5b071404380f91f713e160e281769edf07247d64f4180c2406a72ac48d2135379e07f81b102bd0876147821d0d5536761f287629a97127c07a86192a99350637195e0919318b435648c38daa1c0a453c6d50d5921fe21c91da90db0e8ca3c4855847e09c22f1c0e500e515c67b7945680bf033402f85d92522234c4618571017e) (q (ReplayFast.packedGroup 6 0xf646e852f9a5f228526a9cddd182e05246a14ce58292053c0a88ce499272c8414b8aec927f0e5c49f4c8f991e0a5c1498c92991f323c14a8d5292ef2b641ec8adc92b7281c49281271329241e4bb95f69207256c48381231205256e08e811f12b5104e337850108e6104c84f56b396c62c842b68b5ead4f10048c75673803611b2ac8c5f921c555d65e58bb90cca2dd2a8bc05b08a551e60e585d2a8bf014409a526780aa1cac3969266a5a3016409a526788125af25e7c2d70f512ede5e782c096ef2cbc5db8bb496e32dc4330866317752dc65bb865f16e1484e02a96a6a4171b4ca3c493f9eb2073c1c54915927e048c48a46078c0e343c06c52038c3203e41f781cb040947ee07a95d4a3db14dc2bb51578d6a563c36c8702a05f0e740984f1f81e6013c03c4e21a2ae112a707c2331e05382629b91ec9b73095413a4901802a009c11f8bcf120136ae0458089213d33ee0458089010e0e4c39285d699d3077c0c54c5198a233ea659c085010e58ea64dc11d19d123a62d388e8803b3c5c00e4c0b8b46185a5eac72d10912f3e00a8027205d24061cf8f989067169c2ae43e986d209da19dc59d1b11007606380bd004a007494888d70676231c41983e9179e24040ff839d2a2d240641988b90b2e02140438bd5034a24040f0883c97ab20cc012801502652f3e46b88331172165c06380bd004a0054447820503d204cc480c085010e0694683811f10790fa641985b286774a4400e88d7018e02f404280871b5620f45ea833b111e08140f481a51936045c4358c0b179d0cee9488dab107a007406580bd01120cec8ff830f244e14aa19dd2911b5620f41ce8bd50b76007446b80cb018e021c8f8833b22660fa41dd89010c0e36e219dd2911b5620f4435839d10ee0c94a23811706764a44b6c87e49847176491c4bd5a52200746d58c2310ee20f446b8085010e21ac65981a523e2302c08b839d10a2223c0f48f79062a2f52659d2911b5620f406380bd003a08141ce8c230b76235c0658085002a009cb6c8f1f1202181c2ee8e092142383c3f2823f1965382643b80c9002a02240138f6f061e1f9411f8e0906ee3882707d6d9107a0e741eb80150112009c85087e5047e38243ea8e0ea1430214044906a984720f41cc8c229b5716ec948801d11ae032c06380bd010a009400a8087030207840ff8f1f1202181c2ee8caf1b56061c0978d08a05f0c4c11f4fc18bb6183a78fd2912db2434c47288fb0cfa23bc37188549a1f032c063808b010e5642652c1e9281530f614b82951a1d007600e80cb005230f4235950f08e531661ca8e56987b30f400e80cb005214742354c3d98b230f400e80cb0192031c05e8ca5074621543378fc12691329662c8c3d2ce230f448088550d923e9a62ccc59187931863638f1e98b3223c47d90b110aa1aec364940910a130f600e80cb2d652f560428089010e326c1bb8ca490ab022c0449266803b007403880cb01924a445ea888f06d230f4630874704aa215462c867506360f0487d4c61803a4a4461e8bd5111e0da40388015004e318418d82771a635b6411f4c61a52223bc85088fa987b00749488bd5111e0da40388085061e47fc698827511f6239412a867d11dd2f56948886b010a022461e8bd518020c4c817887697ab30f41eb929110d6031c05e8029004a00540138bd50e8e095433a92830db61f9411f8fdf10ee517c41e812f03fa31825ead29111de4a4461e808b0112021c86986b512021abc3648bd510ee5b149e951eb806a1a64b2788130f3930f61eb801d252201c406480bd11f630f4190885511de428633e96d911c9215600a80270e8e09549418854987b4a4447d96d911ca19f447782550e8e2f8406580c9018e02f485083a3187942869488c0110ee21ac042808907b63f7c1788221057140beadf82b89f33021404491ea9e8f42cc3574da3a3f633da651cca31b46061c67e4c6183be047467e4c4d89ca484a611c32b1cad0076b6c801c982b198c6304c0b873e47c2600c089010e0cac7ac4bfda5a233125f8c2630ced2f8638f8f4690170a4c63c457598e6191463f401da522239400e88fb0cfa23bc101c7470ae9007600e820311ca24040458029004a005404486b51b4a1ac447787210e461a04451886b1016223c28e88d717c207a4097957328be21da5f0c88f018e0214044808711ae44840f481a52ae620f443b811d1eb231c45e7c31510a1202e0428025002a0224013831b23fe1474428823f11ae127c24d926d1962157c2cb88b884074a44101929111ca19f460688ee8953022404383cb27a5007600e84a910164a44472867d0407434c47d401d8952202c101801d002a009c32f8bcf0cfa4a4447d8be106360da48ff823f04ed2f864808877111e2f561d48f98840712a406480c70112021c9e98831065643447ac880b04062f3e94888e484070054013823f018e02f404280870d024a4441e8c230fca228c6058bd50a3a06141018c1490174a444774809819603240458089241515d612a90a0895312a462683a3181a007494889010aea15cc3b644a9981a197400e80cb018e022c0428029002a12a44048bcf1802202c2dd88330c122f845fe920308a52f8620284e508f21314817846090173034b724809989a303406580c70116021c30583572aea56a2254c4a9018e009409e44a98cba) (ReplayFast.packedGroup 6 0x2c645881101b6036427984f51902321c332876703ca206436841e589ea321c2788c830b7a02d47db87f702be17c40c0860d03ca3d54638481199163d4c0858c6f00fe225c0dd93bf18ea01947d187b1102240c464390532243198464450538ece225c36850319f4600b48548c81277e31d4332810b18de01fc44b81bb0f113e8e27684e92e013d4e3a3810f021a2bac31987269e4f002c2b98c870ada1824642861b2e05225e44b90a718f20b2c7d14897803e31d416b8c8b001613dc81847718ee250d2430c7770e361aaa0e0c1c1037a31b4637810b0f23002c09e4575865e043cacc42d385c23f82117c1471909002e0058c7905a65bcc5e6400b99120b4c5e6820718e2448463a81af0592039c1178475093e12546428c810cc6002c2758c8703aa15b4636422f81aa03044309625224231d41648c8905a62f347928079236a15d4b30801b006631cc1058897048a1f2c3c8822f052631dc35c84e10d4e322ca2d86f51569225e32e86631e4d21861698bcd040e31c4073912118ea0b246448065035e030437996ed18e621841058f2500f215d4a3b801b112e3d4c3f187df1faa205412296f10cba3c9e7938c809ea731c4073912118ea0b24412830118fa077c0e781a51261218637982d3179a3c946448575224231d4639820b05a62f341038c7101ce0b2464480c118fe2184023847918ee320403c801900363c9c32e82450f963f543c887e3045e20941488c7d07923db2169cc891ea6038c63881c718da072c64385731902039463c80d501820b4c8298c8b0926187c7d2c6ff0a593d4e7a9912118ea06bcb838c810cc6120400582d51f4a31f2b83d12118ea3d4c0d797071906020cb8782d319163e9463e82d50f1219748dd570f8926414a5e7c2d7179d5c3631986a70ce53d4e7a98c8709d632042738c832e0f5c2482956f18172448463a866304913d4e0ea81cb1ea544860d7912118e2081c0e381c5039607245e691a318de321c63e82d300fe322c63d825f04b6322463c8c7301ca0b2c01c9706a2434484b785707a4a6320424084eb1e81494e33784932c9944860a29120a0ef039c0728c71040e2f3280fc2cd203d3e8e7d18c7ca0a732148d18151038e31c2169d05305a63222829c4ef2e16321c0ea91a285a7035406082d318ea0b5c330907718da468c0a28c71039607246438c7d0ece09243e987f30ae61b3c30f8c810de6414a83bc2d7035e071c63880e32e0e2f3a169c06100e206bc92982d31f4a31b463e81cd038e31bc638807f01c6205463d87df20ed5c2e27684e91902320cb84c4931e9d5c1e23a8481090e320484a8c7ea4a7494c0e4970398e20514b78c3651799494e1b28bcd24a601fc63781c524e305146385253979a31f416c81af028a31ec638825f04b6072c63c8c8918e6321c07286f5007213bc3b392531e82204424084870d9e320463f865d1e55429e12f8c7aa0ef097c63c83d9203f1bd41804fa583923e92169c0d5018203345e682d305b231dc63e92331f4b074c7a9cc71028a31b26a5c06f003a03648cc82c505d20b7c63b8c7518f2083c83b82450fa61fcc85349c38cde253e2808472901703dc824469398fe1004349480184c20fea103c365040d1a4617589c286cb098c63d4207991203c463a869106ca321410388011902125cb818f53236a31dc00d803318e615d4107880a90030d946428d4b190e081c63f869118ea322400e80690cc611e420084eb08c220047d2895118ee0b9c4a78c6d038e573a4a7c365190a352c409c573190d0d963488c751912007407880691e4a31fc24184f710263204200836518ee48cc1738c7d222a321c275901e86cb31d4644881319021a4400e80f100d20d9406982ed18fa15b4636856724de321c63790df07ae1f32409c49510250d9613c95cf039207141b24861841e0b3c63f8c730aea011c14996f110c208ba409cc750d225c0c63b820f19123c9407891b500f231cc2ba801b0066202e934865d12a21f2c3c88c7b045e09ac40546919e4a322463a8c8b18fe5c1c3488c8509065bb44a7469199165c1c6448c750cc25c246398575129e49c423a87d31026187c34887490b6d5c260268f48ae0f322437a96f4929f31cc2ba894eae0b11d4243846d080e31fab81c50101e201a404482e701b241240e58c6d190e15ac64284971ea6006ca115077803a198c3308c8120ee322aaadc10d2ab53ea67d48072ae03320c5098c80adff120464456fdadda31cab7dc06901e60362b7ccfa9049140c616482cf18f240c463b54b989ee1dd430c86089e43103c790512198f60d2c6364d4b81e2072c30d905922420e746a5849f1e6252e42db56f78cc63222b7acc792de709ac63d56f185260bfa9dfc34b18f51a4e32f8c7f0aea11e48c793bf0d253e8e1a28c7a801f01943d98fa3101a003c25742238102088a7aecf5d04915bbe00e8c8880131bd433082c92dde002412287d30fe61b32b77c2c900ca1ec440886cc979f19840008bceaddb09a463d50eb868e31ea000c001001243aab75c06f1912007488a86ef039613fc30e8608add306fc9378c6cadcf096c63d41eb83d63202b72c7bf0f830f640da87c0adc70e041cf8f6cadc30e7c04d81acad8b13d4871431d863a03d413b56bd8e8a57de1e592058daa1de253cc59d14f1327e64f9204882719bc50984129ba3))))) (q (q (q (ReplayFast.packedGroup 6 0x26575800918da07ac640800f18de044408981e509da13ac2728c8b190e320c2e686a30e4e1dbc7948bf518e2186411741e585ba31d40f28c8703d632040048c6d001615b4642824b20ee094c63c80d70c320b8416d8603191631dc332895125de1f6a125c1eb19020024636856d190a0794643800f18de007c012824b036606fc6388c7d222a186c06180d720a23cfc1e1816b2571092e0f58c8105ba31d41d78c8b04965bdc44b82dd0f1231d21d7c3af05ba31d40f58c81112e19943c481eb19020b7463a86650d920794643800f18de007c012800b0102020c03d8c77190613ec2e680d92a1a1aa498743af85ba31d40f28c87001e31bc0f58c810016035c1d78081010631dc64182e70b9a322c30586a90cca4c3c03d43af85ba31d40048c6d00c6225c7e68fd5075e322c17385f0875f07ac64088970cca092216ec1e5190e0ebc1718c770102225c16e8c7920ee0024636806305d231f40df87b3101a1f6c3d887f101ae002c3c58c7107b206fc305876507611f6e0078c6f03d632042dd85cd1046320a3c5c207179a0ebc00480d701860794643800f18de002c8d190590c3605ac30144af89f65b2a1d7c1e5190e0024636801f004a002c88a84f5075d094e00f80250016036c820424b8102020c63b86a7190507960048c6d03d615cc640400f801e092c645801f004a002c1709035049613dc645400f98f2003c63e824b1916002463681eb1902002c2b9856d190e52e4642400f801e41dc1258c8b001231b40dc807f03d632040318897003e0094005878b20021ec412988070fe215cc2b68c77190e32140f280d90d4e320c20284af0b76543430187650c360ec41ec8c708f170024636801f004a002c27180d908e703d407c8364801f41dc1258c8b08e631d40048c6d037207ac640889701fa002c06b82ed05ce31f463b8377001e094c0b184eb0b76321c375860a8497092c63c90770fb5092e3c580d703d632042398c75001231b40dc80fd00160b6c16f8c7718fa0ddc2b9856d0496321c64287cb1f5e34bc0b147db83d63204276800918da06e444b807f08e6204463a478b83d63204276847318ea19940048c6d037201fc44b878903d632040048c6d003e009400580db01b213d4409447383d632040048c6d003e0094005847320ee31e416e9043102511ce239800918da06e403f81eb1902225c3c58c8b18f6098c6448bcd0cbe1ffa3d4c4f50fb51e2e03f800918da06e444b806302aa11cc3d887f12b6607ac640800b065e15cc08a856d190e150c64285031e4e180c3b287750c3631f41b08c710762097c1ec8c7888e707ac640800918da007c012800b09c613b464582eb2b9e0ebe06c80f506cb49c45e6425383d632040048c6d00fe06e407e88970ada32142b98c8700c61ec43f890011f5e42fc1bb906503020ebc1eb905718e1090e1b28c7483d713cc0f540038bc6000c121400180021e220f5c009005a11ac249849523462f32059d0a718e9003e3dc8fd5041e090a004c02d0012322c7a987f7001e002464582eb18ea0b9c63b820f112e02ccb7b82448167003c0048c8b05d631d40858c6f05da31f41738c7706ee083c44b8fda8013003c0048c7905b60b7463b8c7501661f2c0f5865d12a107ae05987cb001e002463c82dd18ea0b6c63b820f03d6003c06b802d08e502ce0858c6f001e002463c82df18fa0b6c63b837705ba31d41078897103100260598c81001231d400780d7005a094c23940b3801231d43d48bcd00c2042c637800f05d231f41718c7720ee02cc061807f112e03f400584ed0f621e2c3f381811caa0f5c1ec81fd18e1395683b901f19111ea60858c6f001e002463a82e918fa0b8c63b837718fa081c63883d920ee1f5c12e8c72801341dc059810b18de01fc0048c8709de1ea45e6912120ee49ecb7e4bcf979e3222004c897001213b42748fa31902320c32e8e551e4231fc5e68c892df24442004c0b300111ea6059810b18de01fc44b800f01ae00b43d48c81102319943c447a988e611ac32e84750f51002683b8009191102ce00780d70186042c6378897003e009405980b7037a06c40dd8c8718e231f485a820705d2322c5e68c750da23204b7f91e48da3002c6a58c888be340cc63b400f801e43ac63e41e589c6140428184fd1902321cb1a8c82801f4efc63a8065021631bc03f8897037607942f8800f09c6140428184fd0f6632046438c83101a58d2007c1e50be2042c63781bb277e31d403f810f021a225c0058aeb0da2197487a8c81206231dc40886a7190e320c27585bd001d40c644b820f06ee25447edc7cb10333f3c13f48118d4a1a9c39385d720611b46012801f001603640f285f1021631bc9df8c75021e043401686d1102220646414811805a07947ed894f190217c40858c6f00fe225c0dd93bf18ea0194086810f004a007c00580d90da21ecc406840500ca002c57584af0b7640c439386a5102140c63b7860a9fb707942f8810b18de01fc44b81bb277e31d4032802d021a043c012801f0016036436887b3101a321c7ed8c830b7a12bc20287f69fb731bc40cc0650d4e20467ed8c768da31b4464384eb0fef253c64046d180162bac4a78c810da2139464146d18da2148c36a86088da31bc4351876f0e4d17c600f80250016036c7f041e5821631bc0dd93bf18ea225c07e801f004a) (q (ReplayFast.packedGroup 6 0x1d3a640c6d51f5531fe078923298fb1d0c3bd47d781ce0f641bb87d698f7139c8cf4c79835201440d34c7780ae014c0d54c4d81063132400c801269131d61cb82892db642e49af4c73873631c63609104815703ac02880aa98df43b42374c6d8d620b0427e925e956b55dc559415b82b6367c5fd868d0d0e2ad25fdcd9f17f62aea634c5f72add310e35c92ca97f718f46cf951a97eb00bc14782e717d12f9e25c90d48f035a9c2768780979f1aec144839705812f3635a914300b6435a575c6c1046e4caa551c53d18c929eeae8863122be4894a3349a98db242ba49dc4450ac1244e13c8378912f077c1ee4823873e069a40cce9f1cce0ddc6dd481798860e2a409c5fb07a61dea408c02d003604ba3f9c7f3127604744d447f3823e048c48947db811601b4175938e8fa7167453d42438486330465a829319791ece4ab811d138d1ec63b083f482f305e43d9878906ba1f4c36e87b08fa705e43d9878906ba1f6c3f947b382f21ecc3aa85b30b6e1dbc24741798fa605e2406c5e1152505e60828178900f2a542f08aa282f305e40be81c50fff0e541fb47f78d9650a23e9c39d03260fda3d8c7b102f60e543e947f386ba20043f8c1c52bdd1f6e1ce87d384c20fd23d9c7550ede1b743d980d5038a0fdc1ca817d1e4600b42b0951109811ece36e817902f60cbc1ca883106c20fdc1fa87130d420fc23d8c1d1038a18823c8c1d129651e2e19591948f13570c3c48ceb029e2fea3c4c14902862f9a3b7c71d0e4a0d8236ec39d22f91b4618b83f48d9f19f437b4223859e088a366d2a31aa511ce19584728d2710e42b1455f887a157c39092b08be31b1432c4473873211ca257c58326cd12b635d94b705761b24910448fabca1572239d1752a56381ca2c43b183ae18221d7c6bb05121ac21b2c4b921b50bbe1cc910485a755dc3b442bd8e461c6c1af427f85da470a129c1312535092e0c49664848b0e741fc42438486397414b8e1084870a6414a8e0a845f073cace420785c243320adcc69236634fc52a40b380aa560a03dc6f109fa1ac2005c4d5015d002625980058d72443a000c25318da11cc000400388ea3d3a000c07b000a32040378001016631d41648207179a41dc030800b09e6000c644801d01b20b9c63b808100123f3411187990cba44447958c7e8013000c0028c8100de13cc0058c89003a03641768c7d03765ba463740038006001464082bd0486320c6458005190213cc005806f0006092c122919918ee02cc63a820f00f60004164800912a21f2c3e98fcf100e1fcc13f86cd06e21bcc29484c3095a16ec0ad822e8497090c6418083049600146408003057b1974b26424b80f600040598c75059241dc3c4424598fa13cc00581c3036a321c63890a51e6618747c986088007322c0028c8109e601ec00080b318ea0b241038bcd20ee002c23a8003179e32243f188170dea19846a5901f0d9e0eb463e4243800a320450980b300160014640806f1f7600041788c8b04860bbc3a3970c8487001464084f30da201ee1038bcd04a6468c1298c6d09c60014640806f040e2f34005970b191601ec64384e71906124c7dd8581028a1b7482d8c7080f75c2c645825318da0014640820709260d94b7591ba800b00240058005016e04f403d4005840e2f340009077016631d416496f7000a322203dc001016631d41648207179a41dc6368c7b00f6197464480051e9a13ac6418c8706ca18742b684af190a480c0d5905880f700040598c75059241dc1218c8b0cca13b403d8788848731b400080b318ea0b241038bcd191213dc331807b1e9a3c246418c8706ca18743538c7712a23ec43ca9111234631fc24c84d10a4d070601c80730f2a3f6413e40b381660b8c63b82eb1916000483b8c890dea5b9c7e18c72816701b40058fbb190607040598c80838301b400584f3038102ce036800b0166321c27a81c1adde0362059c06d191200041038bcd0016007406c84f71916197c16681c11e99000663c8c890166000400e800b0cc2198c6458c8105c20af2000c001040e2f340378c81090201b463a806b0496082c639826518f5082e12380391f5100061058c8b003a081c5e6800b048a0ebc63a867505ae090c81680d918ee0b4c16f808112a231f47ea83b104a631b48d181bf2e1600021d8c207179a121c2448c7f190a216cb8591cd190d0ebe12a82458166082c6458207179a002c16b8243205a31dc16989511f621e541228c8109da0012122c207179a5c141038bcd00e600ec1298c7f2346101c247846c84870b5c00e8207179a002c06b84e30486001440e8c80800b12040024243840e0b4a105c01d0016003a103d6f52dda32241d88c8b003a01a407a800b075e13cc06c8c730486322437a82c520ee081c6388661041609147af8fd505261f8c63b882505ca31f21d8cc89003a01a407a800b075e13cc06c907705e2081c63882e705da31f41ec96ed20cd0ebe07a8c89003a081c6388069001632041d783b1191613dc06c82eb05ce0bb463a8c7718fa25447ea87e31c9e5bf21d8cc8119121bd4b768f250d250ebe07a8c89003a01a400586630cbe31d464582eb1fc10b76208856080070b243cc8fd500050b4e5e6824b04a700243c8424b81c631c483b8c79001631ec1f98fd3234508be7cb8c6e83d712048c741e5938609c2007c0fb05a5) (ReplayFast.packedGroup 6 0x15a638f87230ce515961cf85651282444c48b4565873e20e441e85652b8624e4489856912ae147449b92ab0ac21c8429d853d1dae25548e989530be24bac11a8f12a5570e7c48b83972672247276bd561269115a6489839f0aca245c1cb891d064a15a449b85a7265e158a2b4c39f2556254c48995c3127211d4211868b0ad2255422d964d1dad15a61cf92ab12a61a2c37b86c9072e0e7c48e839b124a245c2b48959296e0ea4a0952aba5b2244e1cf92ab0a6e245c1cb891d064a244c31186330e221cec4aa491387360e7c95585bb1e4614dc48b8397123a0c9441c883d124a1d843588279050e0de41d489590e8a244c4aa95670e7655eaab3c75f086e1124ab3567b818a03540fe566589fa4972955c565072e0e7c48e839b124a2524b32839f0aca252448b839725562472adcc2870c7656e2b32c3a307522564af2c7450bea1dea955c53b23ce0554b068c2b12b2176495555c38aca145c1cf8397123a0e6c49289572b8625641d495e50e721dac3b686c90bd22524b2dc4b900095796a9c8954ab870e7cae1895312ae245c1cb891d064a57944aa873b2c9f19f443192292c5f106ca1055e5ac5e5792b1ac3d12ba558be3a1839f0aca20e441e87610c461b8c91f87790d5a17ec1729500abcb15941cf95c312a620e441e875f0a22146449b868b0c8e106cb3a87431a7e48fc3bc86190bf6156c06c87210e4a0ba4645867aaba314fc09755c388864b663b092d8917f59bc39088beab6709341395599a25649622b4c39f122e0e5c48e832512251596acc839b073e24944a68917072e2474192953b12a64bdc4ac86170c2617642b2856910c62554acec6e3247d566e3648c42ab330e7c1cd94dba9b62492abdc86312a555de21d935eaabb128caa9c6e3221d54f608e891e90db07a44368f7892271b8c92c8913296d21b64368610a6bb4d7415c552f89fa1302a8fc025025d546e373910eaa23056c75b550d846208dc0184f659eca4b42a71d64703fa188208fd6a1023e04744d754db83d225329a9d3532a3d4a6608e92992b9552161929484a9a3077cab942d585aa0b4471652c1955e4b044ab54b9923e07a449754b3830655caa36c3a923cd519e391871f0ce60d443bc545b8a6e17a42bb5459aaee2a92829c63320a542be07c90aea013070c804543b81c258ba67ac39719e9437e0e590dea5bb1ad496e5301873a4c02965d2cb1f254aee27292ba9923124c6484c6f8e2a31ba7d2c0fb1f4931fe0348c7e840f03ec1034fd3838e3f4aa01c3692cf52a2654496a4a7df031cb4b53bf806a593a7b7c2df1edd1d5e27887569bcf060c6f348a78d6a229a9dcc7651c8d1d263a48e46a5731b0495c40ab833a02aa9c7c49f23f54d7e35b90d6a6931ad4b2d417f839a05fa995c3992b354c96197955ca62f1ad4aa9530f8e7e19ca977c21328054b2e94594e2a57b039488b5071802e41c260ec14318394ae61cd957aa4f71644a9752718bfe4ee292fc32d27dd0b7620382dc992313cc6484a419482178451b47918b9a1e427bdc0571ef54896097813100b2227290ec0570062467411f843728ad135e02a840909ae113a41ac0e11069402616c900887c70f8c3b1520988f25a9a76fc71d1dbd31be38d872318dd480e096812b181147362c18f669f6b101c7da51c38b463e328d9c2f10df9468e2d5913ca33f1b04b4545cb8e4a1c74a1985cb1ec146161b48cc0a2fb1b2c37b50e3873a0c640fa83fc8bfb17f4871501383d2404a807c1cb201d23b61ce88ed0db945c63a2941906560f2c98b512182b2170a875c6c72d15434608b94d0a19f09549a450cd87524d42857c4f704fd42ae08f9184a14f0f4492c47c181ce1f02368c39b0da141deb238528a0cf049c0c550658456233a7d2c4f71f49416e2ff85d50ba2073c38e877e9fa303642fe86e90baa4c947e8505781220a82829c6e3221e1acc35d8218a0831d141af968906c540d600d9092a06316cc28e85b4a03f18b4185843b2561400635886ab1fc30b9c37846cf8d961b3a7eec559197932e60408fdc9923187c81f4c8f9972323c6484fdb81ee08127e7c28d043d34ee6e38d5b028a30a2107c20f1a753ea62d48f36998333043bd4fa38d7249527afc3bb198250ca7a9c6b70cb5244e1d189129e9b1b2490e877e8f4f010421487a701293ca6b6386489e4f188c38292090d5938461b287212c1d1e0603387809a1706b40d283992b4d0c3618682448f831f0441243d59a1638441ea839d06d23c9a52dd4db1466108c52d4f2786320ff2790c05704e53c2609685592875342e1ea839d035a1d543ba81d70a06342c3044e5d8e8e43ea685c39d1a163974037806d0eea0bb42818f090e8e147487d4f0983364d144528e558b2245ba1eac2ed03ae1dd472a850307aa05b43054e5d9092426272ac1a92c764af2708c77503ae0bb428190b52332021cb1d90d09c17121c32291ea9b3f1c8c197832d244a4ac26b1c019025d354e2c38fc09aa314ec25c96790ac1352e31683650d86196c917805305563efa69fc7430bf21bb43bb4d2f88765982660c3f707ea46fc3bc417d82ee05f40e885d0997b01649938450997302346478d510532358a65ac08d052a32e2645d0ed08d5322606190ce990f00ac017946d22e21142642c99f132e109c4cc49ad80b242aa48ac915023e04744d64c83aa7a))) (q (ReplayFast.packedGroup 6 0x2f245d885bd1472540c5154ceb850e1d8cb71856525e224aa223c0130c5a12e486d828d19d65c04223935e99e70e5c8bf4ceb8026583c0b9914b09721ad428b851b2d4226a414586ae870f004cb07914b09721ad41c386af0a3642d264dc28927ca0eba605c449249a15825f6c0b12446014c7a948ff91fe0e1cb0748ff8d7212e41b286af0c66426247bd14b23be1c8447548f18a061822475c4b906ca58dc2ea48e7946a542452748e180265c04843803091b717d4390871b0ba21a8c44148d387324602466d3c912dd230e39388b580264092457c0130bea47e4b7b888291435abc51a48898dc633ca441c5f50eed1e463c886aa90cf1b8c6068f4f221d215e31c9600909b026cb5347a58d6a230a2b8c5f50c4109ee2c189d080df1aec3b1406d802647048ba82852e0101aead181ac80d310cc2ad405f81560674097813102123e4201fc03f052e083404987a504f5008607d9026803f556c09e4013a522017c1b4801300de007c099884d00d6215c02f830f063601b4034802104e608fc94f81f90ae101be433884d00de01a444184a090cf017c1b4884d087a215c02f830f00da01a4009802110cd2136a308591268901ae42b805f00da01ac00f8013025e2134444489b8b22326a444d29f07d60d72442c401085121ce2008fc690cf08fc139485780da01a44268274848b0e8c12248538d7e4412426c36900bd211e1ce8fc48337051409f8aca81a359142d48846819f088478140cd87322fb205fc5bb0981017e0668d2300be033405f857d0b5a169c45a8533116a47cc43340cdabd202fe05f80cd1a8201b4037867501a2033c72e40bf819a02fc0cd806f00d2226c47384a1109a23c4429929122de23aa429c8530b0a22ba429c41b0336226c21e88db10a64a44475485380da01a48d4868904424a3437e484da48a3c5c47540cd817e066c42980cd2516491444d88eb0a3a234c0f48c0a819b02fc066884d111223c2426c84d0a3a39549a2484d91a602fc444917711d503360cd9063119a226a05fc0bf06da215a05fc0cd1e2e066c42980cf017e01ac03488a111c221cc67581e911a61474190884d17f121ce034819b11421974036888504e20884433887311ee233628e805e90e71b3c7ef88ff119a21ca442c2f1062623dc44286fc99d72384312806910a601b4675827105e20f82675c8e100d201bc0cd88a129f21282066cf1700de01a469584a1087a033445a841b0b0a3d9a066cd2b019a01a403784a1087602fc06895130a550336695806f00d2128421e8f170a3a360406680bf040a234c429806f00da22d40f4859719d5360689b831e9a573c5c691d291268933ae6e58def0cc637f2452c1a723aa0692448c39f0575222e7628d80911301bc0368d2a910b1a2433e88ea90df0e7c05386c7058518fe31f854a90af1154037806b00d2007c00988570a8e04cc3c4929b256a186c78b8867024633ac68f85731a45215e78b885708aa22d443788838b4e017a437c85300da01ac03492a31109215e42b888308aa4d1494f8117033601ac03486cd0afa3d6c43788cd22de2292442d12b06b9220e035806d06ba0e8c0ed83dd10a521f61d1835c90a7214c4444879887a4d7a429c853112221e443e888b0e7a4e6c02f487dabda221442988910e864ff4037806d0d124a0c441485390a621f44448f9522de222a6bfcec51afd3e56379876510f20344067806f00da543c2d688850de21b2c7788e510cc63c0243ec8890de61d9443c80d1019e01bc035887d1116543cb8c88850de2159c2b595e690fb22242be887900de01a42c1887d1f2a1a24250843d11055c6644488792a1e4a9444248899112214c28e887890a7234c9488852ae2f1c94b809715851a0e42a46c059291945fe35d917f1f115c4e29d8f149ebf0e541dd944f1ebd5c46523868b155d5c3e79786acae1b1aac35882e72c715a86284851b0c0d1076361841ca27310ec9fc4113822651ba6d1c71d0b5644e264ecc9d1b454b964f8868b13b9328e04392e4993b328c0c48183193926de4db96a113615c2e396859991962f122c9c5990b255c1e29b91208b93172427d8414902f1e2c40b8f96ae0b25642f489489f970e5c1c54f078b4e158a767cf130ac13b1e21384ce9d8b3b1c2b9856b1d893b1e763856d1d9d365e03384ed1f95362e6cb8d8b09ce363a6cbc4eb09ca365a3f5c1bb1e0e0ddc3f58faf9f5e0582b81c7272e03150c2a08030adff03dc1f58320adfb18b4a8d9000adef1dec85786209b5336a49688658a63b160c98e55ed8e6657b2b7ac3af09fa221ab79c9b92c7e27aaa68c9f11432534456356f194fa5bbe557857f15195bb62db93e0add727f449a81e714895ba62ac8130adcf1aec31d82870d595b2e03993bf006e0002b53c397051241aa40bc8170725446e2a1811494c7022488d4a59944a29642128a62a01b03948069110ad4b030406a852cad4317a44dd4aa98bd22aa2b4bd47f22955a261ca838a8b3316642ca896ead0f01a40259686ab871ad43814d198002346414a8d1aa55712f4955557b8b22448a61ecc3d0001559e5628ac70cfa2afaa5bca8f0b2e2aca1a4d54f06914cbe4c4898b0cfa261a96cc7210d654aae2f985d4a37f1de48df877a9daf03ec2964d7d8b22162c5234c1187760912489c289119120e662a8c110ab917c62b3856b1af9) (q (ReplayFast.packedGroup 6 0x28ac512833b016216545268a3b147e266c51b885f125928ee4658a3a949b004c1cf8c6106263e6491387150e261b5490292dd05063f5c3bb4a3b8a6a36242a6841b022e33ac51d832525c22932675c39f014e577c0d584a3283d3216a39860e8b2b1afc5278a430b2a267c42f91691262045c1cf80a7062606ac15f8c5582aa09e47f74a518daa43c2526c9371e221d44322854a947714d44d289112242176491e92411341289651289dc945702c428b833a944b4f1c4c74a238d725a4219dd2910675287e1158f28943b1ae4aa9499780260f048c248678d72219a494c9d70d12276a19dc33b10af28cc517957b14690b0636380a705811636527892922a109ee13d89d6867702c419d8857147a28fc34487350b1a1d2a453c9fd0d1227fa42bc53501620cec13d86b90e8a229c9788a530c66554c37186ad094609e42e085d90efe0e8c42b837892d3232c891493387a65402453c27b0a6a48ac9408857864a269213dc9db13ba09ec891433b9472215c52586b92aa6128c29a833b0b81215e52791b11a551dc600991268e670b9410e8ec12c5902c694880b08437435442b88a6816302c450e8c85149a28a2058c0b114721ccc51540b18ee2086c0588933146a48ac518924126923e4c6d285d909460e8c13c85c10e1e0de2499c771084e02c49de886180261ad436a87a521a6218435590b70e3648123b8c771016124a62ce8a4e8ee31b5444c84d98f4a004c3a29259216e1dda10dc9d713ba274c4e8842704f63622058c0b104361dc426c8a1d143e05548d585d925860e8c8f3899689b3086c39e893309b20dac4fa44d9926628bc058821b09b228c43128a33125252644b549338162086c26c8933084e294449984271d8a086a499ce5d04351dc6058821b09b239bc4e744d98e7a1ca49cf863318aa07448ca8726843702c426c821a8e6712bc51f44d98dc618cc3a187770ef2075c62a9585232a00b439396010eba1aaa19dc5d92b39086e0ad821b1452287451287331a45086e0ad8d8102b61dc410d84271b95086e213930714760cec52940b184361c8426c8ec101621b8c829930e8163086c29880b11446273a058c4d91cde086c760871719d625a45158a33145e28c4312892912d652644fa8ee312d61bac34f91b7051e1d8c00c839d133202c4499892a92d313647ca89691f2a136476d8a3c92d3109c76d89689f2b397426c4ee39ee23db401594b09cdf275c73789d089b31364642cc0d2cfa29a482944d982b613640ad8c851b013b0638e84150b924362642c21b02b614c464284271b964c1c2a5858314a5288e5118a250c4a36f44cb4e6f884e39bc4ed4e5d9cba28e2528ca3d12d34c1c51d421ba522086a499c09102b247f2494c7290d761d8c1cf89328437086c53489291452289c50e8a230d12348c3998c0d144924a610d8a69181a086c0ad8d8109464e54642421b843635044948a5119d6289c4b48a251446495c115899699d735045288ceb1a823b0476d8a3312d628c492b822b13313b6e2138ec5a76a3622760ca2f1cbb14d4922899f0afa47ca528c7290d761ac43b18623073e24cc50f89cf143a288c51289970a6a4cea499ca51147228ac51e95030a6624ca528ce5d14a227445188999064a14dc97d4a518a6a109c49989db14a236f44d14933a60e268449981270a9d39be98389d89cbb275c5178a4b133e14d46dec32525f524a610d8d4102b613646a0844b125233aa6a0c6330dc61aca494c15b190a36042138e6f1a8236f449483771d821dd435989718c46191a494c427239a277226cca2909b228923b8c15b149e1364525421b84f2086c6f789710e521cf47b892c323b21bac34f86a50bb20a3c3b18727073e0c8c3b88a1f139e265c99089288ee333ac3b88ec51cba14d42138edb2242276a76dd30722422762762c92b126614cc94047718ee224c24b8c21b1bde25c45148a1d149b288c51287330b064faa4b8c21b149a25c46f7c743227d25c60ad8c851b02109c4b88dcba45229424b8d3070c9a25c411589a0990b37bc5174a4d84f229346e58a4d0d76554c67586bb2aa609e46424a4d8d76554c0ad8a4d143e28a44e78a1d144624a45128535073e1ccc3128763167e40645d44ceb947228ac51e8a3b2a064c1a526c6bb2aa63b140ad844b19d62932762c565073e24ac49a931d126533ae35d955319d6360651a84d9146133ae35d842717621d8a526c15b149a24c41cf87630e2659d43bc421b84f20e8c675821b0e521cf4b1686bb2aa636046e5ca1f139e4c844cb4d819b9628e45158a3d084e36026e5c7711b9639764e893211331372e2138d8113b64c844d14d81a60e276484b89a08ee3275c990899e843733ac17283a304f2372c762828f043636043b88e5c9b034fb43ae95528ee30b94147863b0436056c3b886ab0eba36023b8c7750ee22cfc5df85bd17913b161d18dcb0d76554c6428e5d947228ac51e8a3b1cab109c9834c85990a395499089d09cab14d409393c51bdf056c5278a4b1a571ccc6954dcb943e273c0ac837c99d70b94675875d0d7636063a296389a833b8c76d85bd1b7934ae5278d238b061d2a642c9a5133232148e64ceb85ca112c675828f043a086c3ba86e30ee21ca46914ceb874609e41438ceb0e521d8cb718919212e2442675c44b19d61c5435587750dc6348e0ad8bbf167e) (ReplayFast.packedGroup 6 0x18842ac87610e8a1ddc82d84f7017a5704294505b816221ec4a591fb025a0e7c3bb820720b609d413b824d047d416e058872d129621ec095819f0c421554096833f118521ee4a5839f0e8a1ddc364887b0e8a1ddc1e883d312960e7c05884f71342036407a800f1a4603bc6858561211a581413b83451342036407a800f1a4603bc6858561211a40eeb028270929702c439687630e8a1ddc36486bb129621ee00e887b113e1be441f494b81621cb43b1903b0d76252c09687450eee0f4481685590aaa418c82d8723065a0d44642823f210e13f4881508781b203d4103826ca0c702c43a28777205a1554396833f20b71a6c393503b81621cb43b1894b0e8a1ddc1e8944709ee309e4d0903b01b1252e0e781c92c4a1374b3144df8aba158430d81ad034e137c02a894b1f2d28c678b8a4e86df0dbc61344af877650e4a1940b1816212bc517c3bb22660e544b44893a266167618c8f948a9f5b042a785f9018614a22a7d6c10bf62442257c59d0afa49142a78a2f095e28d4449922b14621ad496550538c2252447ba459da5221672825c0ed015d167605884af0a9e28bc51a923d29be28c22a7c54f29161672009c0132e2d3b3e0098ece94c7004c5314ca38026328a821c0132e0540f600997009ebf004c7af502d80265bda7bdc0131ef5409600991bea037004ca86434980260d22613c013184d406600992029faf004c85748ed802623b2660c01319813f46009921c9e13004c7844d9f8026367a643c013190d30260098c08861b004c18649a9802626a27ddc0131f7502ce00980b29f8f004c80d400f8026003a13fc01304fd3f1600995689f5b004cb6e4f998026457a303c0130c0d3e56009903c9f27004cb244f19802658f2789c01328ad3c4600996589dc7004ca2e430780260c1a76dc0132b8d3b1600995ce9cdf004c7d646df80261b7a53dc01314f53976009932a9b97004ca904d89802651526c0c0132b050ede00983b69a57004caa44d2380265402642c0132a9d320e00992489847004c9994bff802651225f3c01328a1296e009904a9497004c9ac4a3b802648ca519c013205928ae0099198944f004c8d34a25802647124fac013223d2686009914e9337004c88e4999802644524b5c013216924ae00990b69223004c82140d980260362450c0131e3100c6009803090af004c789459d8a9e12bc058859d1196215c8a88a47134a228445848579f461c64a8588568b3b16742a788cb1335215e3a283cb26de0334a3587788b3b17f42a7d2910a9d16361cc88488a9f153c2c68937134a49ec94c458da78e42ac488454f816212bc1cc95310a2e24ac42b858d0b3a269451f81230a6a239c2a7492b802617d48979271224916762ce93c7247a268242bc0130e864904a8385fb224d12be25789f50162215c5198999125604740ef88970672062c1d1832302aa310493a896a932f0474986485790ae02c41cc89972115215e42b84afa52212ba4f2c5f526dd27461cb89d093b3077c1f049d1851250524cbc3cb282a1a7c7b8498fa4de0d8248cc8b5110d12be2578919119614cc9788996923314cc25789190162163446592f114aa27fc52389a50732153408b898f139f25cc1159416923324642c644af816216344e889cf095e0e5c9788937134a4e9c4b944af8d7212bc3b149d58bea452a257c53325e25ac425749d1802602c41cc89cf1f461c643898e572a1650f4a8049cf8b1a49ec4cd499da34a25ca4cdc53326ca454451444afa4f61532058d291016109ee2bf854a816302c413d84af1336233600986d521a612e45f388cd20b60a0c28d8fd0933702c4257827b149a233635f86d509722f9c621821d0e360b9490244af84f602c425788cc925b17d491c48cd919a28b497e8a34919b224c2fa85928e0f454452744af933624b446584af0a961c1c3a788cc925b293c496915093371654058485fa2b6220a2c9c0130e8a1dec1e99124895f239c97e8a2086e71d14441427ba52209ec0588593095e217c1b992390bb217d4a4a8a4692671b1c7ab437394aa27fc4998a4706e61dfe2ec949486e728d452388cb0e8a266c4b983730e76294c37194c30efd0dce3a28373234918fe0f3893686e73d9c29983a30efe1b2437c863f0c8a0dcc782499b946a14cc4588117131e265eae58936931f4cd4898496d8026029c89895df1f5a06aa499c0130bea228c3a288830ef60bb4499485f90be4bc451949698e8a265a42fc85f119625a242fc0b110be164a457c745115d25a68918592895f164c05884af146628d4344896911961d424b4ca3310be28d2257c593095e246648c8a5514b64c6c641491992d2233651494cd148d12be2c988cd144e12bc52a48cd8162164c42f80b11452239c9838a530e8622bc2be936690bf1d14af088ae8bfb290c97e8a4e8b2b1d142da88ae8b271634517427ba522275c058827b13ba27442c989cf0a2e27544f2898f10be246452693c912bd164e4e887450bfa164c4ea85950cfe276436d82552bb51656213916517fd164e36a888281634a44058433b9846183a058c0b124f6454451a40b18b2a28ac0588a39147e266c4b693cb146d02c6058833b144a165451588cd252a164c907892da59a290a466c92d119a26949078972919b48f44ce94e5119926764ce8c85134124b635f8a4f11324f349658a4a8b2b)))) (q (q (ReplayFast.packedGroup 6 0x168c4974751813202c43a88893113e276c52a8735126a25a451e489381621d4404c8899112655ec4ee88a3147e14dc89085d90e8a265e816877692df4b549fe489981621d4404c89d7113224c45278a390e6a25a629b91210e9a17640ad923f0e8640b2497c931112a290a48fc689132d1d4629d88f32c1a17d49a34707acba489226fc099016215f426f89fb123e1c1c2d4934f13f11c1e4fe95e113fd137e05884df0e0e16a404c857d0ea229144cf81df07ba0e8c62092c319ea25ba3a8c0b10e0e16a404c892e8e0f15f44b487070ea2137c2be8c3781621cb489181df188225cc608c6bb26091d4604c89310ea202c42d48a4303be15f48294751abd2293a26fc751242a137a522d6eb20a629124cfc1e7295924be2be892f297252b24b4d15114a91c1e04c857d0e0e224e49b957b12691d461b684df8b6e15f426f89fb13fa448c4ff44df81321d4426f889326a60c948aa92d4912724c4ae6899e8ea302644b488930e8a1d425fbc53b2c191d463a8893703be0f741d1877b0bb217d4b838a3e9127276c89189dc8a9f045449d8030860b0c1418880d886df1df40e48bf6843f0d441364099843e02c43968fa30162026410f836f112630441dd9133073a1cb43b18c830a9e30dc09682b32c7605943a284ae986f158c0d680550565224e39688931f46320a449c3bb03f207d40f7889303264dc47b08c370e3e298c3bc48938aba1c74257436f8132087c1dd913306de087c058872d1f46026410f83bb22660e74058872d0ec6418c7ca905b182206b4b1d812b025a15642aa8165116a372c38f96890b6e1a7ca8288929b970eec89994330ef21c9c371869d214a372a7cac3bb22660e74396876320b6304407682b32462476c09681650ac23e5438e86e90ef1418e10f809920c60c3c60850638132416e0fc85b6a07723cc2ae853f00d53fa61f59024843f02c404c8f1f043d3ee63bc82e107f13c7e1ce8d978e5a41d2035c06b0355087e10f852490b323cc2ae85630a7e14f4227885900aa01aa613c77b289a1de24b4c751149d0c1e1ce8968843f0264058821f0e8a0c1a4afcf972c750c1e1ce872d0ec607e4183812b025a309c4af85fb1f2e4564b1d4c278bea220c34e915c92bf07e43bd91592b0a58ea183d1f7073a1cb43b195c512be17e42fa830692bf1ddcb1286e9184d0c1e2fd9062843f02c404c839d0e5a1d8c8fb83c124723fa42fc85fb060d026604c821f12be0e6419583cb2a1653eca6b4c83a7c247ba4afc95f043f087c4b1cf1714a9087e641821f13f627fc45389632cee264a10fc0991906087a4e7c5b70ac5087e1cc821f1b2e36c42c889ce9b6316444d24d978b22293a10fc399043e1c1c89189ce843f1c1c9a9821e990702641cc80b10e5a01ba5fcd26f267d0266948809895472fe46ea495fac0602c243dd2fd14892166a46844e8bfb12e450e4099813221642fe88a71afa21ec3449167148921ee8b3971090b302646be8859013202c443d81170ea2252e4ee89299eb6269243dc8f30ea227fc5239493147d216e89893a110dd216604c85b6907f252c4d242c1873e0b023b9c2730ee609ba3c5c2731e3e09ba3b9c0f300f118d6937944289bf24a44ee409981621cb4518887b0bf2026408b877309be056c9a987432032095433b91731915137e3b9863524b21bac51880b110f602643b986350bea17ec0958f97027a17e464184df06ba3a7c6bd82190f1620644e544df8bf602c408b87730bf203642fa8c830e8a04b441f8341049a215c26f483f8bf602c43b985f90bea320c3a2812b027a04b41b3832d047e24448fd82708f1726846f083d91d0a5bec0a28c4a8ee700749fe88a28c6b21ec3ba8773013202c431a815b04aa40643394635946221ec2fd85f90bea0f4464180d913421dd4058809902563e5c09681170c6a1c8469180ef082a598c10e86b08c6b17ec2fc83d101b2036c4d085f519061dd43b98f97016204f4396962d1b62137c1a8833f0ad232146f08e411af63afc85283ff03660b5c7dc8d971d59137e058872d0e4e188c28c84df0afa52ac2ad44df843e19241158f5b12bd087e3a889a4813321ec0588a31107e087c04c801d10b1026641f874510f617ec2fc80b10132056cae98255134203644b8855d0ac2216c33b8be10c6a0d9c93784de813320fc43d8a310162087c3c5809892e31c84551478ba4b21d142fd80b10e5a0944170878b0e421c9400f83668f171d14058856112e23c94196903a81331d14058821f0bf617d42fc872d20c6268406c87610f161c84392853f0a7a342c00f809906ce0934018478b8e5a1584b1c89710e460cb4197878b0d6255546c044df8a325554b35421f8bf617d42fc839f2d16416ca2384df0e3a1de417582e7043d20fe43d85fb0bea17e451887730eea4234058872d107e056c12a867528ce322a41fc0b107a2416c843802701120054042883f047e565a843c3d1134237848438d2512e20d4c855c13f1af5087e396839f2d16137c39087250a7a569c0d381ab0c360adc050821f1a55423643d87750ee617ec2fa85f9016228c4396834507a20cfc645867502b6416c4b8908710b3228c42c9677107d421e4d080d901de342a4b8c72d0ac21c9c20d8970a0c71cb43b1944709be2684ad381a6a0b70e7ca238c82929708ac4b9487ba2a602c443d894b033e) (q (ReplayFast.packedGroup 6 0x22d261dd1ff233130563308c14949339fc73e847b1875290606180d303fd25be4b78a410bb6292222ccc1308b14d1e27a8620a67f2a642f48abe900f4d1c4034ab1a67e3a82403cab10bd2201a9a3c5db100d4d161109256a67f311c23d8ea8a38b10f48e25191a32230247e243cf91e60f3c8a3436384aa0d8a99dd46d29663d6a99ac41b099d2ede3608089010a2edc15f51a9a3521572999c0ff041d4cae2fa923e8cf3088408b86789f3304b40958f98a63b46cc437531b8b722e6a987d1fb08f6312a93ccc8913e90a1642b828524f14c36221966082df00940b7406da42e01b2985c73928b5321e0138c8699370e5c64d52fd85be5bfa86fc0f921bd4876317921ca5f714f4a7b52f18d7a561a784c5551e1131b663686ac8fa301943e8519380c2464a626c06718994b562409628a1af1b0c86b4cb585e232d2643c019190d20061b488009f5b039cb724cfb99f63eb28f2c6bb2dad3c662c8965285af0b5c8f24ee3adb23c6249ed44f1dc516262c4893ca59b182ca7152c383b2228295ac05908a51f664d081a68aaf1c9c3ec85570899289e051805c906b01f441a43cf887216da1e6c3cf079a289a561c239061e09da55ec1f92b5e0414b1d41138e4e041c08941678182059a33fcabd0cfe2b0a8a0c105026526ae157914091bb1b0c46e45838b12160c4d5401180221fe421652a3822e3c1a542c58315094a7e00e871d049e215a94cc43d28ed4a5602b8562a51b04bc018842f1d9d4a2e2f08aa8a507160ca324aeb873e0284575528182e649c42ea87251c0d49c60b985d682df0e5c01680171dc62f9c140816f01b120362f4880c8fa71f4c33f8a78a4c7158c8ed903aa49b119c3015249a93e3b1220ec443083929662108a58a2a3454447952418d8e441291ec5db1535417e395905ea46704c40005035a06a01e28d4c72b0c9e46a2913c99907f5488e2c99591220542a64a790a90eed487621a93f8a407014c02b81aca3fb034c00f4e6b8c564a0c20394249ba339ac6e88e5aa16f09dc1a282708b270f442c9474f886e1d3a20ec6c3083a598409590b6a38b169c90091c50a7a47ce29f91dea3df40f42e851df847608cc0184bdf97be18c411d8030a39b0ef41ae51c58cae1c842ad51bf8186035c295474f8c56112489245a58b4a1d3a85bc8290e56007432987210e3642da8d8d61b034946ae36b925c9247077c49151a98aa61c9a8d3cc471a42052c6ee48dd88862374b375199abc63f5c36845098a36142406c425784ae5092409c7451025136600e86d509b144ce899920482c703fc0b15195862624328c2c42f1a5546061ca83b529e545fe00b80ac95532aa4548516f985613ec8a85169abba0d720b3c1ef073a059c8b2cc79015a58ea8b0c4c1005e0a3a8afc1ef07ed087610e86ae9e43149c81f8f20a2b7451cb118c2aa2a314ecb3c514f8182520a89fd5a904af095c8925137877e0ef4857513387a60f4485751278e5a14ec39351258e5a215c7e250af8a1a42ba88fc3d101b144763b08702a2370f1c1e480d894b7436452d51158c1207442eb51038a460362878c52321c3143c06c50d9abb2157286acf2504e142de7bd8560a16b016ca3450af8a420362846c74704aa482a4edc53b13b5322e2798c8aa10f075c06c5063885e00c282dd2390a063eaa829c725190a40b621f916086c70d8c1394f9583f63d861b48f2186320fea3ffc3b50ffd372e31085f7114136c629b85e9224133d62fd88a099d70ef44504c37877a2fde1df88a094ab0cac1cc968e948b095cad44a3d82d6446a51cc6331f8927f61d180cc93f712742b049f9825600c24edc72d27b2420a4ebc3b506d24e2a376cf21025d0d8e37694eb04aa1d1c03a8077190a0d7c1b183d121c11bb623386ed2651272e1df80d893470be47fa499f824626924c9c4bf0d5525be2f48a4092d31b041cf9382926b0e7c05381a8925f0c3cb0892f490b32164053903a91db07e48fb88ed2d81247e08b8cea914f1b9437380d8913f1b9493184f9221d0266948809891375884767421b8daa1ad410d920487130eec1ca874524720e247d547918daa1ad490287dd0e3e1c6c3c8838c87130e2441840b18a7653c204cc099190202c244cc72d1e39224e7ef89dc8ea31cb42c646e1862a064226fd47b0c2102c626f80b11e2e291c4ff81df013235f430885d914a102c605884df01321cb451886e127ea3c5c41f89a50e67047419e46e189be02c478b89ff134a27740ef811d0ea2062a2c9c6e124b1137e26f8d7d0e8a3c5c4ff886d148d137e44c809909be0e643a284a92832541c0b2859289bf28c404c80b10e5a2f443a287330ef61de42fd86e109bd1cce1e883d309bf137c2c985911145164e3b8859289bf137c399920f22a22692399d15112e5086e399821a89bf45444ee409989be1d5404c475182aa05645fb8a3e8133258c51884df013255ec4d2811d067a500c41f44df89be491444984df248a02643a88a551136268a3a8c751013228c461b8db1123e077c08e83dd18820ce40c583a3261625ca04cc099126e25bc49848999e2e24da3a8c751139602644c9953d1eb5224e4fd89ff114e4ff23a8c4df248a1d4243dc8570ab91d4604c84df01621d4443d89dd148e24dc4d283250672045c47995f3147d21ee44984df0ea255ec43d489389be02643a88a4f1486) (ReplayFast.packedGroup 6 0x9caae2c213047d56de49184b7006156ae7fe93bea7231ae41cc93912b5523868d688e0a9ab097c339523ba4761922a26c12d29a9027635c839d1f2e06a404e84d7289956ae25c952aab47040ca53559185da465a868cf5b21a2479a009c16d22ea31e40094e5dab223972a2ac53b28a9257e8b2895f1f2d560e396839520e94d861cd9582879b1ae41cb8289179e029404f874b010a2ffc49e9361079a1ba425986ae919b0c8c1108f86870f434c36a88cd18861c8438d838724095646146893cab0f14c42ae4d0f9a1e326aac1c4b920ea1c5c38a85d10bae310c0e8935b8db214229a1d3430b6e4d6a64dc4b9075e326c3908386aaf7074487b550383e6540a760c7211d8155a625182790d61447e40987450dd21ddc92c85f9223d3e1e8a28f871219559e13c9544aab708ac14d555586d230eaaa7c22b20ad552631286cb0cd11bae3758faaa7db0da412a90cf2a82400a011c02d0045440e2ae90d92c56156a223d6d9088d288e3a18a229ff314ec7fc496d873e25b2784c6b72a91368e31c93ec8e9718e43a540698a7a01a23a9cda30ea5295604391028a9f4bec2a7492382563c2242cc39f10b11e0623c878091ff0f5c491438987124e3247bc74514a9017e028805e91c3485c4704387870e23fc47b554b8e525c2aaa4c0d72df91fce0c087f288e7528423941c181ca0702383c70711e5492e0e28c2aa2b730ac925915aa8ab47dcb059454aa7b0ebcb7a84c0aa671cb4a9b55218d760a24443893f114e01ea612cc2508f638528f7c399282936066c091eeaa373e6432b5513abba400c310550f86565a341c6550d84e2542e1a582769a8f05046a351ab8dee131c36495fa9f9f09347e7517f8c5a1adc35891ab11913b0676086aa9f331c847cc856080d7005c096806a92bf45fc4af516583f20e748b24da9820e36a255ed54120060d724afc1f9157a257a67dc1d5185520c61ca83b510620a3467d550983de49fa660c3c10e8a33020bbd62502ed541e36a88c8aa0b187c6f0550383f626a28ecd1d92c5a56341fd4c6d872e0a2463651e5a3ca01545e7550183a20362a7ec4b9188653ee27b9000a9f3128ca7b4115851a0e1408a8030a9ef1b248c154058b165012a79c4a3270d526e4649183051e035c92e53238182526a950c09b2645288e3198a230c6653cc393523f8b224a8236dc6db247d53ceace85c91a810f4669183d10ef553964738ea0a9bf27ac2bf89e6a49b31dca3746e98dd61ba406c49ab80a626aa91fc743247e1de433881d72499536e13c84a32145535e4a6857f128152e62889560a96729fc2138a60a963040c87f54ad8cfa1be225ad03d096a552c2e853679026348a987c5b726cd3a96756930f1d494d3e2d0934ea9574d4454c54a385da4cf2a4cc0bd00f152569dc876ca62f2a2c22d8a3491cf4f7c47352a7a54e4c5aa49d3bd01ae4e7a97cd2f9157d524612682512779522e54388b1154d2aa65548a6ca9071c8431c844f0ac151ce35886ab0dd646da654c585150d32364bc8a5d012225025e9c1df012232345e98ca9029215646565369a6d22a1aa35c43f228d2f766568bdd028a3262a34d07701aa538aa33d0310941519625084590131518624e855ca8bb26a435653e1a07a4f82a2dc25126792fd645a8bf500614cf699e95ab0ba527564ea8daa932739f404488b5132600c2495c7450daa434c902877712561e929dbc6250cd1275639095b6879f354425c83cf0ab2454210dc6d504361dda475c5f511b6275447593b6a8b31d0c3719450a7974f2ca6d545781220a72a2acc6901b151463199197043219caa23c0fb288d513e2c89532a89b229c35554498c32187c0ec8d22a7f3157438e94fc95071604934802f27f129660b881148d0f4f7c541868714b11a6e31d869aa88f563c19054398c66546c8db86b0a86720242b0469b916a1a6c0448e7ca83f485ca0bd03d0ba54f2660b93c91bad43d620890f4a7fb18e45fa4f5181860314378469b916a1a9434d80c91ea14fe631c9316a7db0a2c3a54a838d0e1a3454153eb95023c3453b53e1897e10629efd3df27c22a1a9f2c51d0da5466635c90db23321aaa9f0c421084a299a9efc423084a297233fc67f2acd4f2e0f081df14212026390880910ad4f2623d8dd8a4d311b4934858101ae0872369cda526921b4c9ef53178d6a4c5c3554ff9805a12fcb6f4ab981a6030419046838cfa262233fc67f0d061a2455c4a9b9ff22a6a406c80d100d4f1e4538674a77b0a3c03d44f989f21aca9dac3f504b20d72556c601155945a68b483fa9ea318e473e8f510de12fd65fa874b896e436a3a4c7490e954e86aee83f6a50b127413a523da946174a556cab51d692aa62138a8c953f312c6f081451af52036554880d0cfa178491e480d901a176c54f4aa9955a19f45544aad901a2ab255acab50bb65162699c4f723a128b635c807a944328845164c13896e428a22cd285182634cc22c539fa4ba40029cdc4f70de14e569c683b524de0d729c1c6b909c130ee61d92aca6e33d3c8dd9182a54f4a9c26053679afa3ada9b2c35904e94d6653785e914bd3f8e7f1898ca6a754446bec58f1af9399671e81491ab530ce35d92f4985b30b433086631d5d30b671c865f1c85305660a8c2d0cbe30ca664ccc91c320a5c732407b80f61ab28ccc2e7051d39f635686af0116))) (q (ReplayFast.packedGroup 6 0x5bca09dc0d3057a551c1ae93bd0ac204ec6b1499b82b616dc6be8efe8c070efc06a874704aa4234aa3954126864c04b1e8ed682f305e418d8603077a142225ac98303c2243a0bcc3cf02f20e8c1e084b5125f2ad44cd44b58e5a1ae41f1874704aa18cc99296810e4a0cb425a892f0a2a578a25acbf51276012c02b827682f30f3c25b8179061e180a0bcc179079e1ae47cb8ab509693e5e31e841b0872056caf643cfab060f3a011c3bf01aa034c37880230d760c3c93f81c70ede56ec355939f1e3f130440885608047035406986f1077e3c7c3b083f7038e1dbc1ae95bb049a086477d80230d653c7e378821d098200bc31c93bc93eb1ad406c89a909e20872234c76107f902b623484b7156a02b41d1899ba92a2acc4ac858b1f1902b625b80ad0636180e1fd84bb81f207fa25bd05b0c0648e2056c4690a4a02b435d830f1dbe0fec5208f5513ea30cc1108237251a202401684c12002188cadd864b206e4f8a056cab508d212ec05684b6896b12d4a48954706ba40dc2b044bb8ec212de25a94912a8e0d7409e90370056524c2b044b58c7a1c8431195bb206e158420d95ed0c9619fca8a92a52a4911a684685252bc601dc18c8db88833403c925437b8bfe48e2056c7b107ee3d542ce409d876a0ef41df872d0d72367404e839d10920c1c61193e0813b0e74a2686b90e5a1d1c12a8633264a5a047cb8725065a12ec642899b034e2fd404e84b708d2106202ec39d060e1cb44248167015a0ed41df8f1f077a0e8c2928ab506fa0174126835906a20dec81688c30e4e3c4c09586230ac2106c24e96cf0c950dee55a95a710ae04b421f8c790ac6076c2be861115664d4454b405d86f6017476f880909693b7e196914a896b3c4c9428561025609d445a803100ee12d406c437b8c7a0dec76f90830e5e1db44c689c9158e57e45625083a05a1cb4841826e86fb0e74396830f06320fac1be95a72b0a041481694529e3f1d1c12a86332d0212ec292469b825a52342b044bba9d6414a1bec30f06320fac91883e2815b3c7c05641798e5a1d1c319801f219d02b68af8167015a1cb41ce8849060e149455a869b0f620fec0ed817900ba0df41ae824d1e2615f43088ab3155e2aac9dc84ba86fb04f481b853f0ac2157424e857d04ee18441108aaf24ae2aaa0bcc0ad0e5a0e7442483070c7a0df49c6816924de064c3b781790ac2157481690852b650df61be837b2b76524234dc39d0b3a1a6c9c6926f0ede56ec4c9d02d096a397234dc59d061e0c1c55a80ad0e5a0e74424837d049a0dec3b795bb07ee076c25a905306c240b4695872f0afa18445598aaf155612ee36582d2896b12ec21794b486f705fc09e90370a7e0dea1bec35d2a8e05fc81b837ba91e1582056c39d0e8e09544eb90cf2a8205fc09e80c103de5424b1d8c79061e02b20b3c72d073a2124183853b02ce4d2c34d8a3924be12d20b3c1670c7a0dec1df83bd29ce1cb41ce8849060e33ec292960b275e05540b588b506fa182435d807b050e238484c89928c134ebc18383bf2c1605ac45a83bd0c1212f487180d88c130c1c1df960b02d61cb41ce884922ba426435983fd27b2064caf4437d877e0e8c29d872d061e0fac2ce84bd22ba176484c86b323b20df4397876d13e50dee1df83a329ce0c1c3a382550c665a04191960b2946055436495fb06f6442c4f941678a761cb41ce8849060e059c9a593f90d35059e3049509061e059a304c72d073a21241838cfb0a4a582c1ae95bb275e05ac3045519847e09baa51c2552a3251ae39095eb28ab49bc91e53f984aa1d1c86793ed2a8e365e93785d28d371ae434d81d092bf54cc0fc839d0ffe365c4af515f873a0efc8af53e182b616dc6be8be1230a18ec38e81d10c022ad477f4609849a00c4470842f27c213fc30453af825a51aa4afc8470dba438c18483bf28aa257a34dd60f02d61a6a899c7210e4a59fa67dd26f19f6582a2b4d3af275a0d7476f94a30ad143fe3a2913297c301a46958445025a158a203c9710e8e461412a93f92c6e156c43e90ff0062101c5f0563d84aa1d1c00b8075087e43fc139872527ad21f6197810310f958de00b90d90e4a43fab15c9730d022622b14c9c70cfa2712b11c32b2289586e0298fbea12b3d3c84a84e0ac2326e42cb89aeabef29bc2138a8eabc718ccaf155b994c224e44f195f314bd05be88d816ea29708c4adc41d1a296310c1b2960f229e0744531421b8e8a57dc10d55edabda48a44c4560b8a7648f2afdc9eb23ce26e2513c445144d57b695b922913891bae1e0905b10263e5437580d890fb09549d6437d84f2086443e837cabd323cc8a385b7087e56ce217849d2b6600c2af3c057047d578e3a38255114e19ca9ecd3d92b895786259821ca96352c49d64fcf86563f3aaedc8a7232d5766126823104dd1e2e3c582730ee6012c2b055d387a61422ae8c0a100d5573e0f9927e940310942118a00a60309543a383fb219e5504939492f8d8e09544978c3b0b6e518c0348747230a095411b901b10ae3214aa0855d275a0efc81b4f5d90ae440a3a5cf5d05f912de3a58433096e0aac2704419861e0e7c35d88b518664c0415d8419033a12ec93f8a2b07f50176050823700ea10fc096805ca30b00ac196824d21fd3c4e8c28f129fbb3e44ae886929d4b3f747525085847e084c84255c7a372) (q (ReplayFast.packedGroup 6 0x1f7c3a38255219e550409e47df81d607cc1818f950eaa0da43ef8f9d00f2005c09e835d0ede0944130855d01b21ec493d84f722c654423efc0eb03e60c0c1b490230dba3e543aa87df0636544493d82490fd24e34ac1971322051fa62ce84f7061208646918fbb25b2440a3efc36920463e543ef835d0fc3088c13647df86d2093412880d90a1e1d2ea88927b04ee08fcb029294860703ac1b486dd0eaa16d415183fb06360c0c3a38255219e550415e813d2c4a180c63246399c7213ac71f430386d20fec184831b07ee1ffc2da90231f2a056c6f08407060646d413095470f150c0e1b48e9f06120f5c181835d04e639049378f631b761f34733440789c611c43788ead09da3afa181c2191cce0b440408c4b04b2386c01c80e3036a3d04b26814b1d4a3492151c61f01d509261ae8273044741c409e40eb8eaa0da42db8d7d01d606041ce82a3077e0ed418195110cba1d1c12a91850492088c9358639275a0cbc0d684072c29088e1b48ddd0fbe38f4623874b01c60c3cac6859d1cc6138c11147df836606c46bb926f1b6d1d2e1ce83fc84930da471e83b5077a0f5c1f58e83059209247ea87e30e9649acb6890468e9738f474182c9188e09b407282fd052246dc8fa959286070efc1de839d06d20c6c8b690e301b20c0c623926b2da24ae43a543039d061bcc5cd83d701ca1d2c148919f0d823184181844b21d213c43f08ea1198e3ac43d0910c8e970ed433d42a386d21f3c9d8951081d71d546be85b706d20f5c075926b198e0a8c1de83bf076a57bc6ee80df0fbe19743a38255230a38f43f48291061e3a0c164874a8fd30da41eb828f1cc625447ea87e328763a0c1338e17052e3c5c25a47df8b6e35f4af79511255a03d44fa42a386d235f42db926b198e1f3ca8886f306363a0c1fd80e11e760a8c0318d7681d71d546be85b706d2311c03080eb2a221bcc18d91811d06039415183bd077e12ec41b846921ee3ad454187df0e0e04c48d347df92de2ac436685092c4204f2151ce8307ae3a741fd82cb1eaa403c18084711d6a1f7c3f38ea903861fa48e784eb20123ac48eb8eb90d4e398a075c3690e8e09544eb91850f9e03ac73182a31ed903ae3e783bf06d2095471e8c4707ae40cc7ea87e301d637740a58d21206e1b32075d02b03fe03ac741943b198d1f3e1b482551c7a1d1c8c289d70cba0f5c74e90cf26025944937830f2b1a1f3c6db90e51cc54f8e2be88ed11954f8655f92f926a14f665538ab7157e4eec55d53b5a4462afa478cd812a8623c29ccc43d1f32194a80dd01b05714de62ed8df0a4472a9ca028952a2ff1d144099222a09728a49c4893688234294509846f0822174269cc93712aa255c8bf8958908f471469c884722be0c244504f978f92412c9cc82769a731d549af8f030836088469c938d076a0e5493793b49a73047c69c93791f2d4f5e5298a8b290229aa8f9c72b0d6e490a8e6c41b226d45fe342917ca26f08847a94ff98d8618b47a984b928e529ee41891f293374d7c21e843090631af453d80170c621484b09831b2302144c7fc913727620fec1ce9293201e4d7c8bf8171282d15e62ed8578888352448e693bc88631cac9af8f030c5a1adc2208431087608cc53d883127ae1d1c12a9324906316cc465938d106205a4300899aa7af5244a4993bd207a034c1de945506b94ee639587450daa4814a83877723060f4c1e5962d09f65a12978c62d00f547ce35e86312302584c978830b230247cc35e88292c2618c47fc93a10c5a4a9a8f9d1f31e41266e08f813113354bc631692f0a6cb047c0988d189ff31a9435395629e431af418d91812c26554427b8ff91e4203d49b253af8b260c6c1e0922724714e8622190d6a6970e74660534399821d849a187451ebe0c1c7fc5343a0b648e41e084b71e7e0754ade927ea5f718ac90e8c64a3e716dc45f4e6b8e8e0954735935e917f01a445f91f32cdd3fe629d86b70c5a449c7fc8c0b19094a163908cfb2b76516caf5498f8656263c1c6524b847e58149eb520b847e47d403551d9803e1c84a2a510985564422324c64d0c9218946c1514b8e8e52c278dd3a106b936960aa839728313446144937c9a1b2a2c093895499ef3c6cad34c9d92f2049c4874c3d8e8e369410c920a979f128c2e049278e4a0cb419790d90aba3c4c097484d8c2e183c2f089268cf7457c1ce83fd07ea07d41de89f489f318cc45380d909f219ea31cd03703590b7640882dc878f021400a8089004e021c3f28851047e32746868cf7187a0ddc1f58d1081370cac18986c12d4e45147c4828901360f2431c945c86230cac8a289d11f120f1c31c95210622213231cc63902d222d480d80a1179d420e08e890e9ec33d844c04f97a432245a341c68313153d86487898d1b62258269cc9af2c7e279a5fac4b309ee08721bdcfab07820dec7b086e893f729fc0f08940933748e455a8d388c07204497d43cf93f615720bcc3cf02f20efc301831b0a261b4493f81c70ede0d74add824d233216dc791855a8c0705e41df83cf0276500c3a2923927fa17640ea876f06c2321449d90d9022e15f43078bf48277180c1df863d156a18044cd813b08720c3c93f81db038e1dbc2ad8ed78afa358e3088ab3155e4a94555413b8c060efc35c8f97027652443908561022e2fd42ad857d0c1d2fd64dc89830456) (ReplayFast.packedGroup 6 0x1d2204ece3f1c323af475588731d4501761b48065015a04ec0bc9169077a0efc857836900ca02b4124807500ba57640df405d849205e41b48065015a1d5409d91690c123c5c1b4809d00ba4f62124c17906d201940568755027645a41df83a3272a088e09b960b1e2e24ba0bcc36900ca02b409d8075049a094412e885702f20d640df8077077e03641da87550e5a0da47aa813708d2582c111839b18464dca111c7c92c5a0b3a0bcc24d00ea05e40dfc49f1e2505e61b483fb2bba1ec403a824d10ae0974408900f0fe2174c0bc92f5093e017a0bcd38d06d256ec126821902f2144c9534179a71a0da4add844082771cb403a80eb049a06cc1e740eb90ae518476740ad80ca1d541b480ad0e8a33041e0923926964fb407588cb0b6640bc6908915279a047a075c3690e8a0f0491c8cc10ebe1d848c2934b1ebe416ca01875501d63fa42ce837b03aa1dbcadd83612e1a0cbc493928d0afa006cb008f17247217641b4934b0e8a3d7c0bc8aa71f1a254a075c3690e8a0f0491c940320b60fec79f89db04ed02b6032875506d202b43a382551b72461418782732bce08fcb1e81be815b1d541b480eb061e02b409d88cb0b66311c0df81fb077e0fac81b8c3f1bb907ee8178f1a837f232c2d98c47272a0f5c69081bf07d6469a0dfce3d06ba3a749378db70f9a052c7318ddd2b1a071c839413b86d202b49ca80eb00ca1cb40d9813b037e0efc2ce90372bd6088c8dc81fb097a174428186b283f70fac3aa836903f5088e056836904e5059e1b4816727b106fe1b4835d206e040c8af83690dd904ee18c830f06d204ec1ce830307d607bc124413b861e0da409d83bf07d609cc111929a82770c6c187875506d20d7467d813b027a1584015960504e502b6075831b061e1d541b48259015a045c0df88cb0b663adc70b8f1729160b1e341822b2c5106fe05680eb049a01940df938d076a0b1c0b2831c858f0da416341bf8e5a02b40758259049a0c3c0328219037e04b40958857080e0d441ac88c2880f0da48af831d825a3c4c095803106120c641b4859d206e118cadd8fbb124506fe18c830f0eaa0da49fd81bf077e0c720dfc319061e4fec3aa831b037e101c09d8f170a760da420c867f24461a0ca78962888333784acb84b4880f0c6418793fb0eaa0da418ec59d026e45bc167cf170c022ad46648f60837f0c6c1b4902b1eaa57740df40ad81d60c24187875506d20f5c05688cb0b662e6c6908f17023e06048d3878907d607bc937835b027a3a746db810f0f7a4e34b1c8e62815b03ac126806506d202b49c683b5072a263c38e82c702d215848169062858f4e3488387fe815b03ac1b480ad07d60d5c94d40ad81d60c3c12c8319063601943aa8369015a0e7418181ef059e0b1a181c1a7035a33dc43f8560858f0e7439681db058e0fc2167d60b02d657a2163cf17156a1ae476b9262815b03ac12c831b0eaa0da4056813b19f657a429d832f14b104ee78b813a8547052c692413b86d204ec01140ad80ca03ac187821905460c641b480ad19f64a6a056c24d0eaa0da494d817b027a005ca1980a90872327c78b80ad12a50a8e184831b06d240ac7aa880b037f106479795bb06d2465c01140eb86d203ac13a41b38e3a44ca075c0eb076a0efc1de80650eaa0da41ab81b3119616cc7418c471aee1e24098956b01ca2e6c23a90f300be07d46db8cc701b2367403f81b9006a138c7a082cd058e3ae434f8e62836703ac1ac8351049a1cb40df81b3025a04ac42b88c283670da40d981bf01d60ed41ab83bf0eaa04dcb0581fb9e2e180455a9296837f03ac0d9835706d24a6a0d9c0eb07ca0d641da83bf0976226435d824d06d209dc4ed920a81d70da413a836907f601943aa847504a203ac0d988cb0b663a747418c471aee039416581bf0f1204c40fa81931b6e542406c805f00fe138cb348cc682770da409d93b4836701940d9839b06d21ec488241b386d203ac3b7824d249609da075c36907f61d5423a926f2bba071c09e810f247a180407588cb0b663ad474e8e83188e36dc69081c3136e0394165807f006e048c7a088d909ce4faa075c36907f6071c09e810f2bba123a032c0650dd63eac7d2836900ca1d141e09239157a0944913406586d20c0c1df806504aa03ac0d9831900f2005c00d813d2bd631920d9c0eb00ca09540d940eb86060da40328747230a0ed407588371eda09541df83bd03f60c6427c41fb86d236e2075c06504aa0c0c075836903f60faca8e406586060efc075875506d20a8c03282cf06360c640ad80791bc2005c025813d21563492167c065063a06ce1b480f52a39019618e83b5077e0da413a831b0b3a056c2718e4104e6312c6f080652372038c733808120660b3c7ea8fcd036606c46bd926f1b750c761b48837076a0efc1de83d706ae08643a5926b04c20974203831d21c1101e0ad8ccb1bc2399c2038e851af6386c16380630366405a3a5c36906ae0efc1de90f102b62a7a151c30301d60da40fd83eb2a3a0c0c1f580eb03f607e41da875506d20a8c93596d11f3a01e402780171f0a187c2b1927b2a22562c75091dd0a2e4ae448242a381d60c0c1df83bd03f603641b4875503f20fac1f2824d0546143ca88927b04ee1d2c11b92411eb90c0e075836906061f7c1fd83090c4224440ea88010d991f7e075836903e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9b686c82bd27e508ee3ac8d7d155a3484479811f047649ac2b4926f236108ee3ac8d7d155a2e6c0d988f31a42047c3a39185047636e42b48273062649bc8ec91f528f2069211dcd210eb223cc08f8b9b0a4a318411d91f52c0a48ba11dc26d15723f6c8d341fba58a06fc03281fb022e0b1c6be823b155a2e6c0d9841108e60b3c65e894b23f62ac2167d0d919f60d7499e955901a601e4102956c858f4b1489e42bd99f636047c0835c83f744f46be8aad057a104475441bf9e2e01940df92910b6e35f40fd823b058e467c52682ce858f4a446be85b704aa0b1c181c5b71afa1d141298ea901324b5c6234253a14a46ec3bb41fb837e4a44032825306261b040fd825d24d60b0c1cf823a83f74a442db8d7d06263a0c3608291155a1bcc12a8251049a311c07281fb04762bac208903d08e64cf474e82cb05fe1f8c3cc8303197a3a84558803b00e50c0e126903d08e622740958a4b250a23c435541fb955a23cc690811f073e07ea129d2911afa16dc12a8253058f098412e926b1d6e562cb15898684a74a440328d7d0b6e2ab412a824d04a608ec2088ea9057a0b1c167c44b29c90b1e2db853b2dda33ec64185d721e61b3215ec8f31a420926124931684a735f42db84111d5208ec5f0931704923484af38cbd1c2e2ac441f8a4e8493267c22d9698847735f42db8201279637720dfc25508aa06fa0fdc6350f1106fe2db935282f335c40a2847b1ae5059e6128e12813b04b451340658046027403281671e2e0da4423416786d202b443c8167187620c20b3c3690eaa3c5ca9d84308153127c2ad40659e2e0da4011872b013a06cc05680a90eaa059c032878b01ea46d20b3c5b524f623b4098811f1a4102a63aa83690b6e35f40548c3b14f502a63aa836901521492056c74507822af491c40a9955a18b40e8406586d2008c395809d03664e543aa80650dd64b6c13a827306360c64184823b1cd6257c0548d3902ce1cac0d985610ca202b20b3c62d0d6e4ef46059640815b0f8c1f8835d24de327a032c36900ca00641198772813b008c04e825d1e0502760118369013a02b4561887902623c5c1b4884706d21d549f183070b66059c09dc369275e20c2056c09d00461d541b480ad0b6a49ec098830711da0c2c09d8f1702cf0da447682550eaa2ab4a73862d0d6e5242056cf17004602b4011824d00ca09441b495cf21e2093403292db23e60864375825504a21adc97840658eaa0da42db8d7d00ca22fc556853b113a436421b8d2b1e42149204ec02306d2027456181671e2e0da4423875506d2232c2d98d21023e0c1c53d899a82cf008c43c809d80461d541b4809d0b6a49ec6908f170eaa49ec2da825504a209341b4811f060e23b4185816729ce18b435b93bd02771494187823910dd02761b48023049a02b404e835106b209dc11d885723523b3a056c2591e0502761b48023013a09341fd82770476215c30f855c813b1d541b485b71afa23cc0df806586d24d0a011c36900ca0174011809d015a04c40fd915f19d502b602e8065186e02b41b4809d272a008c02e86eb00ca1d541eb86dd204604ec18d822306ba49bcaa38b0b1a4a05e4ac6802b24be04f4801867f01aa3cbc693413b80ea0da4811835d2b9e04f40159518815b0274011805d00ca30dc1b4875507ae1b741ae926f015a04ec0bc82239e2e047a0bccd151a3a33e43e68d1682770da49ca95c6815b0da4811835d2b9e1f8204ec02300ba01941b48251013a04c48af88a0813b09441b4813b04a22fdc78b83690dba095412886eb0eaa047c04e831b1a4a19fc45080d503e63cbc12981d51a4d02761b482510159008e1b4805d00ca1cb42d388ed013a008c0d990d9025e040c61b835c80470da4032805d04a2008c09dc261015b573c450402380ba019412a825106d2169c476809d10221bac83d843f087204bc08288a103e6372c9c683690a3a169c4768022813b20cc783871d0a7e10fc8c2928c80bb1d541b480ad00ba232c2d9809d2c2a04c40848103020a0c1c0bc835d077e04ea0dfcf17155905e61b482612a1204ee78b923d15590276032875500ba16cc46580ad00ea0da4690809d28061d141e092392696461455e87c91206098411f958a813b0da4032875500ba16cc4658d21015a01d409d809d061e0c6c1338e171d6e3c5c16393d882770da43aa88cb0b66059c5cd874729d609543e79185190a0efca359042813b0da4032875500ba16cc4658d21173602b404e81b302760ef41df90af0eaa232c1b485b3077e059c03b83bd01b251546bb8f1706d2232c2d98167097a174409f85d91ac5059e3008eb5136e048c46c8a770bb62a0209dcb9b03660fec1ae82bd24de071c91e801f226a2ab204ec36900ca1d5402e85b3119634845cd80ad00ea093412e8f17023e02741a8835906ae2ab481e8a3d118502761ce818111960da42d98e171d060f5c74e83fb27620b2c0ed9045198e06546b185d9283e2ad202ec065015a01d41b4805d0e8a0f049a59185251a04ec197810306c1017603280ad00ea0da402e94eb04aa32148a5813a80bb1cb403280ad0eaa0da409d805d061e0c6c1309395036602741ae83bf02f206fc78b8166837f0c24611837c82f30efc1d18222813b099c23a926f2bba40dcb0b8cfb0206400cb1d80d501d23cbc21c8f910afa125c04e8ab5101a) (ReplayFast.packedGroup 6 0x1f863c58a170fc22b048d2898907ba0f6c0ed82f12262509c43747e182b227bc1cc87bd242253744298ab715165494b4d833c8fbb1f741ee46dd87461dec3bc85d90d92184c1ec86fa8cab3f7c11083db212e0bc413c86dc82b319540ac83a3138a3f7c110941310011f3e99c9331226119564aa95cd138905663e78ac524b21f3c5628745240a2b043f081590fd20e7c364878b142e1aec4e283251fbe0ce4110811710b629ac37b87ff0df61a94178865505862adc0468645099d05664e2832512aa3fbc0aa8159153a4b8419c8a8b022e061c29d91470bae583c20d84a3099a29aa3f0c78b142e09e43f0881912aa20c47ba8aaa90631f3c56287452bca1dec54e882b8bb25c1a40cc9c52b7e20063f4839f0d761e2c9c08a168fc309e43e78ac50d921d149028ac10fd21aec1bb87e10fff1fa41cf89c51fbe088415d82f10df51f863c58a170f9e2b143a287e9138a25543f08aab1fbe4f9c11082f126b91f863e78ac50fc21dec7048a9c8fd327143f48ab72a4a3f7a3f8c2f9234a0e8c92c86c90df51fa64e287e5819e3f7a3f0c7cf158a0e8caf247cf938a3f7c3c58a170752425c3f082930f9e26223f0c78b1fea285a3e7c78b142e0ea43e7839f0fbf55cc3eec1db21a11ef63de86c10e5a4c144f789c517a257344aa47cf92aa1e2c99d8a168f7b147428b93d68f6304744aa47918bb618440ed94f48f1723bc0324771a162229a129c2531afd1d6e20887028eb3100c2628c7b29c202523a5c4f5210d1d262ac959e8e6310f4a8d46eda2b245040d646dd8d822242359d629138119262ec915287ab0064b2043c798720f52117c5bb0c010876b6c8064817b0194324830d002a009401491f72db204bc36e821d017a4a4428e85171b56113c78b87210ac220f443b882f078d08761cd90a0817b0c3432491f72db20054012812f0dba00740458089004e0ef41e08369047e087435c8f170dda21543598721017a1d6c41987e5045e239205ec0cb017a14a2376c0cb2c961bc210ec0cb01160224859821c8dbb007404280150112009c04383c106d20c3c7b7823f193e565c41546cd830a332a324c369061a01940438089003a3c5c3aa881910ed18d664e895c8c134d7cae2430d8656316403241f5861a07d406c45ff933e28d22f8c39d20bd173e31692ed0e560e5c64d8289110e0ebc609893d17fe5b4c7c4893f1e2a28e22e4d29112c51626362862d21720a247a98c6d06ca47922b4c59710d915468d78a5289f30e8cb1144bd86da4e2a25dc397282912d61e5877888e7159c86344699a7e204cb1a80d888c70054a4c445594ae27fc1d489dc88830e5c14490ba883308f411a803088231c6c3918feb2b750c7e2c494d686074a0ca5b404d81161af4278862d26be3c0c026925d08120c0c28e85231c42455c6158fbb02e2477a181d35f1e0613c492e804d01160c0c2908419063e383c7e3871d0ba618b4208431fa6be3c0c02d872b011618b46cf85212be2126435e831f0e4e410c2a185cf0422084c11a8ced1192517437f81c7233a232c0d28c511e2e4d944874431a3721c0a20cc05b23b64e1411a88e0882305c48ab90ae86071cac35e862d26be3c0c278925d1c4214ec0268c2b02761d0418585b70e0d0856275830282771c9c10a81111f8d0136045862d009a104487b91570ee10136278935f24ba1734781805b0812106c31685c90bb2104404580d3039607542fb949f2be2013420c86c90d4e48448ea92112be21cac6cf87270e5e1d04964813b27a608841d081a5022e10c478b87690aa110c621894df1fbe5842218c73125051066069935f1e06016c204862d0d7a1ab488e8be7259246da026d35f1e06016c31686bd0e561bfc86286ad05523d8c0268bff02620452208c6bd0fba1b5427d935f0e0649742ff8ee2880f019c04184e51f990fae0d681a9020a58521f1d0190ac10efe25a898326222602117d2370c9107de0fb8513009b07dc28e83e32b8a015c02983bf11a607dc145801b07d61ad41cc804d00b608840449561269241ec2be90af02ca08bc0d2838d03b60c8c39186ab0d92185c19b89b1285226ea1f5d56110c10f8e39586bd24aa0efa123c147029230820fbc247077e0e6490895c50036015c029920311a6145c0fb81f101121ad4424956113522cf2123c3bf0616091a1e7c46f08b1091e10991f52bce234cae2804d00364a4414583cf073202249018c77038a46343c881db2c0a1ad4ab0903f1d8a266435584f30e42492c2d78459119625bc30b82471db90f3e1cc80890a120c2c0b28c772b890efe109828f23721b64ae143b5a72212e4aef8ff886fb1c34ab38f2686f7428c78491b686bb10f47a9435982da1d8c38c8f5886af08ac865431da7560a6a184c5a70d250c0e07282c925a90b3e01b9116856f0adc92642c7a5162a6a15ecbeb19ca0af460e814d17e50af6672963317c509b687690a884a717c444542498c363e142e942479442290a11dc0d9209207243b741fb998a2f6423d8cc2837f3c5c0fd968303f606fc90a91fb060506fe0fd8745037e08ec79a8d7d173634840d982531d521574124423ba42a16da0fdc1bf00ca4b140fd865d0e8e1d648c28d7d1c7a2ab45cd81b3047621f48a59225065606041368cbd02664674a528ea10066385c66388e70986091cb0a8c46848f091c06e96b70f95)) (q (ReplayFast.packedGroup 6 0x3c2ce84010ff630b42718460802300fc6e38f250022127c9c7804b8c3e012c4e785b88097187c2d88f7f0e3a1582022c56300960122008c03f1b8e004430e8e3f1c7a02b471e803f1b8e21548fd80791a2a005c0a18044815b12542b38e3880233c940088d1523f6125471c80ad1c7a3cdc46540ad807e371c71e889d1e86159c71f4049826204bc084855a8023045c01f8dc71c7a050c6ad8f3b10aa071c949800724de06aa003c03f1b8e0ac40ce81a10566004405184dd000e30a49358f491c7a1a4c84588ca800f004426a8e3b09ba130c159803f1b8e0ac40ca8dad033a345407f818116da05040a78d5b1c7a3f4c0de80ad1b3a0fc471f8e351c5e139c2de82cb01ca001a008c2b3007e371c158819d1a2a068442a8b6d002230a40a780371c7a324471c80490a4e149427884f7218a38ec7218e411c5e197c95e4049802201244d58272809300fc6e382b1033a34540088c29029e38f46488e39093238dc2008e4108ea05046ad82b31fa602b431c81951b5a06f40e3803700fe03fc0428e2f01ca464c7a09039058a3b146164011856600fc6e382b1032a36b403f819d1a2a03fc0d0885524d6012479280e908ea127c24a8e370ac638f47208e390a92050c03384011ab60044a218e2f187614ac16a84f70dea390a159c03f1b8e0ac40ce8d15034206545b6861f1f7a1d8c71e82b7029e30a402482b304dd0ac601f8dc710aa1a5c61482b103fe187c71e8e65029e190c68a42b18d2e30a403091191c6e00fc6e381af038a072c0e481c71b5a38fc71a8d5b00fe050468a82b1015638bc26184d501ca0b2c71d840309ce1eac63d4697807e371c93580491216127c2888e3d1fba04c479d8d150286356a056c1c72006043c0568696837b00fc6e38855038e08140de81bb1c7e38d480183c1021e1a5ea2a86008cd33c5c34b464380a20674532432d82061d2216aca7d1e6e5bba0b0ce3d1cca053caee8d1481531fe43f54045a4e6356a01fc03f185201146ad8147027e38f49c78d148023099c8e38e031c5a011c322820d00210116937803f185221540548d15029a38f40228017093e01e2022c49f200638fc68a885502c238dc0228dad0306076c8da926b196e069406f87591c7639047018e370c8a3d3c71c84791ea624c20b0c49d009e1dcc133951c815300fc6148f25020600fc614804b10aa585403c909d2a8e02a201fc1db00e2052c0a88d3b1a2a38f4081803f02c204f48a580d521cd058601f807103b6054471e88471c7e052c68a8d3b0206038c71c82d51b5a0cb40b081310a8e15646158e37243e00ec200812f1022014465b81850eb21e9c71d84c32ac105860e995fd030203546d68e3f0206038c03887491c6e487c01d90412a8e0d7cab7872f0e82058499394a50b6616d465b85110eb2130471d41619c72100401d818103a638d406a80d31b5a18e471f81b701c601840ed85470c8632dc0d487590f4e0e7c0b08e3b09864582321c5470302074c71a80d31c7206dc071806100e2058443e84010076074c71a80d500fe06dc07180610e461184321879700e5190e1098e03005e100471a81db0f86221421684c30c86191426091c90cd238ec71783fb141d1c8e3fe8fc90f863f3444282cb09864724717432d80e2076c41e42d98eb238ea16ac07103b649bc69d403f80e2076c0a88e3d108e38fc0a58d151a76040c0718b6d0e4a1c7c39182d5196e00d41a9832b065a38d43a48e37007e18e48fe8861006a38fc0db80e3030a1d6471d8e35006a38fc030816100fa0a3c35382911c86024c16c8802807f040c5b6813d24de031c6d681850eb238ec2078a131ef619cc70186a7007e38b23f5c79d277d0b5603881db108e052c68a8d3b01c6018443981cd1b5a074c71a80d300a238fc0db810306560cb4097818110fa058671682d506ee01fc3f7837700fe05843f58fb7288121f69a0828e90e734ec086813c908f371c4238c2890c349bc6d6485581ea03ec13a48479a76052c8028d14907f1e648888e40907b34ec0a590371a29206658c87628fd331540d547b182da33ca3c5c02d2c42451c26044b3896613dc8c145cfa5d2271a0acd0b90b9d01b64e2881900da34340ac89550fd22a2a0acc06d10322a2c55b8159138a34349b684251b0614445294159938a2064036878b142e255455581e715161ec40ac89ef1eea419c1d1883782aa49da418c7670c252066396815913de30443d847e9a6da473496f47b18f16285c4c487e905f22b044e2806d12aa1ec440c851711fe1b8240cc989138a1e2c50b87b100da2554535809103be06423d8c06d0f6120060ef86e08fd31e2c50b806d13b22552036c78b00da2aaca658a168f7b0884a76406d938a05644f7806d07460e643f48ac506560e340aa87bd153a1ffe29b85e90b851fa603687bd153a05644f787e1873214dca3e47bd8746056406689ee80db1e2c50b815913de0e643f08a9d02da1ef456091a513120f740ed928f18f2045c03683390e1217642fa876d15891ef63f08a9d02b227bc1cc878b142e1ef49088989156e08ac1ee81db11524a3a3f0c7e114d61fa455b87ff15821ef4a9283370e1a192c211851d14a51ffe3f087e9156e20043ff872d1516360cb4c95ac90031e2c50b91a50d7626223ffc15924aa27ba3f4c78b142e05644f7839924222b048d290b91311) (q (ReplayFast.packedGroup 6 0xf743a589d1073e0e8c2d585a70a6e26e44f58f5b022e454c2ec94c714e1086e0b4821b0b56169c2be835d26222abc4c18c4114210d762be85ab0b4e05a43ac872d06ba1cbc08e8f8b0712137a1aec57d0b56169c0b4875906ba16ac2d3821b155e0f5c3d3923920b63cfc3b9435d87ae15f42d585a702d21d641ae81ef096d05a62d585a70afa05a44dc85db0c1e26e20b4c1690afa3f021aec57d0ee60e641ae88a90f210c661cc91f10b4e1cb444c83bb25123e8c18c923102ca12bc2ce871d0e36264a1aec5ab04420d7418695230e451dce2d5877304423f7c4e6887700c91dce2d583bf0e461dcc65980648ee7259c90789cc8e4723940328a14877f10f432d86570ec247c47cc4169843616ac2d3872d155e235c0b489830ee61e9c1df822104561c8a3d3c74513060e6418688f723de0f2c5088279131e0be412d955b1e062a9a3b9d3cb129a04747ad838913d505a62d585a703b61dcc0b487a3279505a60b4811706720c8c1e591448f470c3c9444169872e235c0d381ad2dc205a40b280a10dd224623b9c5ab0b4e14dc46a88d103b627ac19283bf0ee6298419c8117023204744a681210aca1e240d3820d266d1e261928339022e0a441cf90d1104605547f785c705a23fca3b9c5a70b561cb421c89332796247c19c43bf9fbe27aa10dc3bf233e1cb4289821a878b0c941e1d4af15310efe2d585a70afa0efc1e18a970e8a55544368a0c878716ac2d383bf078615f41e28759a62226e21e2c5ab0b4e0efc1e1857d0e950f0e0ed93cb23fe40841e183c5215d1d2e397811d1f16062c6d284de8e5f4c444a644dfa62227aa1dfc5ab0b4e15f464093cb0e5e137c1d0861110a656e41df85db136a252408e92468e630c5498444df8b56169c64093cb0e5e15f426f472f937228444a689830dc3047437047238e622a9a368c11d12991b3606384b68d67434c87f46978c5a57c22fbc62d27e1166e917853b228e160cb074523887a23a42d38057009113a627484e709de3baa274cee709d23bd2284c14b1a8d11ce53a859b147d111e6dd86cd1bc1102e6fa83d91d950ee613c93a4870718bc32c41d98a2e2f3422396d90d7a1c0c29189a903b2540c1dc8f030e562124284887083b3111c35e87032db21e9431691570ca63c0c28e958925ba1cac31e884923aa1424358887104f24bcc1548c5324aa0e0c1c2840b0e4e17dc94885231352146c11087a508e21bcc0ec90490c3e01e435984731e2e1a5c6318cdf2b6a47aa34bcfe32e0a4d640488c990ae63352239ceef08e63bfa0ecc1d91e4a0d6c1a782748bef1cac31688490d7a14243588f0310e2111c28e95890f4a4bcc20587032db2148c4d482a923aa495462982790ca60884379861d0c324a440ea85f70aba3c9408b86970d6716442c7904b12e51a5e3068bdd189e3c5c5518697122e243c49287c106291a5e34b9607140a269c0ef83148d2f024419e895c8bef3d942fb864384d20af22fbcf250f11102e404840a8a3717dc2ea4509888e1af438196d90a4626a431691570ca614740268e212b021d2c0e78c2a888f1474223862d0d7a3c0c329804d1c42441462986ff1191111e37f918287730ee494344318d6a10c4464438792c226341d4896682e7446c9e9409f813e50441c38446813f027c0b944b18ec61c641c541738d7e12e44ea8e110d5e05cc9ad42818ebe1c641c8409f89721afc14092550ec6490c1c183850baa175c38e853b0a82027c27085170a26146c86189ad08a2013c258409f813e1afc14092550ec60e142ea85d70a8614ec92187c928be146c28b8513218612c62588a6303aa4a442d782bc8963175c3908c4285031c5c2e892710e261c643af80890a2e1424a1e90f6813f12c435f83970ec648445db92810c860a041898719072e2edc35f82bf1f96027c4b587028b9b286c55981e712b112c632183970d7e17342588763072e1c6470392750722146c515428185021422321d217193518e64658d208b7b047c9194593a4d60faa11ec2390b1108d631683af046a08f4b6d84bf00610ed61da8d4a8b0701440828197025d149e2c995d324b1118636e91a487e31c84327856085b30e7c05387e905810b560138089002a022c11f86bb0d610ade017801b047d0ace4de86b285634a4478b8a7e83ff17d444182ed0ef506f683f93be8343030c17096c8833f44543004161873e01ba084d665293502b62dd8f228097160cb08403f82065852008c7970f862212003c03f1b8e00446148161007e371c42a861f009607fc82c81c71c7e356c00384930ae638e2003c011185200fc6e388550c3e012c0ff81c9040229040038cb716da527cb5284c30d7e1b441f892431c5e02b440d8097052a380c8db8e2c815b00fc6e388550c3e012c0ff8b6d0402004461481c71ab6050468a96a5293e1afc1f88e2f0262156471b883f0f45012e0c0803f1b8e187c0038cb7002230a401a80dd16da012c0c9819f1b5a405471b92d3015a11d424993bf1c8209d471c87950f2e10043fd87a1231e025472184c31a6502b60038cb7002230a401a80dd10aa3cc42968e3f09e20b62025c03f1b8e187c0088c2916da34540a08d5b1fa60e740258499015a40fc8609312815b032c032404b807e371c0088c291a2a05046ad81c71fa6001c65b8e37009611d424993bf1c8209d471c8795003a) (ReplayFast.packedGroup 6 0xa1c353885706de1de4222861b18fe5192152c53d0a761c841cd87612d163224b3d8201072e54fc82a8517145a056c1438857088a187c07c856320923e740bb82531c8e1d3422a42098ec20a94189970e827f14fc29e84191e0504867ad81668233184c30781db0afa06b42b180ed811a4cd2074c83107b9017608e8952803f045c0ad82b3023a048c25b8f17107e007c02e881b1e0e169c21f88a524de03b202ec1170566048c08e8f17107e046409080e9003e0174a648aae80bb056c25b806d0cfa01741ce81a724de53245538f070b4e03b679282bc80bb01b433e805d29922a9a02ec2b300da19f450a88e311be12dc0ad801d103620cc78385a713c214c4390853d0a7610fc6958a99041231044c3953d0f1227b200fc15b022e0acc09184b7023a3c5c41f806d01d2007400f8139028603b433e805d142a0cd44198f070b4e1c74392853d087e04fc695433580da19f430b8aa681db045c159811d024603a478b801f028604e425b883f01da2abc19a914726222a8219acaaf00da1cec55d86250566106c308864b0ade0cd2076c4b702b600744198f070b4e07e438e87250a7a10fc695813f1431007e0ad84b7107e2a2400e80ed29922a9c4198f070b4e07c40fc871d0e421c9429e843f1a56007c50a813f849a44ac1b340ed907e01b433e8625096e2a240ad801d01da20cc78385a70a7a106c21f8d2b1dbe545432540ed80da19f40ad873b003a2abc2c5813f085e10fc64280ed26c62a8433f853b0e8a230ca7791ac827f2abc8a38aa101db162c2ed8f0d1eee16fc2bc405d83f20172074c2b3024612dc544811d022e053409f814b1e2e20fc036815b0c0a03a40768563180635dc131849081db056c036801d01da01d424e849701d6451c12681690c0220346c786631abd03b60ad8499228e05a4300880d180903a60ad806d03b603a493781a5104620f442385530872476c06080ed027a00ac925950c908f15848a3871d0e421c9429f8169003e400c40680d301aa312437894a90696392241ec01d00ea127424b80eb228e00ac1268169200604f440680d301aa394a074c1db0d2620f493781a5104603a241fd69d12a520f60368c47069630bc2ae86610cc614f4633894f18b5181600e88331e0e10fc2d3871d0e42215c78b824d00da124400f80d301aa204c30286f11e4a3052248cc031aba12443318d8c9037056c18484b690131a240364193832604c2401cd451832050468047fdad8e192a3f7c12326d91fae2aa8f7a848b479c0c18f5a832b09140ca967a877f1aec1df47e98092158a0acc9d102b11f061ed8fdf05e20884a0982ba839f5b640e74245838a09123d5c39f2ba11e9e8ff93608f4718ec7e74773873e4a82005c0ef001506e631b8a44820306e408044b58e8a12d2372cf17138d00263728008822b2ffc08a41138ec2044a3acd4d112ad1d2e08195128ddf570461146ed8c5a520a343c4750d0d18fe53c93688beb23242cac2791e090df61d4837c8b131544218457193fe0be44b94551a52215c42c481d91e2e16540ec8a570aa21adc31692fb285253f451f459594ae15442e4935f0bea16544b945f58d6e5b643168239039e31b22a8c6c9285615422cac30d13fe0be439c86b70c5a1dac1d1831d0ed209e42f48f030c62428c9e98a3f02ea3f1a2c4c571061a4a442c48f170d6e291c52b89ff0bc20bbc31f86128b130c3478b8a4714ae27fc6528a348ae34a4478b8571043a17244ff84552a7626722b8c1d92522087478b8557948e295c4ee92f713fd11361cc838a88634a4451843cf88623c0a1dfd3d10846188c8d54373a236588a13ec6bd27320c2a136d3892ad24e1a11ac53b228e48bc6a881972c1d087e78b9291137107fe11593b283f70c3c1cd8fec839f08d42c44199a5820f8450c4177a0ba0f3a0b3cf17252227aa09dc13b26561bbc8fc88131142059c948859482cf17d409d91f911b611a463e8743224e0cfc1a8885482774a441b983bf02ee059c2b891f90bea204c3a295e5001e07fc46d88a101b203d42da872d0a7630ac8ae9147224e04ec19f821e82ef17d427884f710bd059e2fa83bf0ae259740b38a5111d6279409885a702ee30aa0b3c745077e15c49c785f523f207fc44184f702ce1744b068c69033229544508d230b0212fc34e876321164414395815b089a02640d1cae702f32ee423d8bb082cf0efc44184f703fe17d43bd81810ae24e3cb2e91f90e2e1c84392853b04da05e40cc81cf032e1d8c4508d23001e03642ab80db0d6e1a7c83580990b6a1bb48ce803306da29240fd8167196a024c3cf8fd904fa397a0bcc7250e2e09b429d8721077e220c2fa81812cba15c449685d50d4e12e434e8763073e068c103874b0182147c2ab938f003e46742da8f5301320db49e48a4903f6059c827879f02f23f6413e8c348e9707fc2fa85d510263eea397c2b3024612da2cec0dd23365b2a26fc95d024625e225bcf172d3d0efe30f88ae8633047c6924245832a49e210dcf1700d905a62d581690b4e2a5c10d81e1129207a4506839d03b626d418c87a313d20c3c12290d0863316ac4da8981077e3f7c18c89e8877f16ac4da822104560efc54c44af844208ac6978a98843716ac0b485a70afa086a1aed1551291086e30b8a9682d3086ca0181690afa185c2d5821b02d2169c2be89b91422)))) (q (q (ReplayFast.packedGroup 6 0x1d146be863d10ae1cb41a48deb009a3c5c2eb8589156a1804ada4049809204c41ea82b900ae215c041855a809304c429181d90e5a156422186510092315ca34404980ae04bc32781310e5a076429182690886041c328841b031e0124808823922321d8c30e84f50a521d147a88f170d5a01b41548685043a262c536895717a6286211cc64f0262148c22186510836088478b8239126e25cc1368a288093020c024418f8262015c1ea82b910ae3cb47fb404982620f5415c805710ae3cb47fb8057025e04c439680490c9e041c32888dd04d2076415c901100ca1d14068861d2cf61c1c9cf4083add24d7a040d2410262029cad0407d9e2e01f203fc1cf18e901f6948818f111a020441d807f00fa077c0c64081a5220b744278083031e223403e8081229a23e40ec88e3099221a216ec2dd0f624a44174435b8b4e3c4a174d12d11890b7694882dc81074a4446a808325220ba443a80cd0746063c4468f7911a90ba694882e8869b3a6c6ed83d91d010d0626a9158866b075c3034319877652720c7c0bd031d0ba689d8868831f063c1748755010723140418f0c85d31d5446a418f8eaa21a418c818f29ce20ea16ec31910d1063e434807f00fa0b7442785c5116e063c1748d7885bb0b74041807d099622ac03f80811a1e3fbc43a42dd9f1e21a416e8319a27621d2174c41b010601f404084c911c64e1c22188aa85bb0e541dd85cb05ba20ec0b6952b225e0e3c353877885bb21a403f807d108244142e288b684a71c8429f853b0a7a094ca9e87ab006107be06b95e0818f047c0988643018d06fe8c080bd037e4a4410e8f1703de0ab498741ef98760c6c2898f9703de0ab600e806484df086420941ef84de3c940f780750fd2012418c426f84ea09dc10882192bce486c0ca8d2483df127c2db41bfa5220e748b6821d063607bc61d867b002a24047a481bf04dd07be1ce916d03de4ec418d821d077a0ab4857890104ed0ab61ce916d0d6a226420b818106360f5c15685b1119643a47418cc70faa398c0448064855b1cb415642b9802a547a156c8cb263504861de89ca8197048410f40c98112022c06480cb1e8d0a9649c8a0503ce2982129c02f0d7618ec129424981120922129c28704931ab4a9786b0848f191421840d198be091c06842438c561b6a11dcfdf13cd06fe130824904ba3dcc11d825303f207bc131830d18760fd410c81bf010a00741218eb710a2168c42241bf85d209747929477215e06fa129c23b0492094c13183f484a757d4129851d08c5094e07882e903924384afa423b9e4a09241f7839d223a0f9417584f7054a03c43b7823b2c2e158c12942a58ab60194129c131003a20bc692424987ae09241ce911d01ea0bac27b839507360da410c87c924fe0364043801d088e3a1466587d51ccd09267ff83fc84132c2c3b14195a10625720bbc563009e21ea068cc0702a2353a063ccfd1a26051c67340a589ee3f82031d51720f501661cd87612d160804b3d80a500c616a4922839b0ec25a2c100967b014a018c2d4839701a245440638f9d191241540bb805903b2110c83b40598ec25a2c052817700b204bc408872d089e145c7a381950a5e1aaa0cad39b0d4a1cfc08341778b521162068c7612d160e6c100967b014a018c2d480d103961c1c79190f881a31d84b45872d01f222b2063c39b0ec25a2c100967b014a034403140a585ba11aa031c7612d160e6c10080a50a2e05dc052819507361d84b458c89072e031ca9f934904020764379967b0c3e187491a86ff259a440c0d781c70e42427c15482ad1e2e018c22a825280c701b422d80630d024f8454c40639de63a447648d911dd2336471284e70596018c41a419587361d84b45820103b21aac390861f2205031e0bb80a507361d84b4582010daa145c06340a5814a0e6c3b0968b0402187c30e881329c5031e1cd87612d16080409d8c89072e460c1b78ec10c36440a052c19507361d84b45839702ee59ec100861f246a3e849668603018e0294222821b0c6644fa052c7e9014a4e0a0cac39b0ec25a2c1cb81772cf6197439d90010c5a056c0ca874d0eb106560bb87612d160e6c644967b0cba1bc435782ad01124004316815b0e760e5ca9f8201032a4e0c691841b038a072c28d874d260e4be499f8ed0832b1d84b45839b2cf63e820bbd53b054a09240ca83350406022c3b0968b07363224b3d820906b605da104c39b072e54fc4058411041106567ce80f1127601e20bbc39b0ec25a2c10082490a2e3b7c045834d0c060e5c396827704e20d041a587270d520ae40ca84d70a9e156c0bb81170afa10c42e4912312950d6e3b0968b073632241a68603072e54fc1008237190a3f940e38d22869b1d84b45839b191259ec100871b04123b7c28b834d055228b2124c7612d160e6cb3d8201072e440c20c861b049230ac0b8915a869b1c7c1ad834d069e1244138435b8e3e09bc13b835b09233e740788ca30a9d0cd6152839b0ec25a2c100967b027610643a287612d160e6c6448201072e0cd4353861d06dd106692e8f1e866b1d84b458603073608040458c892cf6124420c83350392348a19ac72d0ef21dec351861b020e1572152c20301161d84b45839b191259ec10083970e3a14ec29e853f082a0a9419a841909232894812441981161e94b61901a866b14ec20a871d0116) (q (ReplayFast.packedGroup 6 0x3ec2ec84e7056a091c04a80b5016e02e4271829100420fcc1f683e71bea134c765852923a2126430685ad0ec63bdc9af926f06861a846e09165072639d41bb800b13be336c04887b703d9008627784eb1d5e03ec2ec84e7056a022c05a84e3157228cc010834904ca232473a93c71dee389c01c8f1706da2fec840435389de13ac00185d909ce0ad4b8483531d710dbe73d847521010d4e12f954d14250ad61dd8ef8848f2f1cb848bba8007139c27584ef0006366c6d097091b25000e27384e3052217640018d751b2a362c24982471ada0ad414884e30bb2362c24984e71aea091c6b68b311b3200741c283810de60d4c1b78c96870b139c14884e31aea17646c582471ada03e40778d49192e052c14a8cef1ace015cb1386088703124c1de852d0a521ae483a83e50cd6436ca1c8385070251221f2cf2b08da4d7c15b43bd81861b9c36c846d0a52368c9fe42b59aae0a641498c971ace41bc1de42479662081c37f80fb07da31aa001c4eb0522000c5978d73056a35ac10383ed0d3a1d8a001ca13016a19743378247006e5c246ae800300e61e547d8895107c9091e12397091aed091e148970919e2597c64c82471ade0a541f2c6a71ad1091e13286a70d3a091a1a6d4cf2339091e1488c8f040e43746498b24812b025427384eb09de0d341238efd1de23d3c27584ef048e3bc475c84e71dfa02d405c84e3052211d42468ee1007601cc3ca8fb107ca040cb2f8ce3042e38ac14c8e9904be2fbc7284217881e022c8ce8fd1113a084c10b8efa87cb091c27784eb1de23c0424684e71dfa103c75c83d709c634f40a58dff01f2071c102851d10424d7c1a5954d003d091e1eb84eb09de02d405c8fd3048e11d424984991d5e3b6401d80730f2a3ec41a3840b1d26097c7258bef04ca389a1e7c4eb09de040c0a58d34848f139c27584ef0bb2091c1ddceb309d22f04880424789d613bc1488f4f0776336c83796c303fa1ad412343bb89de13ac7a78eaf07ae3f4c6fa814b1a6a0d1c1dd840b04ca3a4a1ddc2911c4e0a6414b8e931cea03ec16d83210e020cb4123ced91c4e3bdc32d8246869b02542778da109d613bc6c984e72e12366a04ac4e709d60a442ec83bb012a0d346b78d950d4e35a414a8293193207f46ac434d869a35acb848d6c869b138c14882f9069a362c2498353192e41bc1b78d570526359c1dec6a51aae361432b8d99048f121c123436fa0de361424996551b320ef4236802f243a47d21a9c49305220a6414a8d571ace589c6cc8d850c120ef4b39434d87ca0ad615a86a71ac90ad61488295052632540fe8d54812b0eec27384eb012a0ad41a6835306de39fa1a9c6a7079d0d361eb8fd3069a3a9c5cc849306ca59341a990f4879f0f3c5fe83e5881e0d921e7c08b07ae3f4c14880ef0682418400d8365079e37621b2c49328450ad61488eb10d4e564caab81fd80a60d0204ac3bb09ce138c1f280951d2a07f473b808905ce0ad407c8df707b20d1c76642b5a0c24124a228ecc83fb2ef4148829505263374714808501de595483084dd1d9a0f646fb82b50ec5025605a829103fa3a5c04a906f09aa595474586a71c1a121c72d90fd0f2a42441a58e32812b07f427584e707ea0f5c14885d9197e00d4353869d1cb632c41b28181012a346c0a58dd501f2071c3b88a12812b022c05a81031fa246741088e3321221e7c04a84c314d249bc6154365a022346c80e814b1ba907f627584e707ea1764209840f0d4e022c1eb86a303fa13541b28347199e0f6465680f9038e0814aed94b90b0107f614886a707ae29a420b829308320d1c66783d9195a03e40e381fd235a04f20b1c5bb24de0d1c6508ccf06ee058a20cc08b052203bc1a0965520c2005c70f92731b85105e0458cbb01de0d04830801724e63742209c4eb09ce0fd420786a7016a02dc27182951cf21a8c1fe8a69082212342354411811a32c414a8e6d113a44443ca87b508223464081919c882316ec92d926f1b5d0ff60468cb1052a00d426184d106ca39b488887970f4202540c09315202236bc0c38d1887eb3b9474783f519aa0a543538e7287eb0a441a080530d4e388c1498e7287cb0eec1eb84e709d63f4c1f283f5068e1a8c7468ec307b237b21fac4930cd631ba1f2c3d71fa6139c1fa83e5092659347a783430cda2d3464543e587ae3f4c2758dd31fa60d1c2758de309ce37b4148926f1b4e0d2c3538dc91b9e0a541f28cab0302002a1fac4e707ea0ff41a595a8879f0f641e78ec287fb0d1c249836f28460f647a78ba321dd0fd61fa849323750fd61a384e709d60fd474683d91d850fd61a384eb079e49bc2758db31d0e0d2c71886a71cb2077c1f2c0b706ee1fb481985eb1f5e1f2a1e7c3d905220f3c666834100a61a9c70e82931cd10f3e14a86a71cd10ef688884870f361724407839487770f5c1488206872b1bcc32e866886df124c7a78e81171a44021a4c0211ac239448568e4a82ef5bc43e9863f0cfa01b2075c5b30c7101d60bb85b700ea03aa174c4f52a010b7655f813b154d0ae620d95ac8553047c19e41f783ee2d72136c323089908e636a83ce831f4b8446692de820f045c16c40838d9255e2026c9a7122e02444ae40498572015c024813107aa215c7b540498262193c1ea85590092015c09781050e5a0ae44088107280e10f4327844304d2) (ReplayFast.packedGroup 6 0x1cac3a384650cde4c9435b96d917bd03b6a048f030d9208842fa40c7a86e01b2060d6930eba288a057c00f0ce9025600680951e2e02bc55085c9273a1cf41b58a950e7a282ca6c856914e502be0068f17015e1acc04c40af83b202bc0608a3f13ee404c51b40c183b2030438d873d256257c4ab88a97083609ec53a40c1a52228340ec8a97136a15a453a92992be205a4110872129fe0cf2057c0c125b60764366957d0a42144c28683c103b202bc3a287791f26309c36f81d5018e1d4c54b89811292297c2c5809102d2078465640c78e8a07640768243018e188c1b589b500da27a4ab88dbc818f0f040ec8c271c0a08841b5831b2062031c1fd40ed8d7a4f02060cf8f147d025678b8094816f094c2b04095816e003494880c1012a0c344f44095812a4a441cd80ed2482042a076d291012a28fc52f832506ba0c9419c811706e20e6c076812314e903b60b4856301da40ea085ca75064a3f7c19c92e10442045c16c8948818300349488a3f016e02544e889e9064a0ce4060811d0ac90306a9d8a990182088408786bb0586042c05381e48217030411086bb141a54ec54c89d113d2042c13c810f0586089c1168a5f0f823fbc1d380ff02be079608e894882bf01f404688c10302057c3dc8787083e133a087c2f10dfa19f4087410baa762a6435d969300da19f4983841b021646cc83c410b822e15940938a7502d2158a060cfdf01820a244f440c19fbe12ec4f440b7801a4a4405b8f17147e2834060810b13020be40b9c8c904f23c0c110829a82172834085862d21464d7c89c966482171a944c0827905f21adc18e40c1a52228340608a99096a260436494ad0dc601b2060d291012a042c78b80c113022a641158163a4ae043eb41806c81830304781410b812a042c4e940b7801a025494880b701320c343f289d282171f9404c41099fbe27a2060c2330d6e18b4060935e816f087405b40c1a8e610ec08440b7801a02dc54c88bd24720c1c2ec89450dd6470c54840b7816e00744219677118d02de1b487451ebe02dc4c0920f13d102de34492372cee08841b1922b12fd025694880539e2e26d2006d2911e2e2a92005c00b052e0a645bc400b96aa0a545ab400380e2139c27584e305220254001800b001a1bfc07d8053016e0304753849306ca14a4017801b243a08fc9298272818303ec14882e1040e022cb848fbb101607346ec814b1a3e040cb2f8cc52c7604bc02b8e150d4e0a5c73040b781f60b8410380711d523ac40458fbb081e202c0e68ddd0296270c69082730206597c02b963b025d014e1488369040d00967c990fa801b139c27582910bb2003401297090d4e014c5bf8b8b016e0a4c0fe8b5e80a713ac2ec84e309ce0034012970900a60d0c1a586a70d460d3c085834701161c9c09e926f24e6034c0608173021e1dec271884921f5043e148836900e20e8408783490349043e2aa919d04e1042e1488017021a043c1a08727016f2bdc5bf82951715014e3538e7f052239845fe829303fa3852012c071004a3a9c9298274804b00847468053004a005c07e810d021e042c6df834f17660a4439386a51ce20a5466980ef20de3efc8308ed303023b0c85f8ee90f721e64888405380422ecc1a38ec300a602dc937834324e636fc6f6834b069e39140a587cd1a5a39c435287270baa3d1205cd4a7026102de01083471d862ecc937834324e636fc6f6834b069e39140a587cd1a5a39c42aa943480a700845d9802f0052006c029885706860d3c46140538042006c9398ded029604cc6964021892626fc880400d89ce13ac1fa800d1d2a02d42718291004202240298cdd053238a410980691bee052c69b81031fa101a60e38f1080a70b9c04480ef20de41246fb80531c52052c69b805122b2040c099926d00d2472c4e190930cba393423a820a80a7014c30440218522428c73b82950526337471480532caa1ae4842400d8d3a1a8c35384eb09ce0fd403884e30bb2008405c840f0116003405b40b98d461a9c04580f9038e058c4538a692396365a05bce5b1962564c6ea814b1a32040c1a380571d1200c41088e3324de1f346da4021881e0a440fe81e4801b02dc2ec95930172338401084d109723344888879502c632b40068ca1021607341a38816801b32ec658814b1a320d1c8088ccf030200320b1c08b01f2071caed8a12804332ec6708cb1052229a49378c2b004233449af9111069a1e5468c87b502c502e605a80b70bb20a5473c83fd14d249bc2088c2b00431234710400b8006139c27584ef016a138c14885d9056a091c01080b91d723bc474c81ed0016338c14a82171cf637fc35083ef0ec5002e00596c106a5085e27784eb1de2138c148829502960a6473d8d3d1c56040c10b82131f8d0d4eae1875683db3ae404581ed1bfe03e40e3901d20924bfc09e840f235a52e47a741ed83da040c0a58d3c83db0d2c1a1834f1ca207b43908673239507b60458727118618cc354803306de160205cc0b909de13acb848eaf05223f4c6fa8e93079e022c038834b06860d3c92881ed19b60d260fe827083db13bc275814b053234d471387eb233902e6277970909d60da4757402189de13ac00185d909ce0ad414883531d5e3bc401086f31dee0c6c7e98df5029634d4b2f8cdb04ca0cb47138ed91e2e382a010c00309de13ac1a98eaf1de2))) (q (ReplayFast.packedGroup 6 0x2b44099926f020104ce079826b04be00640508ad10172595c0c78101959a051c5728ad50e2a1c4c394849302022b8200cc0a101e609ac05c825f0e2a1c4c3948019168204cc0c78b1f02922d3c2498101169504ce3af8b01034e05049378b1e803302843af8145029600640d3926f15fd006605080f302a20514071818104d602e4132825f08ea1d7c394872d264e063c5998b210b6600e487e87950f2e1ed43d0815d020a065c3a4813315da2cb400c80930c8a4abc1488c9316622c9430c94b9002656320aecb2301c6060438987190ebe1cb4a5381a9163a00ac07e81b102ba0dc41b3908105be2c94153828e831f1d7c396926f2b4502e63af872d0eba2d4c57381f702962cd440c926f017103ce05080f3031e064e56d8b450ebe1cb43ae819b0296073410480b9820602e20c7c729173a1c543898261000e12545cb81018cc619dc10d40f38e522e74050810101ee03cc13080071e2e01b413681aa8203028407b81a10e2a1c4c13094e92df503de5a2875f0eba2b6c0cd814b206e0822050c0f70142063c0d5810108ce13dc9e1410181ee0284394818f173a3c5c0d580d708ea01b4136800704c22b6c857872b0ebe1ca4396875d003e2a241048f9b032657740988af516722ca40c093bf02921e543da91e1020109b63318661172e14045cf41ab81b2409c0d5418f8e261c640e481c706c1028607b87150e261c643ae825f07e6063c13681f12b1e447c05089a084db03dc38987191fb64bfc1a481c906cd063e1f980f70e261c6481490bd06cd0286286889f064201eca90916b014103563af875d15ce2d4c5e2814b028a20641968b34818b035406280d70e2a1d74007818e846f08acb5a419b83362ca20fbc14504d62b9a058c1f7090e02c20fbc80315be052c58741a18e2a1c4c06b81a0839f1ca4396822315fd06ae389871905be0d7a0cdcadb028a2d120c7cfbb0d5505fe56a8ae10cca2ba2058cacd03362b42050c3130d761c648a287150e261cb438b80a1264e06ac0c780b104be095406a8c6906c240040bf89350981063e38c87130ebe1cb41b38103031e529a0d5c7130e3207c4058903706cd02c6389871904be40dc1b040a186261aec06487152b1e1cac3af87290e5a02844d080b100f60a9c0d5818f04be08243978b9c831f1c4c38c968c81631c4c44f40a186261aec38a958f0e321d7c0d681a7054e2fe403d409f87521f0204cd2911e2e269404f80a113fe228c0588937039e02640c7839f0d760c444ee84550f81063e04f80a10b92073c21889730ae208ac0c741cf816224dc39581cf073e4aa20e7c9730142027c2e48571019e063e04f85c9016224dc05089ff1fbe469414d89dd074609e41368336816357344ee80b112e627444ee8551086202c44b9832b014227fc451818f1dbe3e1c51a8221046e215ca7640b1814227fc04f85c903fe10c478180a113fe027c2e481ff0442162404f80a10b9227fca078a4705f204ec9b78a3f0bb214dc19e885d0b8502860508973134a0c344ee821d039d028605081fb13b902864d280a1126e047449440a181420c344ee40a1934a028410e81cf12e502864d28325073a228c18783391fbe045c11082d9186641e4514808d01420a1c78184cf08363b3c473409f816246044d2809f03b210c40fb897304560d64399893686b302c41cc835917aa28d21acc09f03b210c44d281f712e608ac4cf833c83ef027c0ec89a501620e5c6388a350a2e239c3f7409f93fe291c0fb8937013e1b0405883178656344204fc09f04e6026204fc9ff148e07dc49b809f147e295c2ee828183ce184a0fbc09f147e291c4d280b106560e640fb89732d7a295c18585dd086208ac19b870f0e12170c9ea93f683ef02c4451809a816302c44b989dd03ee0764aaa8a4713fe0a0449b81e72ae608e452b4281861607de4d280b112e61b044ee809f0132295c0fb89371eb65a2c2ff41f793ba36c451f40b193ba0a4405889a5039f483c21840b18c7a0c5a04fc9a5039e25cc0588359086208ac1d8816d013e1d44473844b0b1a07dc14043b1839e25cc1ac84310456224a058c0b106b318f40e7831784e61622058c937039e25cc21893a7016228d20e7c9a5039e0c2c18b41cf839e2774192835926ea3c0a1acc1cf126e2774192809925c2295c51a933b18e627fa18bc39f0132295c0e789dd064a228c7ef8221062641e413c954500ca27fa0e7c39707621b0414481cf13fe0c5c1ac9376839f0ec40e784310f6224dc0c78a35232a14ec3de43b1876208e404c43b18f4e145c04f855685fb038414c82fc87371b2485343858112022c86d438198ee08fa1b7c3312e290daea618dee83cb1cac35b9254804f18a431387c703c9005601380151a610d96b1a936680ff056403f42398daa09cc489823880c70adc03143638da2087a1a9c1690b650d3e4f6822b13210d269329048868731746c781451be109eeb62969504f50d063a283d30f5e1dea18ec22126190b86948821a856b0e6472e42a99e2e4a44503427bad8a036436f870305be1de2139c1d92771091e1918392847708ec4d78221055108ee11089af285a08ea121c72b1b5101f603e8780846701f43e8421780fa1e12109c07d1e8102ee03e80ba83db01f440a41e580fa1e320f0c07d0f59057e03e8f9e821f140c3ba83b0821718ac9bf942b0c56) (q (ReplayFast.packedGroup 6 0x2ccc0498afb00be03ce0a28b4e804b00ec23a872b0e52007c32e800f171e096c0128b728103031400e802100321cac38c875f0e521cb42be84a109e6020456f80f31596152400f8223028605344658591159a2b4493783470a22147c0fc8a8715ba0e34234955f2bed03ce007872b0e261c643af872d0eba096c8ce834d0262040c0828acd0ee6051c568819d057e28ec1b34081801e1cac39681490102096c8ce834d02060a445938b23059203ca040c151029e052423a872b0e261ca43968717161e2bfc580803b068e3c5c465944f24de18742e980810ef62c5c33e933e8267003c0a78b0881e703cc3f18799222203f60a48b2c81e7039400e87130e320bfc37a83670292054459b8fd7163d0316010875f0e5a1d74062849315ce2f140798819233a040c07dc149166903ce01080c509262f140a78ae6818b008423a80190ebe1d745738bb1177200ec20080c51032050459a825b001e2e4c0728bb916ea0b5c5e580f321022e0a079c06902962d4a062c00f17260394395872d04b60d340988b75233a0a440c085e301fa1e5c3c187a11706024c1558afc81631c5438994888103003c584834b004a2c12010c099031e006404c808115ce06ac0d087290e5a008459a85b90c3e05145a94081818a13cc00c8099090e120c572802101321cac3af87290e5a16e430f80b1233a0d340988081020a1dcc29440c580320264394872d15be06ac5d68021165a16e40a2861f16910286395872d08121344229401980322b6c5ca805b173a00cc5cb848101321264050865d151216145cd40a1972a016c0198b97001e2e14072872b0ebe1cb43ae80a12a2e10245cc82cf264e0822050c00f170a03945ca84d102f247a45cc40338e561cb4246906c804b0b24b7c85e280330064007872b0ebe1d745c28adb173e0b3401d8275173a084437a9111090e58243ca809905221fecaf3920904122e5c249814f17350066007827500321cac38a875d042200948fa82ab0d62106cb6187570942187c05040258422006420d800f0e561d7c394872d0eba0094062823f0d4e579c0198b8515b62bd45bd820900e20a542ce81811e2e18d2062c00f0ebe1d7435382be804b106c3ae84e10e561ca412a8b9d15ea2e6426289e08033003c395875f0e521d7413a866f0422006457a8b8515b62e74888815b15121e5c24987a11736152410495e7052241ac88686a717310066108872b23ea03bc04282eb0cde4e6c38a875d05561ac488f8756801f0064394872d01e6009404c80fb018a003c280908f037a2b7a062c0c501f6003c00c872b0e2a1c4c39486770dfe056a062c0f3018903ee0798132801f03cc00780c584c2097c56d400f81f60064b2680fb001e006404c872b0e5203140ad8b71062601b43468984818b031478b80fb01e60064394806d2c9a05fa07dc1a9278503ce00c87150e2603ecb2680f329aa006404c81cd090a0572079c0190132073424380fb0eba3d3c0c990952426424c01687170362577c07984f3060a1c64153893f02fa0abc0cb872d003604d41ff964d0cba1d7c3378b7510322cfc9998b82839b03ec00c875d1e9e064c84a9213212600b438b81b12bbe03cc27983050e320a9c49f817d055e065c396801b026a0ffcb26865d039a2df45878b3b0cde03fc1078b6e836303ec00c875d0326425404681b0839b03ec0d4c0190eba3d3c59e41938e561cb400c844b035105e65ca84db15e9057600c87292bad03ee00c80990e521cb407d8bb908fe057207dc72d003202643948489090216d45da407180e203ec0bc400f8032026439587150e261cb4148800f056e099c9e78259284a11bc0c7400f8522003c01281932c4e06c456f801901321ca43968ae7037b120c2da8ae48363064cb1381a883571224b5f41a980320264394872d24f616d40d0cbad0337121c5e24197807600e45ae4193804a006404c80f781ee41bc0c7c1a301f703ec5ed8ae081f711e42408ade81ef2bf457b848115910096130826b004a1c4c38a867700321cac39481931739009607d80192069003e07b808d052200940cb801901321cac38a87130e521cb40c7800f1756121c2418ae1176a09842d7867702b6145c3434197804a02345dc818f85b603cc00c875d212a3d3c40e964d269258920aec5b51789009600c809908ae0094240847b001e2ec2012c02502672b9c062c26b1739009600c809908fa11e422b808d0e561c54389875f0e521cb407d800f15be2d745d682610b5e575430f867716de2c3c0d68b490cc606243c9400f81f60b6c07980190e561c5438987190ebe1cb43ae844b190e1344ac686ab018a003c37f82071f4a0edc0f98e0707ee097c01240f7811a006404c872b0e2a1c4c394872d0eba03dc225909502660574240818f04c219dc0c9c15b1e2e01b437f8b70831f2b5c14b8ad281ef023400c80990eba03dc0c79095026611e40ae418f8032040639587290e5a04020aecb67052e2e0a099cb5f052e2dfa080cf1711cd03de5ae829716f903ce3ae80890e2a038e04586b08033038c00c801d1739038e00c8089003a021423a825f04d62dd45738b83037a2bf205ccfdf02cd02860c980f6803311d4394872d014203cc12f826504d60064098822316062c145808acb0072038c0a28073039e1e541a38fb118622c3200cc0a101e609ac05c825f0032) (ReplayFast.packedGroup 6 0x3141288475003a003c39587290e5a130c28884db184603540d7809717162d5c01c91172de219f431f409781aa025c5af8aef09ca00d410992bd059a0b2c32e856716d22d6c84c8b64812f00e42f187950f2e20143d0809715ee139420284aa80ab02c403884750032003c02a84c309a2136c5b08b8d01c22be202ac0b100320084038848d018a094423a80e3003a003c395872d028203bcb5d926700aa2ecc5b08b8d08a600e42f183ff0f2a1fec0f58bc109ee14ac4d0815116990506395872d209a02c400c8071091a03141288475001e1d7c394875d058605049688f17028a05745ab8af31612323402682370c69057600c8f170eba003c3af82c30e521cb42de802100323c5c062807108ea038c0078277029e0d2cb59414f8e561c4c394872d03820a6431a932f24fa2c1a0a2c75d001e1d7c16187290e5a2d845c68af916260a6431a414181aa003c0c080a116c22e3457c90fd1ffa413a050c72b0ebe1cb420480a1256a0502058c019018a0944395875f0e5a02c4571840924ce134405092b5028a0506a468e6f035902c60a08021001e2b6403880e3091a02c400e814f01de5aec837852b01b20604148860d13422b443108fad03ae2b720a7c01915a6003c56c875f0e521cb43ae82c315920a64a96414595a6003c56c8ac905321d743af82c30e561cb4826872925a23c5c31a8aca828301c42468ae1080a139400c8ad3001e2b6426184db159220b404b41358906121c572407180421cac394807102b5038e07189be81ef2b4c3228ade81c703dc07180c504aa03e2005c00f00162bcc577829315e103e61758019001e1c4c9cd8277068a1dea07bc0e309260314010801d0032003c39587150e261d7c394872d0eba19c43bb867f04ee094407b82c3216e1cbc1a58b1b0262160c2d9819d258503de00c80210926031438987150ce2094400787290e56038c3bb867f003a1c643af872d0eba1ab43558219216e1cbc1c68b1b1cde4c9c09885b3002652e2071c6190e521cb42d940c580320312010c0190042003c85b40b18e2a1d7427884f70d55029630c85ae80430084038c019001e0954138403388ea003c039815101aa2d0c0a7805f161100962798099211e06aa010c019001e00cc0128ae717262d9c5d48bc901ca0b2c01c81c300e2144404c8021178a02c40d58f2b17710086288861f2c9a2d4c573801916ce00e40104071803200945738b6700722ea40078b930ebe029430f83f916a60f6407180219772008403840e38e5a0aa43958f2b09262ec404c84211402280a052c03300321c4c3bd8bc91752070c5738b670072003c5c982cb01ca2f140588bb91e5606ac07c80a503822e0a058c47f09d6084a012c71300661dec00c80250a4a46fc23a939b01f1009638980330ef60064007875f0eba02c41618757004902c6261871300661dec00c875f0eba02c407184b11fc203dc23a80f9801e2b9c5c98b6717522f245e580e500720b2c0e184ef042503de0198019001e14b406d80ef15ce2e4c5b38ba917922bf45e5806100720b2c0e182992565038e058871300661dec38a875d20024ff426880e3013249a40d140e38e2a1c4c019877b01621d74800875709860064007847515ce2e4c5b38afd01c356ac04b40d5801e039406e8af2818b003c13840b1898600cc00c800f09c613cc282809901ee2b9c5c98b6717522f2401a80e10532018416581c3201500ce38a875d00660224071403389ea176400c800f0066011c5d88ae717262d9c5d480e5059602c407c8f330c3a14ac23a84c300e61e543cb8799100a1e843e1809715fa1d5c5df8403085203142498bb9080e4aec0dd8f76818b1d7c3ae8bc50a92017c40c40b1801e2e4c573801916ce03945d48033008e2d4c03880c50f361f9c0588270818b01cc23a90a48163003c5c98ba907b20b2c38c875f1c9e1efc17e8b8305222bf4171821901de0ba41c64071836a003c5c982cb01ca2ee4038807304261e6c27684e50fce2f2c5df8e4f0d4e2e0a02dcb6315ca2e945da8b4f01ca0b2c0da807304261e6c27684e50fce2f1c5de8e4f0d4e2e02023c19715be011c56940339e5600640078ae717262d9c5d48bb901ca00e40108f331332187423a91bf00e6130c26d879715fa1e8404b402195ce00e40078b9305961cac3af872d0eba2d4c0da802109ca2efc933840909a22bf495a824b10310086573800f172603940624019801e1cac38a87130e521d7400c802100b600cc050825b0cee3c5c036808109ee0b5484286b120020a4414180b117722efc5738b9316ea019c27280e5059203543bd8ba913322d4c0da83d902bd035600c802104b61c4c38a805b006619dc78b872900da020439582d501421d7484286b101622b9c1558afd006a2dd40078b93059203945dc8bbf09ca42647eb8bc916a606dc062c21308fe0352058c41b15121cac39487ef056502065b89574804b1c543ae94fb0d55008600c87150e260084a448019018a008405887290e5a096c78b806d010246740988103004902c639587290162007a049c66300d9020658886631609009678b801d0e561c5438987190e521cb412d919d069a19dc1b381050ee601b45b884f721120bb41e980d88043020406280210032003c395872d09262b945c78bad01ca00ec88887970f42009458a919d069a04c408182910302))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c56b40338032009428e8521000613d401986f3001e1c4c38c87290e5a1d7438b82510e06018c01b860703aa3f940cf805b2062519c93386a7171e2d8c06a8fc3170100de39680030032009428e85210eba1c4c394871704f607540e5805b206201a2019c00f000613fc01280190e261c643ae87030a3a148401b806306ce00cc573801d000613fc00c8025001e1d74290851d0e06018c01b96270e561c4c38c875f0e520bac4cc8ad107f225dc7f28f1701ee2852019c025006e124c246806101fa00dc0128493091a0184007803302922c9a019c03b000613fc00c80250a421474007875d0e06018c23a80e5006601ca031c77505da0cd2019c79b0fce039401b802509261234030806300660b2c0a48b2a8067006437982ff0032003c3ae80250e060bac290800309fe0a4403880d914c6021400e803304b6486a038c00300321c643af8e0704dd018e389871906cd018600c800f0eba1c0c012852100061bcc5d68b8f178a4444072801d0f3625ac3f38ba5059620941808b4f07ae437a01bc00303aa009400c87130eba1c5c290851d04f643da012c02500e2018c00c851700c1009601b802500c501c6b54803680c700dc2be809900c62b7c09a8ae680c700dc00c872b0e521cb42258517119500de01b806315c900de001803700e2018c84d8bac80e3026400c81010a2e303c0cd4037806e018604c872b0e5a112c0308d8680c71cb4030c0030e52029201bc0030e521cb401b80a5176900de00c85170e5a02642408bd71789000e00c872b0e521cb404b8003013200dc0308d870896145c4658bb50902552a030c0370006026404b96270356068201bc9bf00070064394872d2062006402d80630006006428984750142025c030800f0e561cb45e18b8f174a2ed407282cb038613ac0f6879509422f14826821500e62dcc01b85732b3e0d2c57f40638e5a006428e87290b3200642868521012e003c3ae801d0e06418413f807100d1000e04b80190006018c0558bc5179215ac59a40ab801e1d74381850d0a42007413f805b00d303cc59940638032018c02d8ba480c70064246806300b62eb2031c0970006018c07d8bc480c700640018069001e018c593856b171d018e04b803b003201a40e187130ef61c5c289851d08ea1bcc395872d01ca0b2c888900d04261e6c14884e7101e0e540318a1316c2174432282c680d3016c5e140038032003c246851d0a42028404b86f3068e000c5c88baf17922e9c07282cb22221e6c3f38301104a0f5cb0c8b508007006437980970a421474007875d0e0602c4246850d0e261dec0018ba1170e2d1c5d480e52222071c79c801d0f3608140fa87e707ae0b14180400380321bcc04b85210a3a003c3ae8703016204e423a81c3018a00ec0348b8f01ca0b2cb048003042501a600c800f0eba1c0c28e8521012e1bcc3af872d01562d4c5c981c71e7201a4102953117060f5c3488d2916e902ae04b803b0032003c3ae87030a2614742908475003a03845a180690d2204cc5bc8b6b0156035484040e18076070c37980e505964444109879b101e0e5439587290e5a0c0c3e985e529661a62062c48d001e5ae45c48b49003a071c0348691040a2df45b783d71a5102c624680b102a22eb2058c00f02a22e3c5e2801d222241843cd961d1749028600c805b00321ca439690311735025e00c87290e5a01c48188ae480e3006402dc7290e5a232c28e927a808f298c15d40358e5a1cac225875d006900e63968130806b484c84a4033801e2e4c5b382931705008678b932e8033003c39587290e5a006401080e300e200d40198ad915ca03dc138803920fa2ba437a8a85157500e600c800f004201c4071803500662b9456c80f704e2007439587290e5a3c5c55d86f515d20bac07c939b19ea05da019c0e3004201c401a8019008e003c01c8b8f16ae2e2432280330f36203c0a084750cba016a01cc019001e09c412a803880b7164434a40558cfa202201cc021028201c423a8019006a00840718b63175a191401c8bbd00b61bd45e386a700a9016e39587291e2e2aea01cc01901c62d8c0108035175a19140388475008e039403987970f861284279800f09464abc2018afb085610b407784c30a5600e413882e300ab07045c04039803a1cac38987290e2e00e45e185d1132e3c5c99f403993322d3c299814b0a9900d6038847501c6008400e8019001e12340628251006a2d8c5728b8f176a00e42f187950ff6025c5de8405257a01540f5865d13322f1c84c805a812f003c5c78b630e561d7c396875d0812499c26880a1256a0b0c57d8f17029d0156038847501c600d4572800f171e00645b180390bc61e543fd848d176a03140108405257a07ac32e80f9178d00d6038848d01c2003c3af875d003200d483782bb004201c424680e32d7603bc395872d012e413402a80b1018a094400e87150e261ca40ae8039028a057c0bc8b7702a22d2c82480690a1619c40bb417989ea0ba43ec852a82bf1cb4acf415d891a1cb45af8145006e567c5814035812e01540588019004201c424680e102ba2d7c5778035028905763ae800f0ebe0b0c395872d209a11d439480390bc61e5c3d0814515ee0a64827818125a23c5c31a8b10828b4af432e81418b0a2a22070c019018a003c5c5856d2a162c9a04bc055016200640108071091a) (q (ReplayFast.packedGroup 6 0x3401c8aa0801b00344da89e9005a00fc54c804f1302014c110816280a7041c7ad404f812a00fc54c868b143e26d201fc03f005a54ec20e85f113023c3c506403f936a29d4091809508ea11cc94e4039800600344da802d29ba29344f48981064a09cc1e1403780063e8c0164033884a0262016cf17252200cc01b80990a2200b2019c9b5006e02540198a0d129204740ef957313d2225c02d818b074620dc4c0403780064a4401c804f023a00dc01f8a9900a6017c03093f51eb627a2030caa10d163d6c37e89e905e2243202fd291006e00fc54c8039009e04749cb898080b7491c52f40538072013c08e92e2807f00e4027811d25c6000c0199291006e00e450681df009e047401f930d14be3d6c4f48191012226043629304809f4a4401b89b4807f4a4402980390fe64a4423a8f1708e64a7453a4039a522252401bc7350b4900b69488033005a3c5c506402d805a3c5c54b402d805a3c5c4a481e7006e08e40068039281629d201cc02d006e08e478b8697013200344a481e7286100de78b8a99006e27a4016803913021ad418b8948807300b478b89b51292287c26c8ab5050100de0298fdf005a3c5c4a48037153208ac4c0933b0d82231c0068095259601b48e98a5f0daa149a01bc02d25ee08e4006402d805a4a4478b8aa0805b00dc0168039006602549a78920807300cc0168037280a2482016c02d006e00e448d92f7005a00dc01c8095252225242cf868e807300e401f80948073079c948957322ee27a201bc02d043e250c08e80ca805b3c5c0169291129100b60018039006e00340198f170656013c02f8a0d1102259402d83a307923e242208f15002e00b451c92e71411017e78b8039009e0cac0308a9712f61d0402f80030072018478b8037009e25ec45d800d06560e8c1e48f8908823c5400b802d14724b9c54940619e2e00dc01c804f065601840318c0100fd016e1959275262a1d0402d4063a5222602030c1e7001a01844c0897d0e820f741d1836d097a46844bf82410e6e19f4aa4406186560a2435d937c80bf49d498a805b86da0d82027c03325222834a078a96807300cc5058a95128e079c78b8aa1006e201c01c80478c2a026201cc9b3128e0474019820114162a540f388070c0234242c581310b5637ea01bcf17006e4a4455040379e2e00dc9488a96806f3c5c01b83cb0072011c0f389491212525c7b840479882184ca43898080731d9404a839722e200e401fc1e70b0e185a01cc36d129100de0199291141900ce3aa8f17136a00cc4f4832506b900ce0fd801980322a848c089e90066260401ad20f136900664c089b5003200ce10e8a98804b0da40858e6a803308ac92b8fdf00da275c4f4400f936a287c4c0400b84860002003c58b155d000e00c8003000e12549e1800f0eba1c0c00587290e5a513c78c808104c62e7c5c286f51739006600380030e561cb400c8025009e112c5f48450804b009400380030e561c543898729006a00cc0ad4035804a000c04c800b000e1c543898bb108ee2ee4b26803384c619ca012c099001600945cb847d1739009604c800b006a2e542418b9c8033001c01b400b8006002c24f89be8017000c07a800b092a40d2005cbc5000e2f1c5da93c30cbe0b82003c003000e09a40198003093e00cc0018495001600e401280331e2e000c007872b0ebe1ca4396875d023e232c0a68585135e2a1c03b8b6700322d4c11581f1008e137a01ccbc5004b3c5c0038003004a00fc1318038807f009400380030e2a1c4c5f8800b0e561ca402d801e804b00cc24a8002801700cc78b80070006002c1318025092a00e65b98bc50e2a1c4c3948bb50cee024a012c003093e00ca005c003001e1d7c394872d0eba0094161803902620fac465952d03e23c4400540398eba003c3af802505861ca439680392a5900963948f170e561cb4031806100d20094581864519510096001857d00661ca4396813100be00fc0128621119501a6001857d00661d7c396875d1032017c01f8b53028e2cd2031cf2500050186001857d00661cb4587805f007e2d240a38b2c8073003c5818b0905320002019c0611e2e001c001800f0ebe1ca4396826924d6164c08f803904c6435401940619e2e001c001800f0ebe1ca4396875d01e209a47ce807908c649ac02782c30066137c08f800b0f1e0b9c0e28ec480671d74007875f05861cac394881916062c2458780010c8a0a644c34025800e000c3898719078e3fc200ccbc9178a159c5dc40078e521cb400385b32d522e6a003c0030e2a1c4c3948019093e12545ce8b9b172e009400386770cc65a8c0364025800600645ce849b172a127c5cd872b0e521cb412e8b590c8a164454391131381006600180191e4a2e5200cc72900321cac5ce815b000603d404c800f08f22e5c337951c80331cac394872d0a3a145c04c844b172a3c5c9ef400380320094389803300061c64290851d27de0184031877906821b7a031c71900c20064012851d000600cc38987af21ed01860018019004a1474007875d021e1c0a01bc00f2d5900ce012800300321474030957b004a0064290800f0eba018c01987db0e0500ce0318033159e003c56c801900061c4c38c875d03ae07540e58add15a20d8412d87030d4e00dc569406380c20064012851d000613d438b819e80c300943598018806f) (ReplayFast.packedGroup 6 0x33607a8a15154e03347f340fd8006254a07dc02b113503e6363805681ef03d450a81e901ee55cc55f40f7942a07a43a283dd0746038c9028aba81eb239403240f391ca0c1a066caa70eca0f5c1d192f906560334afe80f1801a05547fd40ef8a7603bc2be860f0bb2457425184c7083603942b040ef8a761574072c11701b9038e1d18987142a525c3bc40e19eb627b206ecf5b1381035e1ce808081ab176c2c58f7d0f220e7450a40c78fc2528400640c58d6a01ca05bcf17151902d67ef8f5b0442041a058c13b0019000e00181608157000c51c406f800601ba054c0032a6d029600190748147000c8c840a18006044a04ec0030ae9026e0018f1c812f000c1c4409580062f42049c00312650216001970c8103000c424407f80063f1203dc003275101e60018c6080ef000c9fa40758006497a039c00324a901c6001930480d7000c7ab4069800643b202bc0030ec5014e001872680a3087c48b95f3132101164e4832513e501060018fa2807753c410f40119e2e1444020849304060104249849f0a2610e435c95c1002201942cd91a30a0a145402788790076158439080511d9e093476f944704e205a484295c503fa0114516405188721584390849f0a26166c04e80a300d605a4029804581a64bfc685403b822e04ac09688b52b6e00341268edf288e00ea020c4390022166c8d186b92b820194282855b0d262f8449385310e4201a408b824d1dbe144ca2380410682003455a8bcf20010106126800d0372125401dc07104e1004621c85110b3600ec8d186b9008201cc02b806d0872570403293cb0402004455a83530872015c301804520f500ee02b8603087200ec83d91a306a6180201dc439093e0112008c4390022011424b82631be238043318dcc802310e46f48547098611d460f803b002201443f48a6509260d0c20088850fea201422f84ab09aa37e2008cde90076130c2708caf14264efc0088df080af000c03983d50c0610e435c95c100ca468c23a865d0c661d1cb418255224a5a1c2888601156a015c02893cb0402307c6e68dc5195e037410540738872158c24991a30d7201d421c85610a7e570403283092796080400680731836340c2848363027a07549bc40758872127c2b14073a34610e42b186b92b82019418493cb040215f4006854708ea01cc988836280e7340420084c317c600ec44287f50ff220143ce93bf00e6000405a84ab09aa3412020c00d08721ae4ae080652346010418485612796080438e853f19fe46141b18075253604f40ea85db1bbd01068d184390d725704032860300f2169c9e5820100820144642812f0206124c6ec849f1a8615cc94b86010f52075c3a28360808310e46eb8547098611d4653849f0926010460b80771bb101e600186030872156c02281b304aa41ea03bc0a9110901c6110833d043e26542ed8f8280d3145435c8721087201a437780d704a233b4515959080d340dc09e853f0ac1018e408959480c34254279943e80bf3fd4149954480b7035c5fa40539ec601ea01fc685013100de2d08098805b0ea432a400da522003200cc2550e8e543a007d02d06b5003678b800f1532006401f8aa1001a297c0168037084e467c53a4037806e088400c803f15421b04016839f06260b0c046800d099e297a01fc03700a602540078a99136a08840168019073e231c379803f141a016c02f8339022e0184914806d095a0c4413c954513d1018600c800f1532003452f88c7005a106c21380b714e9017e01b803f141a088400c89b50646017a02dc03700a6003c54c803f141a26d404c8221005a0064463864500aa53ac3f78a7520a6016c02fc3251f0e27a202dc03700a602540078a990c8a26d404c80550fde29d439c82550c820ce4388805b022e14c4a1086c9257e157202dc03700a602543b28099136a0ce43f787110ed2045c53a853110662ad201fc0190d7600fa029c053001e2a64550868b001a297c1df801880a7003452f800f1532108c110802d00320e7c3608313058602342674037936a3f7c4f48019118e00b418889b51fbe27a400c802d118e026a00cc9b5001e2a644c0822b006e2a5c0298019141a3f7c4f496bd156a3e0a029c9b5001e2a644c0822b001a297c5508053012a108c9a64053806e2a844da800f15322604115925700da0cdc38495790d920b4a01bc981006e27a44da800f078900de01b8a751302003c54c800d14be109c4da803984561ff201bc003005a00dc2c68aa0806f26d40078a99130208ac0068a5f006e026419e8337022e1c34a5e8f06806f108c9ff40358846147404c400f936a003c3f289e8801f0794016400d805a003c550800d203e2a62006c003001e2a8435f802d1e3a00dc4f4800d141a0ea4016803513021f3c4da4035806e00d44f4400f801e2a64abb8038809f0e64195911b071657f4145816501b100e60078a9921ae003c54c844314ea106c7b48098801f003c3458099136a00e44c084af006e042201fc0031e3a00b201cc00f136a0154016839f014e1b1c01c82bf05820bc41878265044228347ef83db283627a201cc00f0d16026402a800d0de61d940168009050655e435395df091a1d1c12a90fa801f0034016803f001e1b1c98e82210dee00e4141896d022e48ec4da403f801a3c8c37b86cf0d92001403640398d921b2c063400d806e))) (q (ReplayFast.packedGroup 6 0x1de035811300ee065c054819b0bb20a0410f9707016105ee07b804a80a354ec009403d812605ec089821f033600f42ec93030096004401b403d807a05ec0898051001a14c407b81930096572a028c07700a105ee0358077032e044c0f680b10a6e44842ec874510260f4201ec4c300d601dc049803d043e02c4409817a807b01dc0cb806b12561b940898155052207ac0cd92c703ce44a401e827727ce03741d382fb2016177c309409989160262184c47f01310c162408098860711f404c430188f2026217fc48301310bf6244809885db163c04c42eb88b60262174c68b01310b8e2dd860a85c316ec2a2417b8b7605ea006c5d300190b7e2ea800c85bb175c00642db8972003216bc4bf001905c60b8800c85ab17cc006417582ea00320b6c16d001909be2a0800c847b150c006423ba192492202cc0590131037e06f906880b71ae402d421398020dca0f7d291047505be600816e822b1ae40f7408981120452050c017014105666f2837a80ef01ac03b88890d760e5c11e821b12561b940099307220a084a03bc1ed00d624ac3728889043605641e69345002501ae13786e500ee09bc3729555033605040cb83a900d61b24360805705a70f6c178911c859f4864089426f84de020c035c071032e1aec0a0806b059d09be0a0953b04de004a167c19b07523e9a166c1410326503410f42cb8b1645e2164c21f032e050497b819a858f18ac3a380f483a3087c2f086e5043e4a9410d86330eca0b1c006853b03a10b1e00882ca846b0b1c372821f0592003411a804b03263d9c20d83b52d2e0acc390959b0ded0b2610f82c90597354c04c42c98022087c0258fc0858f0a44a2c42bf857e00342ee85970c1d0afe15f93bb04350afe15f965a846b17f411a821b0836110c9838012858b507410d42bf8d92442a15dc6e306310ade0088099083a1a2c00940718d7601c2157c0550df90aae0d881ab035206bc1308730854f08ac37c86c90b2a50da152c3a3250d0a6e887821a8533027c09a4297833a079c0bc4295836241944ba429388460262147c01302d2051490781ec8517444c0c7428983fa31c2141c1b1045625d213fc337028109ee15882a91eea043a13bc3dd033506ce0d981b1298a06aa13ac5e10c2505ae0b5800c84e7058c0d7819b036e06f42f08f5b022e0462137c21b00aa45f2136ca1f002509ae0f3873084d33c5cb5540139e2e004a028cf1700a1011678b8044800f3c5c003423b9e2e08ea133cf17069d099678b8362809b3c5c02642639e2e55920cacf170329098678b82a484bf3c5c26f425d9e2e4f2a0cccf170331096e78b85bc84b33c5c1c342539e2e1732128cf170b9d092e78b868284933c5cb1442439e2e57da120cf172a2908e678b9082846f3c5c64e42199e2e27ea10acf1725d1084e78b96cc84233c5ca59420f9e2e2aa2105cf172e21082678b8758840f3c5c97242059e2e4b020fecf170ac907de78b87b283eb3c5c4ad41f39e2e557a0f8cf171e9507b678b886a83d73c5c43241d79e2e212a0e7cf1711a1073678b88b883973c5c47d41c79e2e23d20e2cf17111d070678b88fc837b3c5c4e641b79e2e28420dacf17143106ce78b8a5c83633c5c4d341af9e2e28120d6cf1714d906ae78b8a6083533c5c49c41a39e2e25320d0cf1712ad067678b890e83373c5c4ca41979e2e26420c9cf17135d063e78b897882ff3c5c4c5417d9e2e260a0bccf1712cd05de78b898c82d33c5c42841659e2e2aba0b1cf171435058678b8ac682bf3c5c537415d9e2e27ca0a8cf171565053e78b8a8e829b3c5c4f1414b9e2e25820a4cf1713e1051e78b89e6828b3c5c43b41419e2e272209dcf17124904d678b891c82673c5c4ac411f9e2e2572089cf17122d043e78b894082173c5c45941098d020262083c0910132108c26740f187325064a5080f082071b0c21a838282032fe41c940fda35a003207bc53b001903d6195805280f7014cb7a83af082a0e5c1d7828900f5034e31983850186034c14195da81e714ec29e87210d76092412940efa28e0032073c3e300a503962378f4f2691038e2e8800c81c330ac00640dd85ea353206ac2cd03c101b61e5869f24b1004e39189c100da254c009898700bb077c370401381aa004c55f84f900ba52aa036c01300ba2afc99f87390eda004c02e80d50732003455f83a301022aec00c87f700d90356009805d001a0f5c9f040139382004c4a9811d01c2004c4e08953023a037450a81df01cd004e00980c713d9004e0c080fd00262aec3a280dd142a261c17c80e307b5004e00988e522fd004e009800d154e039406a40dd81ba03cc4a940dd9382047406e8a2f13d90336a17809880bb004c4a981df13820334009895300ba039e1ee83a3031606440aa831524ee261a02ec01300b903364f6801312a657344e04013819a039c0099153157d033607a8a670bb2004c06689ed157e04ec16e80ef0c7e183a07ac0f5002603344f680b5138103d600980cd13da03dc16e40e78746270400980cd13da03d450a832507b63f7c1ee81db06f24344149839f130d0336a508abe80271ce406680e713da27f41cc816d11ca1db42ec91c122ea1c941c682e52556268400940e78e7203d450a83a90eda17bc2f680f5142a0ea439c89c111be0f741ed876b01ce0b3405d8fb723ce27042dd8de71eb5) (q (ReplayFast.packedGroup 6 0x241c2a541d382aa2f920dcc6c90d96128c14d417581da004a0b7c26f05ae0b720acc179036a57e40cd413d8732512c0b680f705ba0dbc34d82d71b1104be19f9526821b05b416f40498c66059402484a30d56554c364910b02c10426019801281f704c42da927b1a4103c61868148815f0504093813281471d142fc8edb1f72036204ec369037d013e2b186211e4a58c415e404d8ce2086a010c0e305ba0444b0f4001a5220004010804d087e1114b12962704aa007405790b4809b013421e80010c5610dc00e874704ad0136009804d05d21234027404d813a0084000804d002206b4246841b253e03c40bf80a3003a06e400740f1804201341488001091a4a7c24781170dca147c285801d1eb605240f8874704aa446ca87409d8002007404e96211f6a30249bf409d80020074219809d0c66449204ec63718c90136026802101e2149422284d10866501c009820b0002589c94f80371f8216dc04e40f1891a10fc027c001253e013a04ec09d0ab9013e000843f085e013a04ec01d01c60b740cf81050e86093c018404f803a02aa026c00109e613dc99440499e1a059200fc01f098e0a0a010d08d0001007e3fe81b1000f047c8c481128003008494880010092501c33f801300aa059402681b5003e06840038894803f004c02a8165056603c40a4801f1eb5013694880490002501c00980210cfe0acc20d821b06ae500c125404980424a4449581410436007420d804d04fa006c0098499087e1894024940102ed013649580212522086c20d8133009e004c4958141009a0226ae6815c809f24ac099841b088654ec0af918902ed0136495814102121434290821306ae05da010d2910436000400e841b0042013424d8499087e10f4217801300aa05942868521043e02241899555036e01240d1804f267600c40b781668113087c1ab817c809b0084948821b0002106c01f801b02ca110c18581ab2a76068c8c4817c80434a440008021009a006c22194072a76006c00e841b013a022410e8178813b006c10e81ae81130c2c10d87370eca462409d84c72c260c6c8a184a30d9208ec0ac82a50ed5013601092910836126c21e804d0436004c312805501120904325408980261894044819b280205e2044c0130c4a0c6c325822107d10136948843d0026008410d862500aa10fc24c8001003a106c026911901120274360864b22160884364911d0585027610d8625036a192c1108c3281130bc4189830f0331013e118824d04e101367898231009a0a1c4b4404d80221d948df939b2dcd0086948821b0002007420d80cd0936126421f843d00260154010804907ae1d942c5884c80933b7c789402180261894008801d00423c4c00986250c960934aff82f128e900861eb80130c960a0c267804d045606740eb82971eea023c30983e1075a0eac2f281e0802f03dc2ae4001802e147421e8499087e10bc89e801300aa0acc00889e10a3e142c00e804922320684000803110f6007c082804f02de446c9e9802104f202442644001a27a004c02a81a105660074015824d003e04bc2ae800101223d6c125814904620a12024c51d227a0acc28e801f0026015428e851f0a160124027cf5b0291012600e804e802f580c00e821b003600fc0ec8449086e110c15680490aa6156430c80170d6e18c402b8031011202c407080fd02ea0822044c2770dda428c781809d01124bba051d1890341012600d82a3086e112400e86b70c6234ac43d80491e05006e10d81090025005e7d4810d0436028c00d8747002d028e7d4801d0c3e1564792929b021a086cb1381b90e9e004c1748553027a145c22780fb081a028c1aa95a8827b3c9494d926f05fa03ecb12813c821b187c2ac8f251f524a6c9379627007e042400981d90892110c45282eb03ee347a00bc61f0ab23c947d4929b24de589c2a981b9021a005c09e81d324c1043630f801d00620434029862b002659ac174851705fb136c64f81a503410a8e79282a305fa311c18296271d510bf679282a305fa0c0cb138c4485473c9462582a31d6e0c24b138eac85473c9462595050ab20a8a13bc4f1017d096e2f485db02a108960d88a1f12e907ae2f08037260503fe0d881d9006a004a002c043033601dc11280ff2472050439c9351000a1daa07fc043033648e403b8ed5009a03fc0898141031a05540f5825a844b047c089810783b2145c28e8013020e06c20f5d35101c103fe03b80ff009a06c4021819b2472050426584a31daa096c9a8812181ee038a07fc0770086066c91c814103b607b428c85170dca141c973821b02421d1c4eb80ff05e2590a07fc6e50df61b24a2840438226077c02183110dc9010e03b8277009a06c40bd811f022607ac49581d90282004c18c818d03220f740aa80ff074606ec1d483ab032e4f4c1f0827905ee4e2428e8043044a0a4c9c384a3094e0b7a18cc1df02250c5e36494c30ef900160a086e50d921b2c10d82db000909de13b86e502260c560ef831180ee310408f42778a2e05ee089821f03ce09dc18892c7022e0c54372892b028205ec2ee918b23c6170c2be9587032505ee10f82db01c605ec30b4315843e044c03b940f023d0c46089821f00ee047c9ee81b084ef044c10f81e702aa09dc070821f0096185a13bc113043e02a62c5935480ef02a40cd806b022601dc8a983a3112d) (ReplayFast.packedGroup 6 0x128c8c194bb0026553c14b423f8a6e24ac37282f90302010ca2b85d904f2170425190a31a820acc787423b83c6129c2e3400b8e8a18b435b8bed001508d69af801284230c340f8c04b125605240a68197029607c41088135017e08c60098a1f2ce20152108c1f1028a0c1a0f8c04b125607c40a4814b02ce52fc0de41f1832e012c0a581451256052405e81bd234a0e8c62081db042207c4109d113028d07c68e285a7002607c4027421185f2502437e86c9007e527410d41d383ce04d20c4c2210456082a09fc189027d07460aa85d901c1062608b80f7002e15842be841b099e131c0c484a3034651fc071413f8c2e52ec0e8404b93a2074c025816700f7162c7e0404b80f605140018211002618b49758063027e012a108c14d125605240a28813223e5a0c061821b260e2284149407b829a065c0e98745028e14d400180a100f64f140094205884e3954263955d0435074ea9d9403002627440a681bd016224ac0b3814903a60796b41821a83a7074ca66814683a703dc983841b0ab615f48b3406180c214920e8c0f727b5069e04881a2815f02bc0a7415980da065a09ec29324510466495822b046903c6312864b260e0902059c0f1035a05fc059801304563f7c0a480150342081404881f7032102ce08c80b30341046607881b5023205fa096c8790a4904660b281e70302149443c82510e6103c610e80f102fe03669078012816704bc3f28148810b18f4372811f05f25a0c15986fc80db047c1b8806d046a02f40cd837100da047c11a80b10a6e0212036c6e5023e050403689a3033501b60a086e5017a087c03682bf0325021608f8371046a02c404285d90b82128c05986c90a3217e42fd81ed214e0362059c6e50df2287412440858dca0c5c37c959d0491001608f8371046a1b9436180850bb21d143bb877b0d920e8c002809b2812066a042c11f06e208d4042821b03da0d92042c11f06e208d405980b10a6e1d14361837127fa18b408c84a32332021401582e08233170405840b3823e0dc411a80b1002214dc39d82eb05da15da010c37101ee1d1c05981b1211a0082059c6330d720b6c042955300d5008607b807503da02cc10f802100261adc916874f27e50086010968300d5008607b80750e8e18cc0f6811f0042128c16b84c7272602ac149902d0225008607b805306e2038c04280210bb21d8430781190afa04b4789803681671b9407b86330e8e014c19180b1028202cc07182dd0bb205541bf873904f248343b440b383da0dc4058806b01ae004c08f84c301ee18cc3a38053065e01d425182d7015643642d382e90526007c0968561016656bc787819a81af03dc03a87470c661adc605808505ae4492006c14103b204f4002800d02b21dac364808101ae0b4c0cd415980d605640a0416d8eda056639b8c3d043504f60ec813d017a066a09ec043075200340cb412f83ca0052062c12f002503060cd81130086176414040bf9e0608849c994db2711028609a8127028d01ee3168339067a0c8c110807b1ea60ae40a3404b8e8a3214029401580e60e64025801502da506200ac019061a003435a804b002a0e6405081db18f205540d340a1a97601a60db8c4102c9012e186800d0d6a00641cc804b04b602841d1853703a6170a025c30d001a0054020801900260e640b6813d18f2076c017822b009609d410887fc8097090c3fe402f8282087c0259362802b0e641958e5700d20ad41d1802f061a01cc35a8015003202840b683910d3e55e2050d35102c246940b14069802a003403986b5008253ac292402f87320cac72b800300e60054319804101821d0c14680a1006201a46064015817e0884009821b001a01040018399002a08fc1b7815502da00bc92b86b51ff6059205fc0c502b100be015802f0c7602fa0acc30d001a0e640e8944b066205620e8c3991cae1e8c0acc003061a086c00c801303a2215c0ac812f041f53c437241d18006004c10d862500820744120820f0c950746186821b0026006402a9065033604be17c82ae81eb022c16e406d83a20502006c0730d7201b4006832b01ea05543ff40c7818e1882036c07300da05040098019045601cc35c815f025e058401a87fc825f004c00c822b00e61ae479487fd067a0ba420d92a30485043615b86f9054e1b2c10d40bf80620a3473e86b109fa02fa07ac00d073208c41c6400d80060e640b68073001a395c1c6839101ea0b94350810d05ba0b5411e89a1294d00361cc816d06de05bc039808100061c94199800d05ba0e0416a808b0d4200c41c78c790f1e268497e812e83e3045c9cb40c7a68e0b8a00cc003018e05dc1cc808102fe07c49a8942907461b2c00c821a818f031c0aa81f1034f51ec7bb40c78006031c0208974818f000c0638179073207c42618213031e08ec08b81a7291e076c2b0917b07b908ee0018399023e07c419c832328320e340bb823187464d42109c11f0a8e14d412f833d278a0884105cf03002507c6001811f02d201cc35c89750d6e03d4009818f084e097c9b640c7817a031a07ac39902da03dc34d80f4818f0c3406340f5873205b40b7836f13f251ba063c04100e6000c4ba80c702f21ad435b80f480db01b48f740f5800605dc0be83d707320cac07a813d0e724fdc9ea8ffa81eb000c0bb801302fe063c21386cf04361d1c31980f50a62)))) (q (q (ReplayFast.packedGroup 6 0x24ac7b3857f120e017c0a84053801a24ac02980a9028e059ca06815c80a702bc00680331256014c0a782b1021e079c13a4053a6f604cca0681a2805b00cc3f7892b00e20034057814f028e07cc016827a801b02bc495800d029e064c029818f00e2051c01680be80a700340c981d9002600cc01c400d815e24ac02981410172065c1d4892b00d6050400685d902d902e60ec8015059d02be0cd82a900a71fbc019c0330336444c15440338836014c0548033028e064c01680af031d00b6495802d029d02be0a380d90d7a07bc32d403380a602bc01980a9125605040cb92f70a3a087a019c0330616004a057c92b00a602a405786c1073e02ec04d80b8817754ec28981088173057c04f814c815f014c05780a9018a02e2054c399015102e605d81d9017102ee00980bb0171031602980af08360884a3b8013084e08ac4ba851702f902be49580af281a05da057c12f083602bc110822b28ee004a057c92b00ef0cdca06804480a701dc05780db08360314029892b02ee0a5ca054053818a038c4958053281a04ca071c1130086079c2ec85970c21036e05781d90026109c01980770446036c0ec8013067a145c14140db8a2606c2062c21f034605f49d392df00260884a3b40af80ee063c087805d032501de495807100ee02bc0a78147017f4cec08740af80e201dc05f80af014222c2057c0771eb624ac03b86c1015d02fe495807100ee1b0405f8f5b015f02bc09383a9018307f43e040bf82ce076400980bb8a3a00ca056c1d302cd02a69088014814b423410d407385b6460c31686b105ce196427091b700e6586a029c12704d500c631692ed05b602948c186b1015200c411e811102e2038c0298a630e8a453a054c4352212040a052c16f05ba08f401840a3801624ac05180a522260ac405b80a92a7617c40c794bf055102a605191130016029436185b3015a088c098821901d6341c10083ef00ad02960099113014616cc05687450562029411181310432043c7ad8d071f1a051ca388200814b002c09781471eb63f7c08b822102320b640c740a380161444054800b015a16d428c80a3044604c468380bd0176029407c81fd03be3d6c0de40bb8952447a052c00b07420292051c00b0152146431085fb015a01e405d80bf073a47dc05140bfa6d6002c03c892b016e063c00581cd0552348c1cd9408817724ac05e812304be02dc3f882a881531d1400581db015216d405d81f900f202fc495877b132e0e8c0e581c507be05a205fc92b1e6502ee2da87451256088c07d8f330ef6591c0e48fb2815b002c465851124f502a6288800a810b4c7c0d0407b81523d6a025c15509460b72005c00b0b160cec025807b0015012e005808501ee012c25180e30bb2162c307404b810a002c056804b01ee131c20d80ef0ab6045c2be91671eb6066a056c00b299606ba042c085001618340d9409b8836109c11a40858136002c02580ad064a183419c8117017602147fd8fc12be652ec0aa831f03b602fa042c0bb0096002c0568325067202143a287e5002652bc10287610d761b743ee823681770aa402580ad1fbe02143f28013040a08ac35d81788137012c056800b01760aa47ef8221299a15fc04d40bb809602b419280bb04460ce205dc00b0c1a1dfc05d40bf80161d14042882308c2063a05dc00b010a012c05683250e8a0ce408b80bb02aa0b7c25184cb011a06940ed86dd07b902ee025800b015a1d1404286dd23cd02b600580c103360214001811f00d205d204dcf670026106c7a940858016183449586e500960c9419c8085000602ca042c92b03ed002e005892b010a1b940258fdf0442090410540858006002c495804b0dca01be0fb8f5a80d324ac042819a8017002c00180770016012c03795cd03f9002e03480ad017a05f41188069015a02f449586b7013604b40be81ab03460244134800a815b02f410f406980d2087c02583711256066c04280ad002501a6034817d0176004cafc81e4815b1adc31680b11e064d7c056947280d301a405dc7e5009501a602580132d06086c02a95f9052a4c1c7ad8e5508360a4c08b8f07031d012e0f88a2f009607c403480b1025e02ec10f817d034606dc1328800817701a405881f1025e0974a6440a9822e04fa034c0a900d2012c0f880bb033a02fc517813b01da031205fc2bb06d604ea05dc12f03e102a603481f1125604bc0d04069809607c44958211079601a40e3817f035a06d429b91530bb202a417b82f30b86055c2e084a5017502a60f883cb125601a48a985d9009614dc0bf81ad0656170c1dc945680d307c425483cb0422012c034881324b2454c36485d9015205e44ba81d70a6e17042e186e9094a055c06d80bb05ea1bea05dc7650176401c1d98896815302a4108819b047e06c2054c1f10796454c2ec832b042202a40d78f7702aa0e4c6208279030a4532054c1f10796454c2ec832b01223ddc0aa839304f2062414f4069815207c41e58211009624ac0d581b702fa087c0e7809105f214dc14e83db20ae09e410682d104525b549e9806902aa077411d40a98422012c0c0860d0332030412180a905f206bc05f94bb1ff6004c0c19396815302a40bc4243809624ac0594199830208443068199048652ec0c28ffa833324ac0cc42438302084402580c10df61b241218975281e06ba121c1810996) (q (ReplayFast.packedGroup 6 0x672051c00501624d4405140b1803200148d2935101ee53c40cd40af8032008c0b18161234a05da054c22b0281028e07b820e80774d447f380f70075028600c814103360ea40cb409da2fa1bdc041c0830435024e846801a81173ca4113822d005a5b5410b406f800a534c0704057ab9a04ea01ec457007a080c10d403d800a004417540238016022c03c80230026002c045803d00ae001410d873b012624ac0374093864a593a011c92b000a002c008805702b6022c10d802305d61cec00986250cce00640de800b0d9203e40fe81df2b31022e009805712560014005801102b6008c017808b143e052a045c0131256008c02b821b005e1cec1928625000a03c4b17871080af015c04580790015022e0119459001501fe2db801680af0064011800500160044495801305da015c01e807f04ba08042db8dfd040e0ba4037407f801603e40fe811d1eb605141b24057805e00641d0800500160044495807f00ae081c50f402f801624ac00c802f032d01fe08f814b032a3d6a011c00500160044433800b000a004449580130436056c312800500160044175873b0796496436486668033008c005809300320aeca2c4023817a008a032c0f7024259b40cf4023861a0da40118019013a001403280f700ea1d1c29291bd237e4c8c247812101c2041404584f11f7604dc8798a5b249e474480c83fb0926039c1a895a880cb0da412d822f00ca007475d402581ee01fc04395b101c1008e00c8025013a001400894630045025e0d882830ff9016e0af80cd035500c607b94ec803302f4002801910f2004c008800b00b65554018814102ee08ac7ef918102b900c602d80310032458c36480050022002c10d873b0ed2176412d81210116019202dc0050032004443c8031001603240114031800a006443c80130022002c35a86bb0062050433f8a1f02ed00c60028019002221e400986b50d76086c01882490cfa02ca018d17d02fe41943724019817a00c400280972aaa4fa402d892b003211bc10d809b04b608bc1b482eb1d55026e07b82db033e021204bc0bd28c60192042c2db024100c604e80bd0a4900a600d9228803300a4032400d85d647b2004c5e102f900160188019001a1bcc00480850016026c0028097032d0016002806d0025026e042800b0062006400686f3001217c402081590025021600480bd00320b32018c019006201aa03bc6c90d960a6a018c0090126002a00cc031010a006403b8167014222c40a34085801207ec1458189010a028c00c800d00125304158814f2776275c10d408580ee084a02bc00b00ae1b0c06c40778062088c7ad40318146000c0184069807e45f2018c031019e04bc0344031802a00c4034d4c11fbe051a018c009017a004c1158177031e50340be400d801a0da4004400d801206fc00680310082068490c80b680631b940a480b7010a05240068031016a1b92018c03100260524028c6e5006709047ef4031801217c40064019817a0022006c009043a002405b81ad017a0594a6680128013003400c86e5006200240068019042a3d6c038814880630034004801903421b940bf805d0369006600c803102f200cc004813b05524dec9d392df083644dc00940318066002400c81f51eb601c40de40198032444c0194027826607f414c4019804e088400c80330012043c038818f03fe082a013c03300121ccc0874019801200cc08781470032053c02882f9031e3b7c00586b90e8a3d6c092811b1fbe0c940e6810b001a5a0c10d873b004e14dc29c80b100620ac400984b704f60e8c1ec82331e9a4eda013c71110c6009a028c3db27ce0e8c1589153105602c2019c0090226066c0048314805b0bec0f183e080330aa4004810f2676064a004c00900160064097815d005a3f7c0a0402d8012002c00c814f005a05dc0c48140805b01c40ae94850281006603b803300320024005802d015201440a5818f023e096419283db07ba0ce47ef82f5025251b484b806901be3b1a028c0a900660064004800b005a026c0a380af0436395402840af80d61fbc213957f0025026e004800b00d60e7c04d8076815301dc0198019001206c40a68975014f0e7c04dc3a90fbd01de0198019055206f4a42819a806704bc019819b00bf06f4029c1891fbd00ce097802d0066002417c83db075207cc0a6809b0fdd00ce016812f1346065a004c02d00660024029805f033605044d1811e80bf017c31680090d724eac7ef406982f203743e2954480bf014c009805f04560a2a02fcfdf0011014e0198009016a01aa004c041028e00cc006802d001201040a58041037a065c03480530d724c6403b801302ce017c15340698d72057410d86cb295a004c31684b3200250a416d405384423c0c1334009808200cc0ae802d2a76004c004821b00aa1b2c92b8221244221ba004c041032e051c019814500a601dc004816680bf1444103400981a600244d088a92261014e053839f0082065c01981bd04420b04ad2886f05e2216c1f0811703b624d48b98bf88067010401980a3032d00ce00680330d8e028c0174033801a028c017839f00ad00be0348005002500b600686e5001a02dc09794850291003649580af001a00b40a0821f005e02a497b8196805f087c08981e7005d00b6057800d00a600b4019832512563f7c05c814f00be063a05ccfdf064a) (ReplayFast.packedGroup 6 0x1bc018819c80df0134002803d00460044018817703d605f2018c031000a00f4011802104b6004400f80130456287c3fe833705fe4b3a026c035004601c4026806f00f204cc1d4813480f3008c038806f009a001401e8021002201e40a895f302b901e61d481eb02cd01be002803d0046008412d8011003e00640b1881f0a6e1ce42bb404d8032008c0388035004200f403083dd04a643340564021800a008c0108071006203dc009804d29e205da026c005004201c401880f7007a00440098047009a013e01b9362809b004c0028035007a03dc00c802100e200c402394f1052d011e00294f102f900c601e8035000a00440118019043e044c0a081eb0335008601e804d004600140108011007a054401b8035003204cc44a81628043006401a803d000a0044010816704c606f4056804680430064002803d002200c41d4802080631ce4018806e807b00f4047804e807b01e401e408f8046145c01a803d00e21b1c00280110026025c174802d804601c40308291010a01f40168537011e170489084a302ba01dca14408f8386004c0118f29044e179c2f481c102ba4c841d28cb8810b008c038806100fa022c9a8815c809f00140428035007a01c4002808f1072013c07b82db05b9018601180190276058c6d881bc809f008c0478061018e0754027409780320822027c00500c2023c28c803d0046006428b803500e200440098209009e0ba4aea80d0811f1764011803d003e00142be924100d607f408e92cf0671018601e80052482004402c403d806a00640028011003e018401e819d023e05e40ca82ed067233a4967930b03a101860118177007b00f401a80050022004c1158517143e0cf417481f6807b006401a81130336047c083805c806b004c00a803d00c200d401e8079804601aa030c015007a01360118019059100f600a80050022008c01e86b900f2023c04b80610099025e042809b0a060452047c079007a00540118005011e026c36b8114811f0014008801500f24ff4072803d009b007c011804c80f343ac002404d845e096c2db8d7d1dd900f603c803d009a019e0548fde809b145c002803d00f203640bf82b7013900f603c80150296145c011801502ba00f4002801302921ae4086403d80f2005400c81bd064a004ca5781788073019c0094021836e207c8bc401f803e000c0098023003e00540108039045600f40ae804d1e520c043fe404d800a08ac22b806d02ce53c48858f290e3a1c84364865f009901b600285a72a51019e10d801b119d00f601c80d9004100ee39c876d0bb217a407040398032007c00a80210046001412c814b02ee1ce43b685d90bd20384018c15523cd0086011802100d6047a010c0130032007c00a8023000a05040cd81ed032e0ea4018935101ee00840079201083601d410d93070a3a1b92010c019003e00540118141000a065c0cd83a926a20bac010821a806b065c28b806c8063008c0a0801f002a065c00c819b0752001401d8012804f04d4a028166803f007c00c802300e201ac013813b2b9a06f2013c01f004601ac01886c100e2009c00f802300d6573400f8023006201c401e801302ba053414880352216059c28e82eb240e086a01ac6f300720eb41d5876709da019c04781e3099e184c01a816680cf1bcc03381e113b100e639c806707b60f743b581dd03c613b406a40318046007c038803d006201ac03e95cd02ba052439c80390ed64b9c0414039802600b4b6a800507460eac1d6803904aa077c08e940506720cf4b3380cb03160c8c1168c4d02aa57249ab80e101ee0b54801900510661e2c16e408b848a0f7203ec071026607f409a86bb013d00c600c802300e204ec0de95cd00d5007e01e80230026006400280b5003e01f402a813b02c606d40d7819b143e08ac01890570dea50a202ac0230746004c02e81330342044c1d482f9143e04d4aad8055065609e4080405d83be310402e86e480fb0064011801f016a0e8c009800502f209640bb817f033a0eac1d6832b005a047cb6a803904aa57240ca813903be501419e966702a605f41168c4d0afa1d2c9ab80168073019c10d805508be1174045401f816a00f400c8013017600e40bc83ab075a00640ce897502f21bcc08f807d012e27644ba8067099e007c2728834812f006401a8091801205f414b861280fb006400287fd006200d40be8297297500e605d80b5007a004c002807d0352044c1158031066e00e49ab85e906520c9c262932d0f76132203ec03d0026024404b803d017602d400c81af075a0eac009807d04c21474180822480fb004c00c8005035e0f8417b822503620a0c03e9429006102460098019017600148c480350836024405a8023017a06340c881bb022e03bc1178f3d036e0eac1f082f7285201f450f817a817b006412e40bb816a00f4011801302be04cc0bb80a9017602de011813302ee057c04880a90032058c1d18013006a05449c48279225205541bb815d048e09fa05ac03d0032008c00980b5016e058c0af813302ee02a405e80351eea0542054c02302ee02a400940bd802602ee05c90cb043502e6a799348816f02d401e80b1816200640098005016e04ec0d7873926a23f9c048876d036e176401a81210946133205bc013000a225c9a880f729e2044a058c019016102d600c8013015e028c058c179112e))) (q (ReplayFast.packedGroup 6 0x44000803f05890026004800f02ee052c08f80130015003e004800f002a014c0a04015801600bc004800f00270c940008005067219e47ef400f82ba24ac0058149234a0e8c00784a30c923c2a007c2f90002001422186c309c2023418e82a080130004003c739000714dc2f4876929f21702000c021000217a429b87390032000c0038015001e007c011801326a2433412c81972616006c2bd4007801e008400180010bd21ce400f85370af604e42e181551e16128ca1486c900120ea41d1800702960cac1c6876100ee1aac3ad817e800f000400980210bd2003c00185370e72007c2bd930b000e008c01a801b00861474117401b82864e5a004c00126a20082001c02300d6000c000808500e2000c010800f0002001c1d485e928523c2c25186bb00ee052428e80ad01d2059a000c00700021474010800f00320024038801b004e0974ab9401b80120254000400980020084003800f0a3a006c91f817d00123df200dc00501ee001c00d80150002003c00994f1005207a428e80328053003c0109573032d006e00080070a3a006401080910026001407b94f1000a03dc01080130226501401940018002006c01480350042006404840298002006c009800501ee001c2d3920121b2106c217803502d200a40bf401b80020084007801b005a00c497b817c8063000400d802d006200844d1800e8063003c01092f702c900b6000800501ee001c00d8015205a004c2d39201085e0a3c6958051000a03dc010800f07524b9c03a821a8037005400380130296006c0368196803700841658166800300b400d800f00420ea400081650e7254e4041876a8003001400380f72402106c010800f00261aec0008030805b006c0098071000a03dc003814502ce05242d3920121b2106c2178029a60e02ac10d401b80e2003c010860d0036098c30980030159006e00780210752006a010c02100460064002815f005200e40a88253007600b4a5d817700e2057403d81408077008c01c8151005204cc002800f007605dc038815d2be603dc01e80ef0ab6045c41381d1258d00f60028023003200ec0bb807102ba00a4099803902a257cc07b8253000e00f40c58117091d00f600780210046057c01481330072054400c803b02ee01c40ae80052be603dc20d803d04a60f740c383750672050201ed1290096133201dc291004600a400c803904a604cc010815f001e0f7405b91888073001c28e8023005204cc016817700e20574ae68140805b00a41488034805300540118005000e00840148151008a05040ae83391fbe045c05480f3106500a6a65800e80373de40074007801e008401180130032001c01482e9005a006c0af815102c200dc14981410c2e094c00a804d02b900b6016801b8052006c00982e9000e03348468164805b00e401680150052006c00982e90042008c0af817702c204cc14980b8805b00e4011801300320964050802d0456011413f40398052006c00982e9004601c4016920702c100b60078007075203340b34029804600e40388013000e00a401d86bb00d6001412d801f2452191c8c3821b0e16045c846857d00922164016403b8072008c03880290042003c009829302be43340a640398042001c0098225027a086c84685248053001c0108013000a03dc0148071044a0a4c32680a9019a00ce023821e805300a400280f7002600cc0cb94f1029500ce014800501ee001c9f9841b000e003c00992290c8e193410d8705015242341d4876d04823c3c004403186fa191a014c0070042008c009800500b60a4c09e84c70436128c35d8064800f0014018800705120204007801f211a143c00d847103be01646f94007800e00640118029014200c4009825904561b4c01c40298066008c018800700d64f940188033004203fc0098029043500ce01e80310066008c0078021002600ec0af8293009b1ff432a80a88077001401e800f00760554a36403d8062001401980070046004c0ae8197012a4d440a580f729e100ce0038031001e00f40198897026900f6011811300d6041c08f40338062008c0078033011604ca019c00f00424cec05886c10181001e0388015004200c401981b101fe001a019c01300660014136801b12e253c2019c071004200c40098975052600cc91480a48067024c018c03100e2005401a811f047200ca01ac00f0026015405180ae80670084009817f12ea0ba41499186806300c401e80350066019a01ec00f0026047c37282e91e1d00ce018800f004200d40198975134606b2019c0130066004c149801f05d20bb404c40358042004c0a5814d040e0a4c95b40318042007c011801300d600c401a803d029a081c1768293013100f6011806b014e003a01ac021003e008c009815f02c20bb414982e9013100c6011800f00fa0224007802100264cec0a6820702920a4c37b84c70d7606e2007c019006201c40de819b00ae00640188005006a008401e81c501e63b7c007403d8032004c01081af003e0a4c17680990026006401882e90036481c0da403580320014011802100620e7c03882728063004c00c8179006200540de920f033500c600c81790336004c1158005003204ec01081af271209e4a7880190046058c002872501ee4d442f4806127463dda010c01f004600640028011007a00840188163103e4c2a018c04d006a) (q (ReplayFast.packedGroup 4 0x4410d862b0d6e20a460580248023003400580110dca087c9dd81408023000400280b3002245f443c803e8023002c00080ed02ed003e0008f03000a000400884370c5e003c3294011800a000400180f7002a09f4006800b0022005c07783f10ca20bbc00d802b02d603f416e84fb20a20694a9a80c301ae4ef200dc0050002000c07b801523bd0046002800301ee004400ac08701e90046002812b23be0002006c00300021b0c002844300e5001e00293a10001000e0008005001a000c00e800704fa0054005800103b2096ca1480111e15004e02e8132801f1adc0004007801a003c003800985f2502400086c902e5001e0058001000e0582001c00d0016003c000801304361cec0048f0f00060582004c00900020764097800d001e004c00c8005002a006c0d582ab04c206a49aa8117009e15f42af401b801600040ec825b045e00040ec821b000a1a5c9b88bed05d6335c06681a6802b0014005800103b2054409993550d2e00da009c00d001e002c00080130bd2096c0ec8f0f02c1004e29b800b0b82128c00886f928524d240b04011894653dc000400f801600040038176801b0004002941d0012004c00780050002004410d873b05d623742be800d261617649b78176802700042fb8004801f0024007804100ba0682007cf0f000a) (ReplayFast.packedGroup 3 0x94880032a760002001c0030032001400381ae800b000c00c8179000a04ec0cd8019025e017a002c019033607140c08001000a018c8c4841b001214fc8ef8f52801300040028561022e44dc19e40038006000400881d9001e067400481a08007002c000801103b2001400180f72292003408f817f2b9a052c163806904350036000801103b20172005c00d000200440ec800f0016004c0bb4011801a003c0058011002a005c0a88133006e225200bc011002a005c066821e802f000c0088015000a01fc0008117019e0cf200ac0050d2e0002008c00d000a000c07b800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39689 : (runProg 6 (evenMask 217) (s39689,get4 s39689 0) p39689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h90 h91 h104 h107 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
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
  have good : Claims4 f s39689 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z807 u76 76),Z5598,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1663 1),Z6758,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u107 107),(R Z7486 u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4440,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z5773,Z1051,Z1051⟩,⟨Z1828,Z6894,Z1828,Z1828⟩,⟨Z2669,(R Z7691 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z398 1),Z4732,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),Z6110,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2022 71),Z7074,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u104 Z2920 104),(R Z7851 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z652,Z5290,Z652,Z652⟩,⟨Z1475,Z6478,Z1475,Z1475⟩,⟨(R u43 Z2244 43),Z7262,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5656,Z864,Z864⟩,⟨Z1723,(R Z6791 u116 116),Z1723,Z1723⟩,⟨(R (R Z2503 u110 110) u128 128),Z7536,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z290,Z4506,Z290,Z290⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5835,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1868 u116 116),Z6928,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u117 Z2755 117),(R Z7744 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u12 Z454 12),Z4983,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1232,Z6178,Z1232,Z1232⟩,⟨(R u104 Z2075 104),(R Z7133 u28 28),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u121 Z2961 121)⟩,⟨⟨Z692,(R Z5358 u90 90),Z692,Z692⟩,⟨(R Z1547 u90 90),Z6570,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u12 Z2260 12),Z7289,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4211,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z5686,Z917,Z917⟩,⟨Z1754,(R Z6837 u116 116),Z1754,Z1754⟩,⟨Z2564,(R (R Z7595 u28 28) u116 116),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z320 71),Z4641,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1127,Z5866,Z1127,Z1127⟩,⟨Z1919,(R Z6990 u116 116),Z1919,Z1919⟩,⟨(R u126 Z2813 126),(R Z7774 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u12 Z548 12),Z5019,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1369 91),Z6298,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2126 121),Z7189,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u7 Z723 7),(R Z5406 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u91 Z1586 91),Z6670,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7382,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),Z5736,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1788,Z6868,Z1788,Z1788⟩,⟨Z2620,(R Z7645 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z337 7),Z4686,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z6002,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1975 u110 110),(R Z7032 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2860,Z7814,Z2860,Z2860⟩⟩,⟨⟨Z623,Z5233,Z623,Z623⟩,⟨(R u91 Z1390 91),Z6378,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2187 u110 110),Z7226,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u12 Z771 12),Z5539,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6731,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u43 Z2407 43),(R (R Z7451 u28 28) u116 116),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,Z5627,Z811,Z811⟩,⟨(R u65 Z1692 65),Z6763,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u107 107),Z7509,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4458,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1058 117),Z5780,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1838,(R Z6899 u116 116),Z1838,Z1838⟩,⟨Z2677,Z7701,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z422 65),Z4929,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),Z6126,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z2059 104),Z7079,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u57 Z2941 57)⟩,⟨⟨Z663,Z5305,Z663,Z663⟩,⟨Z1490,Z6502,Z1490,Z1490⟩,⟨(R u43 Z2248 43),(R Z7270 u116 116),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3955,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z881,Z5661,Z881,Z881⟩,⟨Z1734,(R Z6808 u28 28),Z1734,Z1734⟩,⟨(R u57 Z2522 57),Z7553,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z294,Z4535,Z294,Z294⟩,⟨Z1107,Z5842,Z1107,Z1107⟩,⟨Z1893,Z6938,Z1893,Z1893⟩,⟨(R u117 Z2764 117),(R Z7750 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z460,Z4991,Z460,Z460⟩,⟨(R u57 Z1245 57),(R Z6194 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2079 104),Z7145,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z702 u110 110),(R Z5374 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1557,(R Z6594 u116 116),Z1557,Z1557⟩,⟨Z2280,Z7303,Z2280,Z2280⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4235,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5692,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1758,(R Z6845 u28 28),Z1758,Z1758⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7615,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z325 71),Z4646,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5954,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1946 u40 40) u46 46) u166 166),(R Z6998 u28 28),(R (R (R Z1946 u40 40) u46 46) u166 166),(R (R (R Z1946 u40 40) u46 46) u166 166)⟩,⟨Z2825,(R Z7780 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u12 Z555 12),Z5034,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u91 Z1374 91),Z6318,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2151,Z7196,Z2151,Z2151⟩,Z3071⟩,⟨⟨(R u71 Z739 71),(R Z5417 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u91 Z1591 91),(R Z6702 u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2332,Z7416,Z2332,Z2332⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1010 84),Z5744,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1803,(R Z6881 u116 116),Z1803,Z1803⟩,⟨(R Z2635 u179 179),Z7653,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u71 Z361 71),Z4699,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z6026,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z7040,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2865 117),(R Z7821 u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z631,Z5247,Z631,Z631⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6398,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u43 Z2195 43),Z7234,(R u43 Z2195 43),(R u43 Z2195 43)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u12 Z777 12),Z5564,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1638,Z6741,Z1638,Z1638⟩,⟨(R u43 Z2413 43),Z7465,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z5636,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6775,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7520 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z267,Z4466,Z267,Z267⟩,⟨Z1076,Z5817,Z1076,Z1076⟩,⟨Z1848,Z6905,Z1848,Z1848⟩,⟨(R Z2688 u20 20),(R Z7716 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4940 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z6142,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2067 104),Z7086,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5338 u90 90),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1498 u125 125),Z6522,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7276 u116 116),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4082,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z891 84),Z5667,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1741,(R Z6816 u116 116),Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z7581,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z298,Z4571,Z298,Z298⟩,⟨Z1116,Z5851,Z1116,Z1116⟩,⟨Z1899,Z6955,Z1899,Z1899⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7755 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4996,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u121 Z1279 121),Z6210,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z7155,Z2083,Z2083⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z707 7),(R Z5390 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u27 27),(R Z6622 u116 116),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7341 u116 116),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4248,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5699,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1762,Z6856,Z1762,Z1762⟩,⟨Z2605,Z7629,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z329 71),Z4665,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z5970,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z1951 104),Z7012,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2851 u53 53),(R Z7794 u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u12 Z564 12),Z5042,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u91 Z1378 91),Z6338,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7203,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z746 71),Z5522,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u91 Z1597 91),Z6715,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7430,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z4403,Z141,Z141⟩,⟨(R (R u84 Z1019 84) u116 116),Z5761,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1816 u107 107),Z6886,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2660 u116 116),Z7667,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4706,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z6054,Z1182,Z1182⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7049,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2876,Z7829,Z2876,Z2876⟩⟩,⟨⟨Z638,Z5253,Z638,Z638⟩,⟨Z1447,Z6422,Z1447,Z1447⟩,⟨(R u43 Z2206 43),(R Z7249 u28 28),(R u43 Z2206 43),(R u43 Z2206 43)⟩,Z3255⟩,⟨⟨Z788,Z5584,Z788,Z788⟩,⟨Z1646,Z6748,Z1646,Z1646⟩,⟨Z2425,Z7471,Z2425,Z2425⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3822,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z5650,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z6785,Z1706,Z1706⟩,⟨(R u104 Z2485 104),(R Z7528 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨Z284,Z4492,Z284,Z284⟩,⟨Z1088,Z5826,Z1088,Z1088⟩,⟨(R u104 Z1855 104),Z6913,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2692 u20 20),Z7729,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u12 Z443 12),Z4967,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u84 Z1225 84),(R Z6162 u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2071 104),Z7114,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u121 Z2953 121)⟩,⟨⟨Z684,(R Z5353 u90 90),Z684,Z684⟩,⟨(R u126 Z1536 126),(R Z6546 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2256,(R Z7281 u116 116),Z2256,Z2256⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z5681,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1749,Z6825,Z1749,Z1749⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7590 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4584,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1123,Z5856,Z1123,Z1123⟩,⟨(R u117 Z1905 117),(R Z6972 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7765 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z493,Z5010,Z493,Z493⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6254 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z7167,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,(R u57 (R u43 Z3030 43) 57)⟩,⟨⟨(R u7 Z716 7),(R Z5401 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1582,(R Z6646 u116 116),Z1582,Z1582⟩,⟨(R Z2294 u76 76),(R Z7359 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4268 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z997 84),Z5712,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u43 Z1770 43),Z6863,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2611,Z7636,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z333 71),Z4670,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),Z5986,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1962 104),(R Z7020 u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2855 117),Z7802,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z609,Z5056,Z609,Z609⟩,⟨(R u91 Z1385 91),(R Z6362 u28 28),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2177,Z7211,Z2177,Z2177⟩,(R Z3121 u116 116)⟩,⟨⟨Z754,Z5527,Z754,Z754⟩,⟨Z1614,(R Z6721 u28 28),Z1614,Z1614⟩,⟨Z2401,(R Z7446 u28 28),Z2401,Z2401⟩,Z3521⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4422,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1023,Z5768,Z1023,Z1023⟩,⟨Z1821,Z6890,Z1821,Z1821⟩,⟨(R Z2664 u116 116),(R Z7683 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4723,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1197,Z6078,Z1197,Z1197⟩,⟨(R u71 Z2016 71),(R Z7058 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7837,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z647,Z5275,Z647,Z647⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6450,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R u43 Z2212 43) u171 171),(R Z7254 u28 28),(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z800,Z5591,Z800,Z800⟩,⟨(R Z1656 u128 128),Z6753,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2435,Z7476,Z2435,Z2435⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z808,Z5602,Z808,Z808⟩,⟨(R u1 Z1666 1),Z6760,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u107 107),(R Z7491 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4446,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1053 117),Z5774,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1832,Z6895,Z1832,Z1832⟩,⟨Z2671,(R Z7693 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z415 65),(R Z4921 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1208 u20 20),Z6114,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2023 71),Z7075,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7852 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z653,Z5296,Z653,Z653⟩,⟨Z1478,(R Z6486 u116 116),Z1478,Z1478⟩,⟨(R u43 Z2245 43),Z7265,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z869,Z5657,Z869,Z869⟩,⟨Z1724,Z6795,Z1724,Z1724⟩,⟨Z2507,Z7548,Z2507,Z2507⟩⟩,⟨⟨Z291,Z4508,Z291,Z291⟩,⟨Z1103,Z5836,Z1103,Z1103⟩,⟨Z1871,Z6932,Z1871,Z1871⟩,⟨(R u117 Z2757 117),(R Z7745 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u12 Z456 12),Z4986,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1235,Z6182,Z1235,Z1235⟩,⟨(R u104 Z2076 104),(R Z7134 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u121 Z2962 121)⟩,⟨⟨Z695,(R Z5360 u90 90),Z695,Z695⟩,⟨Z1553,Z6578,Z1553,Z1553⟩,⟨(R u12 Z2261 12),Z7293,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4224,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z5687,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1755,(R Z6840 u28 28),Z1755,Z1755⟩,⟨Z2570,(R Z7596 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z321 71),Z4642,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,Z5867,Z1128,Z1128⟩,⟨Z1924,(R Z6993 u28 28),Z1924,Z1924⟩,⟨(R u126 Z2815 126),Z7776,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u12 Z550 12),Z5029,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u91 Z1370 91),Z6306,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2128 121),(R Z7192 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z725 7),(R Z5409 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1588,Z6690,Z1588,Z1588⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7407,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4295 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),Z5738,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1792,Z6878,Z1792,Z1792⟩,⟨Z2623,(R Z7648 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z339 7),Z4687,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z6006,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,Z7033,Z1977,Z1977⟩,⟨(R u117 Z2862 117),(R Z7815 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z625,Z5235,Z625,Z625⟩,⟨(R u91 Z1391 91),Z6386,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2188 u110 110),Z7227,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z772,Z5540,Z772,Z772⟩,⟨Z1634,Z6733,Z1634,Z1634⟩,⟨(R u43 Z2408 43),Z7454,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3666,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z5629,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z6765,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2453 u107 107),(R Z7510 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4462,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1064 117),Z5781,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1839 u40 40) u164 164),Z6900,(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,⟨Z2678,Z7708,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z424 65),Z4931,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),(R Z6130 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2061 104),(R Z7080 u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5310,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1495 u125 125),Z6506,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7272,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z5664,Z882,Z882⟩,⟨Z1735,Z6810,Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z7563,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z295,Z4547,Z295,Z295⟩,⟨Z1108,Z5845,Z1108,Z1108⟩,⟨(R Z1894 u53 53),Z6939,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7751 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z473,Z4992,Z473,Z473⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6198,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u104 Z2080 104),(R Z7150 u116 116),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z703 u110 110),(R Z5375 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1562,Z6602,Z1562,Z1562⟩,⟨Z2282,Z7304,Z2282,Z2282⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4245,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z943 u27 27),Z5693,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1759,(R (R Z6846 u28 28) u116 116),Z1759,Z1759⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7617,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z326 71),Z4650,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),Z5958,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z6999 u28 28) u116 116),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z2830,Z7781,Z2830,Z2830⟩⟩,⟨⟨(R u12 Z557 12),Z5037,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u91 Z1375 91),Z6322,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7198,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z740 71),Z5509,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1592 91),(R Z6710 u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2334,Z7419,Z2334,Z2334⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1013 84),Z5745,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1813 u107 107),(R Z6883 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2651,Z7656,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z362 71),Z4702,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z6030,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),(R Z7043 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2866 117),Z7822,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z632,Z5248,Z632,Z632⟩,⟨(R u91 Z1427 91),Z6406,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u43 Z2196 43),Z7241,(R u43 Z2196 43),(R u43 Z2196 43)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z778,Z5570,Z778,Z778⟩,⟨Z1640,Z6744,Z1640,Z1640⟩,⟨Z2415,(R Z7466 u116 116),Z2415,Z2415⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z5637,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R Z6777 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7523 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z268,Z4476,Z268,Z268⟩,⟨Z1077,Z5818,Z1077,Z1077⟩,⟨(R u104 Z1849 104),Z6906,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2689 u20 20),Z7717,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4944 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),Z6146,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2068 104),Z7091,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u121 Z2949 121)⟩,⟨⟨Z679,(R Z5340 u90 90),Z679,Z679⟩,⟨(R Z1499 u125 125),(R Z6526 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2253,Z7277,Z2253,Z2253⟩,Z3328⟩⟩,⟨⟨⟨Z35,Z4084,Z35,Z35⟩,⟨(R u84 Z894 84),Z5669,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1743,Z6817,Z1743,Z1743⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7584,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4581,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,Z5852,Z1118,Z1118⟩,⟨(R u117 Z1900 117),Z6956,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7758 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4997,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u121 Z1280 121),Z6218,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7156 u116 116),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z710 7),(R Z5394 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1579 u27 27),Z6630,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7346,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4258 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),Z5700,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1763,Z6859,Z1763,Z1763⟩,⟨(R Z2607 u116 116),(R Z7630 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4666,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),Z5974,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z1953 104),Z7016,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u117 Z2852 117),Z7797,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z5045,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R u91 Z1379 91),(R Z6342 u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2164,Z7204,Z2164,Z2164⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u71 Z748 71),Z5524,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u91 Z1598 91),Z6716,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7437,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4414,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5765,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1817 u107 107),Z6887,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2661 u116 116),Z7669,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4707,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1184,Z6058,Z1184,Z1184⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7050,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2878,(R Z7830 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z641,Z5256,Z641,Z641⟩,⟨Z1458,Z6434,Z1458,Z1458⟩,⟨(R u43 Z2207 43),(R Z7250 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3256⟩,⟨⟨Z794,Z5586,Z794,Z794⟩,⟨Z1649,Z6749,Z1649,Z1649⟩,⟨Z2429,(R Z7472 u116 116),Z2429,Z2429⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5652,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z6786,Z1712,Z1712⟩,⟨Z2487,(R (R Z7529 u28 28) u116 116),Z2487,Z2487⟩⟩,⟨⟨Z287,Z4494,Z287,Z287⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5827,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1857 104),Z6917,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u117 Z2746 117),(R Z7735 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z446,Z4971,Z446,Z446⟩,⟨(R u84 Z1226 84),Z6166,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2072 104),Z7124,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u121 Z2955 121)⟩,⟨⟨Z686,(R Z5355 u90 90),Z686,Z686⟩,⟨(R u126 Z1541 126),(R Z6554 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u12 Z2257 12),Z7282,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),Z5682,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1750,(R Z6829 u28 28),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7591 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4624,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1124,Z5860,Z1124,Z1124⟩,⟨(R u117 Z1909 117),Z6978,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7766 u28 28) u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u91 Z531 91),Z5013,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6262,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2115 121),(R Z7168 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨(R u7 Z719 7),(R Z5402 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1583,Z6650,Z1583,Z1583⟩,⟨Z2295,(R (R Z7360 u28 28) u116 116),Z2295,Z2295⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4271 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z998 84),Z5714,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u43 Z1773 43),Z6865,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2612 u116 116),Z7639,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z334,Z4674,Z334,Z334⟩,⟨(R u71 Z1158 71),(R Z5990 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z1963 104),Z7021,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2856,(R Z7806 u116 116),Z2856,Z2856⟩⟩,⟨⟨Z615,(R Z5198 u90 90),Z615,Z615⟩,⟨(R u91 Z1387 91),Z6366,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2183 u110 110),(R Z7217 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨Z758,Z5529,Z758,Z758⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6724,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u43 Z2402 43),(R Z7447 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3522⟩⟩,⟨⟨⟨Z194,Z4424,Z194,Z194⟩,⟨Z1044,Z5769,Z1044,Z1044⟩,⟨Z1822,(R Z6891 u28 28),Z1822,Z1822⟩,⟨Z2665,Z7684,Z2665,Z2665⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4724,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1202,Z6086,Z1202,Z1202⟩,⟨(R u71 Z2018 71),Z7064,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7838 u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z649,Z5285,Z649,Z649⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6454 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R u43 Z2215 43) u171 171),(R (R Z7255 u28 28) u116 116),(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z804,Z5592,Z804,Z804⟩,⟨(R Z1657 u128 128),(R Z6754 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2437,Z7483,Z2437,Z2437⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z809 u76 76),Z5606,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1672 1),Z6761,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2450 u107 107),(R Z7502 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4450,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,Z5776,Z1054,Z1054⟩,⟨Z1833,Z6897,Z1833,Z1833⟩,⟨Z2672,(R (R Z7695 u28 28) u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z418 65),Z4926,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),Z6118,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2057 104),Z7076,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u57 Z2939 57)⟩,⟨⟨Z654,Z5298,Z654,Z654⟩,⟨Z1481,(R Z6494 u28 28),Z1481,Z1481⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7266,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z871,Z5658,Z871,Z871⟩,⟨Z1726,(R Z6796 u28 28),Z1726,Z1726⟩,⟨(R u57 Z2509 57),(R Z7550 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z292,Z4510,Z292,Z292⟩,⟨Z1104,Z5837,Z1104,Z1104⟩,⟨Z1873,Z6934,Z1873,Z1873⟩,⟨(R u117 Z2758 117),(R (R Z7746 u28 28) u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z457,Z4989,Z457,Z457⟩,⟨(R u57 Z1242 57),Z6186,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2077 104),(R (R Z7135 u28 28) u116 116),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z700 u110 110),(R Z5361 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1555,Z6586,Z1555,Z1555⟩,⟨(R u12 Z2262 12),(R Z7297 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4228,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),Z5690,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1756,(R Z6841 u28 28),Z1756,Z1756⟩,⟨Z2576,Z7612,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z322 71),Z4643,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5868,Z1129,Z1129⟩,⟨Z1931,(R Z6994 u28 28),Z1931,Z1931⟩,⟨(R u126 Z2816 126),Z7778,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u12 Z551 12),Z5030,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u91 Z1372 91),(R Z6310 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2131 u107 107),Z7194,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u71 Z733 71),(R Z5410 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1589,(R Z6694 u116 116),Z1589,Z1589⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7408,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4305 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1007 84),Z5740,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1794,(R Z6879 u116 116),Z1794,Z1794⟩,⟨Z2632,(R Z7649 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z340 7),Z4688,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z6014,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z7038,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2863 117),Z7819,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z628,Z5239,Z628,Z628⟩,⟨(R u91 Z1392 91),Z6390,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u43 Z2190 43),Z7231,(R u43 Z2190 43),(R u43 Z2190 43)⟩,Z3211⟩,⟨⟨Z773,Z5544,Z773,Z773⟩,⟨Z1635,Z6735,Z1635,Z1635⟩,⟨Z2409,Z7457,Z2409,Z2409⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z5630,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z6772,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z7518,Z2454,Z2454⟩⟩,⟨⟨Z247,Z4463,Z247,Z247⟩,⟨(R u117 Z1067 117),Z5786,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z1845 104),Z6902,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2680,Z7712,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z427 65),Z4932,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,Z6134,Z1217,Z1217⟩,⟨(R u104 Z2062 104),Z7083,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5312,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1496 u125 125),Z6510,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u43 Z2250 43),Z7274,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4058 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z5665,Z884,Z884⟩,⟨Z1736,Z6811,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7568 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z296,Z4562,Z296,Z296⟩,⟨Z1110,Z5846,Z1110,Z1110⟩,⟨(R Z1895 u53 53),Z6942,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7752 u28 28) u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z484,Z4994,Z484,Z484⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6202,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u104 Z2081 104),Z7152,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z704 u110 110),(R Z5377 u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1563,Z6614,Z1563,Z1563⟩,⟨Z2285,(R Z7322 u28 28),Z2285,Z2285⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4246,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5695,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1760,Z6849,Z1760,Z1760⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7619,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z327 71),Z4654,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),Z5962,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7002,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z2848 u53 53),Z7783,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u12 Z559 12),Z5040,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u91 Z1376 91),Z6326,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7199,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z742 71),Z5519,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1594,Z6713,Z1594,Z1594⟩,⟨Z2336,Z7420,Z2336,Z2336⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4370,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),Z5750,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1814,Z6884,Z1814,Z1814⟩,⟨Z2656,Z7663,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z363 71),Z4703,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z6034,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z7046,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2868,Z7827,Z2868,Z2868⟩⟩,⟨⟨Z635,Z5250,Z635,Z635⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z6410 u28 28),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u43 Z2198 43),Z7242,(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z782,Z5575,Z782,Z782⟩,⟨Z1643,Z6745,Z1643,Z1643⟩,⟨(R u43 Z2418 43),Z7468,(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z5641,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z6779,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),(R Z7524 u28 28),(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩⟩,⟨⟨Z269,Z4486,Z269,Z269⟩,⟨Z1079,Z5820,Z1079,Z1079⟩,⟨(R u104 Z1851 104),Z6910,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2690 u20 20),Z7719,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z436,(R Z4947 u90 90),Z436,Z436⟩,⟨Z1222,Z6154,Z1222,Z1222⟩,⟨(R u104 Z2069 104),(R Z7097 u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u121 Z2951 121)⟩,⟨⟨Z680,(R Z5350 u90 90),Z680,Z680⟩,⟨(R u126 Z1530 126),(R Z6538 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2254,Z7279,Z2254,Z2254⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4102,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,Z5670,Z897,Z897⟩,⟨Z1744,(R Z6819 u28 28),Z1744,Z1744⟩,⟨(R u121 Z2547 121),(R Z7588 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4582,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1119,Z5854,Z1119,Z1119⟩,⟨Z1902,(R Z6957 u116 116),Z1902,Z1902⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7763 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4999,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1296,(R Z6226 u116 116),Z1296,Z1296⟩,⟨(R u57 Z2089 57),Z7157,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨(R u7 Z713 7),(R Z5395 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u91 Z1580 91),Z6638,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7349,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4262 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5705,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1764,Z6860,Z1764,Z1764⟩,⟨(R Z2608 u116 116),Z7631,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4667,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),Z5978,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z1954 104),Z7018,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2853 117),Z7799,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z599,Z5049,Z599,Z599⟩,⟨(R u91 Z1381 91),Z6354,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2166,Z7208,Z2166,Z2166⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u71 Z749 71),Z5525,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1603,Z6717,Z1603,Z1603⟩,⟨(R (R Z2345 u110 110) u125 125),Z7440,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3517⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4415,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5766,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1818,Z6888,Z1818,Z1818⟩,⟨(R Z2662 u116 116),Z7672,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4721,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1191,(R Z6062 u28 28),Z1191,Z1191⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7051 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2885,Z7831,Z2885,Z2885⟩⟩,⟨⟨Z644,Z5266,Z644,Z644⟩,⟨Z1459,(R Z6442 u116 116),Z1459,Z1459⟩,⟨(R u43 Z2209 43),(R Z7251 u28 28),(R u43 Z2209 43),(R u43 Z2209 43)⟩,Z3257⟩,⟨⟨Z798,Z5588,Z798,Z798⟩,⟨(R Z1654 u128 128),Z6750,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2430,Z7473,Z2430,Z2430⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),Z5653,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1713,Z6789,Z1713,Z1713⟩,⟨(R u104 Z2489 104),Z7532,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨Z288,Z4495,Z288,Z288⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5830,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1859,Z6918,Z1859,Z1859⟩,⟨(R u117 Z2748 117),(R Z7737 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u12 Z452 12),Z4977,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u84 Z1227 84),Z6170,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2073 104),(R Z7128 u28 28),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u121 Z2956 121)⟩,⟨⟨Z689,(R Z5356 u90 90),Z689,Z689⟩,⟨(R u126 Z1542 126),(R (R Z6562 u28 28) u116 116),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u12 Z2258 12),Z7287,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4116,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,Z5684,Z909,Z909⟩,⟨Z1752,Z6832,Z1752,Z1752⟩,⟨Z2560,(R Z7593 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z318 71),Z4628,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1125,Z5861,Z1125,Z1125⟩,⟨(R u117 Z1911 117),(R Z6980 u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z2809 126),(R Z7767 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5014,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6278,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2117 121),Z7169,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z720 7),(R Z5403 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u91 Z1584 91),Z6658,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2310,(R Z7375 u116 116),Z2310,Z2310⟩,Z3447⟩⟩,⟨⟨⟨Z87,(R Z4274 u90 90),Z87,Z87⟩,⟨(R u84 Z999 84),Z5715,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u43 Z1779 43),Z6866,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2613,(R Z7641 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),Z4675,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z5994,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z1966 104),Z7023,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2858,Z7812,Z2858,Z2858⟩⟩,⟨⟨Z620,(R Z5206 u90 90),Z620,Z620⟩,⟨(R u91 Z1388 91),Z6370,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2185 u110 110),Z7223,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u126 Z3204 126)⟩,⟨⟨Z761,Z5530,Z761,Z761⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6727,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2404,(R Z7449 u28 28),Z2404,Z2404⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4430,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),Z5771,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1826,Z6892,Z1826,Z1826⟩,⟨Z2667,(R Z7689 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z387,Z4729,Z387,Z387⟩,⟨(R Z1203 u20 20),(R Z6094 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2019 71),Z7068,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z7839,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z650,Z5286,Z650,Z650⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6462,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2242,Z7258,Z2242,Z2242⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z805 u76 76),Z5595,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1658 u128 128),Z6756,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2441,(R Z7484 u116 116),Z2441,Z2441⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3663,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z810 u76 76),Z5615,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1689 65),(R Z6762 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2451,Z7508,Z2451,Z2451⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4451,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1056 117),Z5777,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1834,Z6898,Z1834,Z1834⟩,⟨Z2674,Z7698,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z421 65),Z4927,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,Z6122,Z1210,Z1210⟩,⟨(R u104 Z2058 104),Z7078,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u57 Z2940 57)⟩,⟨⟨Z657,Z5301,Z657,Z657⟩,⟨Z1487,Z6498,Z1487,Z1487⟩,⟨(R u43 Z2247 43),Z7269,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3911 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z873,Z5660,Z873,Z873⟩,⟨Z1729,Z6802,Z1729,Z1729⟩,⟨(R u57 Z2521 57),Z7551,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z293,Z4531,Z293,Z293⟩,⟨Z1105,Z5841,Z1105,Z1105⟩,⟨Z1876,(R Z6936 u28 28),Z1876,Z1876⟩,⟨(R u117 Z2761 117),(R Z7748 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z459,Z4990,Z459,Z459⟩,⟨(R u57 Z1244 57),Z6190,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u104 Z2078 104),(R Z7136 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z701 u110 110),(R Z5371 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1556,Z6590,Z1556,Z1556⟩,⟨Z2279,Z7300,Z2279,Z2279⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4234,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z5691,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1757,(R Z6844 u28 28),Z1757,Z1757⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7614,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z324 71),Z4644,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5872,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6997 u28 28),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z2818 126),Z7779,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u12 Z553 12),Z5033,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u91 Z1373 91),Z6314,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2136,Z7195,Z2136,Z2136⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u71 Z736 71),(R Z5415 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u91 Z1590 91),Z6698,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7413 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),Z5741,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1797,Z6880,Z1797,Z1797⟩,⟨(R Z2634 u179 179),(R (R Z7650 u28 28) u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u7 Z342 7),Z4698,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z6022 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z7039,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2864 117),Z7820,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z629,Z5245,Z629,Z629⟩,⟨(R u91 Z1393 91),(R Z6394 u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u43 Z2194 43),Z7232,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3231⟩,⟨⟨Z774,Z5549,Z774,Z774⟩,⟨Z1637,(R Z6738 u28 28),Z1637,Z1637⟩,⟨(R u43 Z2412 43),Z7461,(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z5631,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z6773,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7519,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z262,Z4464,Z262,Z262⟩,⟨Z1070,Z5788,Z1070,Z1070⟩,⟨Z1846,Z6903,Z1846,Z1846⟩,⟨Z2683,Z7714,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z428 65),Z4935,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),Z6138,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 Z2064 104),Z7084,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5328 u90 90),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1497 u125 125),Z6518,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7275,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4060 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),Z5666,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1740,Z6814,Z1740,Z1740⟩,⟨(R u121 Z2541 121),(R Z7578 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z297,Z4570,Z297,Z297⟩,⟨Z1114,Z5850,Z1114,Z1114⟩,⟨(R Z1897 u53 53),Z6943,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7753 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4995,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6206,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u104 Z2082 104),Z7154,(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3018⟩,⟨⟨Z705,(R Z5380 u90 90),Z705,Z705⟩,⟨(R Z1574 u27 27),Z6618,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2289 u107 107),Z7339,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4247,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),Z5696,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1761,Z6852,Z1761,Z1761⟩,⟨Z2596,(R Z7628 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z328 71),Z4655,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),Z5966,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z7005,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z2850,Z7791,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z561 12),Z5041,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u91 Z1377 91),Z6334,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7200 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z745 71),Z5521,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1595,Z6714,Z1595,Z1595⟩,⟨Z2339,Z7427,Z2339,Z2339⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4374,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5752,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1815 u107 107),Z6885,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2658,(R Z7665 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4704,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1177,Z6046,Z1177,Z1177⟩,⟨(R u7 Z1997 7),Z7047,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2869,(R Z7828 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z637,Z5251,Z637,Z637⟩,⟨(R u84 Z1438 84),Z6418,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u43 Z2202 43),Z7244,(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3254⟩,⟨⟨Z787,Z5579,Z787,Z787⟩,⟨Z1644,(R Z6746 u116 116),Z1644,Z1644⟩,⟨(R u43 Z2420 43),Z7470,(R u43 Z2420 43),(R u43 Z2420 43)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z5645,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z6783 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z7527 u28 28),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z270,Z4491,Z270,Z270⟩,⟨Z1082,Z5821,Z1082,Z1082⟩,⟨Z1853,Z6911,Z1853,Z1853⟩,⟨(R Z2691 u20 20),(R Z7728 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z440,(R Z4950 u90 90),Z440,Z440⟩,⟨Z1223,Z6158,Z1223,Z1223⟩,⟨(R u104 Z2070 104),(R Z7108 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u121 Z2952 121)⟩,⟨⟨Z683,(R Z5352 u90 90),Z683,Z683⟩,⟨(R u126 Z1535 126),(R Z6542 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u12 Z2255 12),Z7280,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4103,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),Z5680,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1746,Z6822,Z1746,Z1746⟩,⟨(R u121 Z2548 121),(R Z7589 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4583,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,Z5855,Z1121,Z1121⟩,⟨(R u117 Z1903 117),(R Z6961 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7764 u28 28) u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5000,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6230,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7159,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z714 7),(R Z5396 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1581,Z6642,Z1581,Z1581⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7358 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4266 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z958 91),Z5707,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1765,(R Z6861 u116 116),Z1765,Z1765⟩,⟨(R Z2610 u116 116),(R Z7633 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4668,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z5982,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z7019,Z1957,Z1957⟩,⟨(R u117 Z2854 117),(R Z7801 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z603,Z5054,Z603,Z603⟩,⟨(R u91 Z1384 91),Z6358,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2171,Z7209,Z2171,Z2171⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 Z751 71),Z5526,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,Z6719,Z1606,Z1606⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7445 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3519⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4416,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5767,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1820,Z6889,Z1820,Z1820⟩,⟨(R Z2663 u116 116),Z7674,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4722,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,Z6074,Z1196,Z1196⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7054,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7832 u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z646,Z5270,Z646,Z646⟩,⟨Z1461,Z6446,Z1461,Z1461⟩,⟨(R (R u43 Z2210 43) u171 171),(R Z7253 u28 28),(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z799,Z5590,Z799,Z799⟩,⟨(R Z1655 u128 128),Z6751,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2431,Z7475,Z2431,Z2431⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,Z5655,Z859,Z859⟩,⟨Z1718,Z6790,Z1718,Z1718⟩,⟨(R u104 Z2498 104),Z7535,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z289,Z4504,Z289,Z289⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5831,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1862 104),(R Z6922 u28 28),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u117 Z2749 117),(R (R Z7739 u28 28) u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u12 Z453 12),Z4979,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1228,Z6174,Z1228,Z1228⟩,⟨(R u104 Z2074 104),(R Z7130 u28 28),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u121 Z2957 121)⟩,⟨⟨Z690,(R Z5357 u90 90),Z690,Z690⟩,⟨(R u126 Z1546 126),(R Z6566 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2259,(R Z7288 u116 116),Z2259,Z2259⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4208,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z915 u90 90),Z5685,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1753,Z6835,Z1753,Z1753⟩,⟨Z2563,(R Z7594 u28 28),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z319 71),Z4631,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1126,Z5862,Z1126,Z1126⟩,⟨(R u117 Z1914 117),Z6988,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z2812 126),(R (R Z7768 u28 28) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u12 Z547 12),Z5016,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1368 91),(R Z6286 u116 116),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2119 121),(R Z7170 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z722 7),(R Z5405 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u91 Z1585 91),(R Z6666 u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2313,Z7377,Z2313,Z2313⟩,Z3470⟩⟩,⟨⟨⟨Z88,(R Z4276 u90 90),Z88,Z88⟩,⟨(R u84 Z1001 84),Z5730,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u43 Z1782 43),(R Z6867 u116 116),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2619,(R Z7644 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z336 7),Z4685,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z5998,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1969,Z7031,Z1969,Z1969⟩,⟨Z2859,(R Z7813 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z621,Z5223,Z621,Z621⟩,⟨(R u91 Z1389 91),Z6374,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2186,Z7224,Z2186,Z2186⟩,(R u126 Z3206 126)⟩,⟨⟨(R u12 Z770 12),Z5536,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6729 u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u43 Z2406 43),(R Z7450 u28 28),(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4438,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u53 53),Z5772,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1827,Z6893,Z1827,Z1827⟩,⟨Z2668,(R Z7690 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z392 1),Z4730,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),Z6102,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2021 71),(R Z7072 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u104 Z2914 104),(R Z7849 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z651,Z5287,Z651,Z651⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6466,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2243 43),Z7261,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z806 u76 76),Z5596,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1659,Z6757,Z1659,Z1659⟩,⟨Z2443,Z7485,Z2443,Z2443⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39689 ok39689)
