import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s27010 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136347495432203) (lf 286725) (lf 286725)) (node (lf 774711505958748292) (lf 136347495727162) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99740291179273090748661770) (lf 675614714117668872) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974931)) (node (node (lf 1155211) (lf 8855211866882985787432) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 137998776573974) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670224) (lf 8560181037701221892104) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3416479)) (node (node (lf 14161207443) (lf 819749694074175532) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161703) (lf 137998776008726) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120967257) (lf 720658406972850198) (lf 8120967257) (lf 8120967257)) (lf 3391829)) (node (node (lf 88521223397517) (lf 9150548929844295155764) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362575905) (lf 138001460478000) (lf 4362575905) (lf 4362575905)) (node (lf 16577847529) (lf 999906875724562480) (lf 16577847529) (lf 16577847529)) (lf 774711497837576199))) (node (node (node (lf 1597575) (lf 756690503600504860) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 1117010363385823296) (lf 12282355879) (lf 12282355879)) (node (lf 114912724082885) (lf 6272613635771236352008) (lf 114912724082885) (lf 114912724082885)) (lf 1728691)) (node (node (lf 7527046286980976582794) (lf 7822239234749645635624) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 1130494775062216712) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237781) (lf 7231790286609372577804) (lf 121510599237781) (lf 121510599237781)) (lf 3293463)) (node (node (lf 1237015) (lf 94564040310828) (lf 1237015) (lf 1237015)) (node (lf 450601) (lf 1130514567479771162) (lf 450601) (lf 450601)) (node (lf 1558297154224275482) (lf 7674701301061115166742) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375461)) (node (node (lf 6375596055) (lf 100062672142390) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1130534361105285182) (lf 1613893) (lf 1613893)) (node (lf 1108016365787725990) (lf 8781623061066245931070) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 94561892663303))) (node (node (node (lf 9463472261) (lf 819740900799725596) (lf 9463472261) (lf 9463472261)) (node (lf 7046766629) (lf 1117004865827717196) (lf 7046766629) (lf 7046766629)) (node (lf 5436465227) (lf 7010510420318724866056) (lf 5436465227) (lf 5436465227)) (lf 2040055)) (node (node (lf 1433735) (lf 1008898681950699560) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 1130488178260787212) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441748167) (lf 7674539165976971395084) (lf 119311441748167) (lf 119311441748167)) (lf 3424553)) (node (node (lf 188425) (lf 94564711612460) (lf 188425) (lf 188425)) (node (lf 11584834534455804051498) (lf 1130525562998865952) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15034212566) (lf 738678303040503840) (lf 15034212566) (lf 15034212566)) (lf 3408241)) (node (node (lf 1335331) (lf 9150503894947532996662) (lf 1335331) (lf 1335331)) (node (lf 14430101703) (lf 1130534361910591562) (lf 14430101703) (lf 14430101703)) (node (lf 136355549880488) (lf 8781623070961850581072) (lf 136355549880488) (lf 136355549880488)) (lf 98965375500340))) (node (node (node (lf 1368199) (lf 1080949679992602652) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 8855446079352376918102) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 999873890375565320) (lf 16040714443) (lf 16040714443)) (lf 1941725)) (node (node (lf 10805715085) (lf 1080956277062582312) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 1130491477332590612) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 7969669061156398088212) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 50031738707987) (lf 1116991671687921716) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592315) (lf 1130512369261789222) (lf 4362592315) (lf 4362592315)) (node (lf 1013431976714764448) (lf 999889283538354212) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375485)) (node (node (lf 15235113123) (lf 6711410746) (lf 15235113123) (lf 15235113123)) (node (lf 5973254153) (lf 7453115184498247565320) (lf 5973254153) (lf 5973254153)) (lf 16175194287) (lf 123154631229498)))) (node (node (node (node (lf 286739) (lf 1117010364661170262) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 954875276826345536) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 7453160220494521352200) (lf 927853687049044106) (lf 927853687049044106)) (lf 13651122103079349665842)) (node (node (lf 1155085) (lf 810740296198815784) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 138000118751274) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 8191291192222633558024) (lf 6107619411) (lf 6107619411)) (lf 3178765)) (node (node (lf 5704687637) (lf 9150404810258172526636) (lf 5704687637) (lf 5704687637)) (node (lf 135801968320663) (lf 1130517865746268182) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 7969714098252183502870) (lf 136904298930391) (lf 136904298930391)) (lf 3359063)) (node (node (lf 990879889489084564) (lf 1008905279691817012) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033730115) (lf 138002668585008) (lf 5033730115) (lf 5033730115)) (node (lf 15637995687) (lf 1071975465952673840) (lf 15637995687) (lf 15637995687)) (lf 819747500218302504))) (node (node (node (lf 1335443) (lf 774704901707366428) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 136347495645248) (lf 2751782949) (lf 2751782949)) (node (lf 130305886871693) (lf 7305631303900850290696) (lf 130305886871693) (lf 130305886871693)) (lf 958549)) (node (node (lf 253963) (lf 819747498272145448) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 1130511267736879112) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 7969660049559096819724) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3522845)) (node (node (lf 118209782145171) (lf 1080958476085624876) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120705077) (lf 1130531060154433562) (lf 8120705077) (lf 8120705077)) (node (lf 14832804045) (lf 7453367393773962166294) (lf 14832804045) (lf 14832804045)) (lf 3506533)) (node (node (lf 4362346525) (lf 954863182198341686) (lf 4362346525) (lf 4362346525)) (node (lf 55531042086981) (lf 1130525565414785092) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584161893) (lf 8191246189211708604484) (lf 7584161893) (lf 7584161893)) (lf 94564040146951))) (node (node (node (lf 10000375941) (lf 954848888547131420) (lf 10000375941) (lf 10000375941)) (node (lf 7046766601) (lf 9150666036628746534988) (lf 7046766601) (lf 7046766601)) (node (lf 5302214727) (lf 8191102041038283653128) (lf 5302214727) (lf 5302214727)) (lf 2023607)) (node (node (lf 1187857) (lf 1116985074618204200) (lf 1187857) (lf 1187857)) (node (lf 62126769446953) (lf 1130496974353940492) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415303) (lf 7453205258689818394636) (lf 135804250415303) (lf 135804250415303)) (lf 3522861)) (node (node (lf 270357) (lf 9150593961442522431532) (lf 270357) (lf 270357)) (node (lf 4362575931) (lf 1130496975964553252) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 7969849211738563002400) (lf 1843297) (lf 1843297)) (lf 3506545)) (node (node (lf 3422871587) (lf 9150539923744552026166) (lf 3422871587) (lf 3422871587)) (node (lf 7047012421) (lf 1130531064717836382) (lf 7047012421) (lf 7047012421)) (lf 1630363545429098570) (lf 100059853537291))) (node (node (node (lf 335881) (lf 1008892085552283676) (lf 335881) (lf 335881)) (node (lf 58827831861283) (lf 1080987063388209242) (lf 58827831861283) (lf 58827831861283)) (node (lf 1712209) (lf 7453340364479616499720) (lf 1712209) (lf 1712209)) (lf 7449862207)) (node (node (lf 14027071633) (lf 8855446054063609479208) (lf 14027071633) (lf 14027071633)) (node (lf 3557072917) (lf 137998641790996) (lf 3557072917) (lf 3557072917)) (node (lf 6510288983) (lf 7453178241490100633620) (lf 6510288983) (lf 6510288983)) (lf 3293511)) (node (node (lf 85232590957989897410068490) (lf 98962086821940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341791) (lf 1130525563401519142) (lf 4228341791) (lf 4228341791)) (node (lf 1859683) (lf 7231979452087373643814) (lf 1859683) (lf 1859683)) (lf 3473789)) (node (node (lf 55528894308389) (lf 112156226453562) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047094281) (lf 5682263782215928414216) (lf 7047094281) (lf 7047094281)) (lf 62129856913457) (lf 112159246352448)))) (node (node (node (node (lf 1106053) (lf 1117015861950873696) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 1117004865827602496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113263322349706) (lf 8559964864919107715080) (lf 113263322349706) (lf 113263322349706)) (lf 2023651)) (node (node (lf 81000834017446539126980612) (lf 8264952085320225423400) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 138003608412254) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 5534689831825006821388) (lf 14430134467) (lf 14430134467)) (lf 3162383)) (node (node (lf 99516339626117) (lf 963864884029112364) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986125593821334) (lf 1130491477735243802) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117015867454570708) (lf 7969741119849947774998) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3440987)) (node (node (lf 2214846491) (lf 1116991671688314932) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 138004682096688) (lf 14161584323) (lf 14161584323)) (node (lf 16577847495) (lf 8560172060188781084734) (lf 16577847495) (lf 16577847495)) (lf 92368305389608))) (node (node (node (lf 1089541) (lf 8855211860285916020764) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 7114358848) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886822541) (lf 8560009900915381501960) (lf 130305886822541) (lf 130305886822541)) (lf 2007221)) (node (node (lf 647215) (lf 92365017006120) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 1130522262853320712) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 7231799293808627335180) (lf 52232775721031) (lf 52232775721031)) (lf 3195173)) (node (node (lf 117659959222406) (lf 7896161321232462676012) (lf 117659959222406) (lf 117659959222406)) (node (lf 991297) (lf 1130496975696117792) (lf 991297) (lf 991297)) (node (lf 53332690034775) (lf 7674755344256643710998) (lf 53332690034775) (lf 53332690034775)) (lf 3391851)) (node (node (lf 6510092321) (lf 100062269538358) (lf 6510092321) (lf 6510092321)) (node (lf 112163408068740) (lf 1130522267014070342) (lf 112163408068740) (lf 112163408068740)) (node (lf 8121098345) (lf 8560226106682844512324) (lf 8121098345) (lf 8121098345)) (lf 98965106720820))) (node (node (node (lf 13221666949) (lf 1080949679992553500) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 9150593983432754987092) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449731143) (lf 7453250292487068925960) (lf 7449731143) (lf 7449731143)) (lf 136905775456473)) (node (node (lf 5435957261) (lf 954855486690852904) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 1130514566540247052) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976631447) (lf 7010528436916257636364) (lf 122609976631447) (lf 122609976631447)) (lf 3309873)) (node (node (lf 270345) (lf 1080958476085968940) (lf 270345) (lf 270345)) (node (lf 4362575925) (lf 1130514568150859812) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457315872) (lf 8560262115688654241824) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375481)) (node (node (lf 11208532131) (lf 1080963973644058678) (lf 11208532131) (lf 11208532131)) (node (lf 5436399625) (lf 5534653800828964536328) (lf 5436399625) (lf 5436399625)) (lf 16175177901) (lf 1116992772206690358))) (node (node (node (lf 756683911430455428) (lf 774711498777133096) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267569981440010) (lf 136347495776346) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7584096337) (lf 7453367386077380771848) (lf 7584096337) (lf 7584096337)) (lf 210014103650366)) (node (node (lf 3422773267) (lf 1116985074618548264) (lf 3422773267) (lf 3422773267)) (node (lf 134152566751380) (lf 1130517865612050452) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120901719) (lf 7231844334202947633172) (lf 8120901719) (lf 8120901719)) (lf 3195211)) (node (node (lf 1286173) (lf 1080962874132135988) (lf 1286173) (lf 1286173)) (node (lf 1564846) (lf 1130511270018580522) (lf 1564846) (lf 1564846)) (node (lf 57731139018789) (lf 7305766430581369323562) (lf 57731139018789) (lf 57731139018789)) (lf 3383707)) (node (node (lf 95119098552483) (lf 116554944118842) (lf 95119098552483) (lf 95119098552483)) (node (lf 12101532535098593280008) (lf 7305577260705321746440) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 1657386792662138928) (lf 9060515904)))) (node (node (node (node (lf 1597573) (lf 136348770959466) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 116555346772032) (lf 11745435815) (lf 11745435815)) (node (lf 42336231399437) (lf 6272586614173472079880) (lf 42336231399437) (lf 42336231399437)) (lf 2056403)) (node (node (lf 112711552966797) (lf 9150395800859894513704) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 1130485978969063432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623812) (lf 6124985642184786214924) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3293455)) (node (node (lf 810733704834072708) (lf 1116987273641410604) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 450613) (lf 137999044444186) (lf 450613) (lf 450613)) (node (lf 52232909905995) (lf 882787994900496406) (lf 52232909905995) (lf 52232909905995)) (lf 3408225)) (node (node (lf 2080595991) (lf 954863182198292534) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 1130517868430622782) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365787955398) (lf 8560199081786545356862) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 92368305733672))) (node (node (node (lf 4630585349) (lf 9150395794262824747036) (lf 4630585349) (lf 4630585349)) (node (lf 3288670245) (lf 136347495776320) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 7010501413119470108680) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121147447)) (node (node (lf 1433745) (lf 918826688061112360) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 666609718516678668) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 7010456379322219577356) (lf 52232641372183) (lf 52232641372183)) (lf 3227943)) (node (node (lf 5972877333) (lf 963864884968865836) (lf 5972877333) (lf 5972877333)) (node (lf 33539064422427) (lf 1130512368859136032) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087639) (lf 7305631313796454940698) (lf 6376087639) (lf 6376087639)) (lf 3285391)) (node (node (lf 123156108116112) (lf 7822338321638029361206) (lf 123156108116112) (lf 123156108116112)) (node (lf 1630279) (lf 1130517869235929162) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 8560226107782356140102) (lf 16712081641) (lf 16712081641)) (lf 98965375369268))) (node (node (node (lf 319495) (lf 963856087936139292) (lf 319495) (lf 319495)) (node (lf 1044928033423917192) (lf 9150666041026793046100) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14966989007) (lf 891787497708060680) (lf 14966989007) (lf 14966989007)) (lf 136905574121688)) (node (node (lf 3288604689) (lf 963862685274521640) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 1130531059214909452) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 5903633724897170210836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359035)) (node (node (lf 1269787) (lf 9150404814656219037748) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 1130496976098770982) (lf 4094074909) (lf 4094074909)) (node (lf 123710025113761) (lf 855774093315014692) (lf 123710025113761) (lf 123710025113761)) (lf 3473785)) (node (node (lf 11476983971) (lf 112155286831162) (lf 11476983971) (lf 11476983971)) (node (lf 5973352517) (lf 6272523563778688778248) (lf 5973352517) (lf 5973352517)) (lf 7584211051) (lf 112155286781959))) (node (node (node (lf 106507) (lf 774711500924616744) (lf 106507) (lf 106507)) (node (lf 95668988559498) (lf 1117024657037197412) (lf 95668988559498) (lf 95668988559498)) (node (lf 132505178579089) (lf 8560172030501967134728) (lf 132505178579089) (lf 132505178579089)) (lf 3227907)) (node (node (lf 12013707411) (lf 810742496966901804) (lf 12013707411) (lf 12013707411)) (node (lf 4228309031) (lf 1130491477466808342) (lf 4228309031) (lf 4228309031)) (node (lf 729173) (lf 7969759133148945661972) (lf 729173) (lf 729173)) (lf 3391821)) (node (node (lf 15944730714125) (lf 954862084163272756) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592305) (lf 1130522265135022122) (lf 4362592305) (lf 4362592305)) (node (lf 13134604255219358924836) (lf 8781505956480817807402) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 810733704162213916)) (node (node (lf 95119098552453) (lf 123151745499194) (lf 95119098552453) (lf 95119098552453)) (node (lf 58829979623499) (lf 5682272789415183171592) (lf 58829979623499) (lf 58829979623499)) (lf 132507124990160) (lf 131948912050183))))) (node (node (node (node (node (lf 155659) (lf 136348770959424) (lf 155659) (lf 155659)) (node (lf 810740302977712260) (lf 131948912394298) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 99740291233317385855918090) (lf 7010438362724686807048) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 811091)) (node (node (lf 1269899) (lf 9150359772062875484200) (lf 1269899) (lf 1269899)) (node (lf 33538124898341) (lf 137999045009434) (lf 33538124898341) (lf 33538124898341)) (node (lf 1080987069898653840) (lf 7674755336560062316552) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3449251)) (node (node (lf 12013756563) (lf 819749694476828716) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 1130507970141470742) (lf 105015642841255) (lf 105015642841255)) (node (lf 991321) (lf 7010483406417541988374) (lf 991321) (lf 991321)) (lf 3424597)) (node (node (lf 86322065875085) (lf 98963160776756) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362477601) (lf 138001863180336) (lf 4362477601) (lf 4362477601)) (node (lf 16040927431) (lf 1071964470836232240) (lf 16040927431) (lf 16040927431)) (lf 774711497837576203))) (node (node (node (lf 1204363) (lf 8264898035527627112476) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 123151745499200) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130306155323595) (lf 720650710391455752) (lf 130306155323595) (lf 130306155323595)) (lf 9224480056518695862450)) (node (node (lf 7527046286980775231620) (lf 7896026211044618059816) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 1130496974085505032) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 7305577262904345001996) (lf 119311307415701) (lf 119311307415701)) (lf 3195163)) (node (node (lf 5838725143) (lf 1008900880973955116) (lf 5838725143) (lf 5838725143)) (node (lf 8120623145) (lf 1130517866014703642) (lf 8120623145) (lf 8120623145)) (node (lf 15101305045) (lf 7969849206241004863510) (lf 15101305045) (lf 15101305045)) (lf 3391845)) (node (node (lf 6375858207) (lf 1080963973643714614) (lf 6375858207) (lf 6375858207)) (node (lf 5704884293) (lf 1130512371275055172) (lf 5704884293) (lf 5704884293)) (node (lf 1108016365385072806) (lf 8781695118660283990078) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 94567328596012))) (node (node (node (lf 10000343173) (lf 9150404801462079504412) (lf 10000343173) (lf 10000343173)) (node (lf 3288670217) (lf 9150593979034708475980) (lf 3288670217) (lf 3288670217)) (node (lf 5436465223) (lf 7231871349203642138632) (lf 5436465223) (lf 5436465223)) (lf 16712130775)) (node (node (lf 1695879) (lf 92365688143912) (lf 1695879) (lf 1695879)) (node (lf 62125695672361) (lf 1130491476795719692) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748119) (lf 7010483400919983849484) (lf 119311441748119) (lf 119311441748119)) (lf 3195179)) (node (node (lf 5972877321) (lf 94565114265644) (lf 5972877321) (lf 5972877321)) (node (lf 11584834534455804051482) (lf 1130531060557086752) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15034212558) (lf 972865486348222496) (lf 15034212558) (lf 15034212558)) (lf 3441009)) (node (node (lf 2617548835) (lf 7896161326730020814902) (lf 2617548835) (lf 2617548835)) (node (lf 963883583311200390) (lf 1130525566220091472) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61030076801099) (lf 8560289168072744091736) (lf 61030076801099) (lf 61030076801099)) (lf 1116991672695062580))) (node (node (node (lf 1630343) (lf 1116978477548437532) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 9150593984532266614870) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 1071931485487235080) (lf 14966972615) (lf 14966972615)) (lf 137455329968348)) (node (node (lf 14026940557) (lf 1116985074618417192) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 1130493676355878932) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 7010456383720266088468) (lf 53332287348821) (lf 53332287348821)) (lf 3547567)) (node (node (lf 85231410240267290920763402) (lf 918833285130879028) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592311) (lf 1130514568285077542) (lf 4362592311) (lf 4362592311)) (node (lf 1013431976714698912) (lf 7453250308979743342630) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391869)) (node (node (lf 1351717) (lf 7114063930) (lf 1351717) (lf 1351717)) (node (lf 7046995977) (lf 7674476113383164837896) (lf 7046995977) (lf 7046995977)) (lf 131957436039342) (lf 7114014727)))) (node (node (node (node (lf 548883) (lf 7114276871) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1008918473160097856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927853687049044106) (lf 7674521149379438624776) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056437)) (node (node (lf 42334217805837) (lf 7822230227550390878248) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068316686594672508964) (lf 16845283376) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14430150867) (lf 8560226073697495678984) (lf 14430150867) (lf 14430150867)) (lf 3195149)) (node (node (lf 99516339626131) (lf 94562295431212) (lf 99516339626131) (lf 99516339626131)) (node (lf 855784546461073558) (lf 1130522263792844822) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136904298930389) (lf 8191075027137100775446) (lf 136904298930389) (lf 136904298930389)) (lf 3424599)) (node (node (lf 990879889489084556) (lf 9150593965840568942644) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033746499) (lf 138003205521456) (lf 5033746499) (lf 5033746499)) (node (lf 16040878279) (lf 7305793463174249873470) (lf 16040878279) (lf 16040878279)) (lf 92368036905000))) (node (node (node (lf 1597587) (lf 774704902110019612) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 123152416636992) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323589) (lf 7674566185375712411656) (lf 130306155323589) (lf 130306155323589)) (lf 958517)) (node (node (lf 253959) (lf 8855256902879259574312) (lf 253959) (lf 253959)) (node (lf 7449468971) (lf 1130512367248523272) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 8191020978444014092300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178785)) (node (node (lf 100065692762246) (lf 1116987273641459756) (lf 100065692762246) (lf 100065692762246)) (node (lf 434217) (lf 1130534358689366042) (lf 434217) (lf 434217)) (node (lf 14832803997) (lf 7674728322658879438870) (lf 14832803997) (lf 14832803997)) (lf 3539301)) (node (node (lf 6509830173) (lf 963870381587300406) (lf 6509830173) (lf 6509830173)) (node (lf 117111747289283) (lf 1130534361507938372) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454227497) (lf 8560181070686570725444) (lf 62129454227497) (lf 62129454227497)) (lf 94567060422700))) (node (node (node (lf 11074117765) (lf 85767947239452) (lf 11074117765) (lf 11074117765)) (node (lf 89464347790445215167578120) (lf 8265105231896812109908) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 6375989323) (lf 765686706665242632) (lf 6375989323) (lf 6375989323)) (lf 16577650871)) (node (node (lf 1140957193) (lf 7822338313941447966760) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446929) (lf 137998104920076) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441649815) (lf 7674566187574735667212) (lf 119311441649815) (lf 119311441649815)) (lf 3178801)) (node (node (lf 172041) (lf 94565114347564) (lf 172041) (lf 172041)) (node (lf 4094124085) (lf 137999715532836) (lf 4094124085) (lf 4094124085)) (node (lf 53332689952801) (lf 8560145022098342395936) (lf 53332689952801) (lf 53332689952801)) (lf 3359091)) (node (node (lf 6644097059) (lf 9150548930943806783542) (lf 6644097059) (lf 6644097059)) (node (lf 4765294601) (lf 1130534363252768862) (lf 4765294601) (lf 4765294601)) (lf 1630363545429098538) (lf 100064886784054))) (node (node (node (lf 92918464454789) (lf 1116978477548781596) (lf 92918464454789) (lf 92918464454789)) (node (lf 90067113590792198824411146) (lf 1117015860944044122) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223437) (lf 7674701293364533772296) (lf 6510223437) (lf 6510223437)) (lf 210014640652382)) (node (node (lf 1204243) (lf 9150593959243499175976) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 1130507970007253012) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288983) (lf 7674539170375017906196) (lf 6510288983) (lf 6510288983)) (lf 3408201)) (node (node (lf 10470252682) (lf 1008905279020466228) (lf 10470252682) (lf 10470252682)) (node (lf 96111964126363120197550110) (lf 1130534359494672422) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 7969849215037097885734) (lf 7181475939) (lf 7181475939)) (lf 3506557)) (node (node (lf 55528894341157) (lf 112157300195386) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159817) (lf 5903624711100845686792) (lf 7047159817) (lf 7047159817)) (lf 62129856716849) (lf 116557292929088)))) (node (node (node (node (lf 1138821) (lf 1117015862219309152) (lf 1138821) (lf 1138821)) (node (lf 100616656707747) (lf 963886874261880896) (lf 100616656707747) (lf 100616656707747)) (node (lf 1679437) (lf 5903651732698609958920) (lf 1679437) (lf 1679437)) (lf 2023635)) (node (node (lf 95118293082253) (lf 810740298614734888) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119165653132) (lf 138004682154094) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134419) (lf 5682263784414951669772) (lf 14430134419) (lf 14430134419)) (lf 3211535)) (node (node (lf 117108525670533) (lf 94564040261676) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 1130493676758532122) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136354006221012) (lf 7453250300183650320406) (lf 136354006221012) (lf 136354006221012)) (lf 3277151)) (node (node (lf 2214846487) (lf 9150666023434607001652) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 1130511271360757822) (lf 15235326147) (lf 15235326147)) (node (lf 16577847463) (lf 7674737351848366751806) (lf 16577847463) (lf 16577847463)) (lf 1008898684568207400))) (node (node (node (lf 872488965) (lf 9150359765465805717532) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 131948912345152) (lf 2751782921) (lf 2751782921)) (node (lf 8707854109071898132676) (lf 6125057697579801018376) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023543)) (node (node (lf 81605370723245044590002182) (lf 92366090747944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1130525561388253192) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 7453160222693544607756) (lf 48934106488855) (lf 48934106488855)) (lf 3309861)) (node (node (lf 2214780949) (lf 954857685714108460) (lf 2214780949) (lf 2214780949)) (node (lf 991273) (lf 137999447097376) (lf 991273) (lf 991273)) (node (lf 6510338139) (lf 8560262110191096102934) (lf 6510338139) (lf 6510338139)) (lf 3441003)) (node (node (lf 87046201075363972919820304) (lf 100062672191542) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 116561454579844) (lf 1130525565549002822) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584161833) (lf 8560262135479863541828) (lf 7584161833) (lf 7584161833)) (lf 98965375156276))) (node (node (node (lf 13221798021) (lf 1116978477548388380) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 1080980466318475348) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449862223) (lf 8191120055436793167880) (lf 7449862223) (lf 7449862223)) (lf 136905708437736)) (node (node (lf 2214731785) (lf 954855487093506088) (lf 2214731785) (lf 2214731785)) (node (lf 91882494649641645491191824) (lf 1130517865075179532) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 118211661586583) (lf 7969759128750899150860) (lf 118211661586583) (lf 118211661586583)) (lf 3424565)) (node (node (lf 5972959241) (lf 9150666019036560490540) (lf 5972959241) (lf 5972959241)) (node (lf 4362575917) (lf 1130517866685792292) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401054597152) (lf 747687701318516772) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408249)) (node (node (lf 11476967587) (lf 1116992771199893558) (lf 11476967587) (lf 11476967587)) (node (lf 7047159879) (lf 5682227753418909384712) (lf 7047159879) (lf 7047159879)) (lf 15906480301) (lf 1116992772475125814))) (node (node (node (lf 92368171745412) (lf 774711499179786280) (lf 92368171745412) (lf 92368171745412)) (node (lf 783720904639398026) (lf 1117015860944126048) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553901350691461298487312) (lf 7674728314962298044424) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3187075)) (node (node (lf 5570256915) (lf 9150666016837537234984) (lf 5570256915) (lf 5570256915)) (node (lf 1098977826827436180) (lf 1130525562193559572) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288981) (lf 7305631310497920057364) (lf 6510288981) (lf 6510288981)) (lf 3244363)) (node (node (lf 18143888236565) (lf 1116991671687970868) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819284142) (lf 1130512369530224682) (lf 12819284142) (lf 12819284142)) (node (lf 13134604255219359170628) (lf 7453340383171314171946) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3408255)) (node (node (lf 99517145063587) (lf 116555346772026) (lf 99517145063587) (lf 99517145063587)) (node (lf 1663051) (lf 7674512142180183867400) (lf 1663051) (lf 1663051)) (lf 1657386792259289136) (lf 9328951360)))) (node (node (node (node (lf 1138823) (lf 1117024658312331376) (lf 1138823) (lf 1138823)) (node (lf 12282306727) (lf 1080980466318344256) (lf 12282306727) (lf 12282306727)) (node (lf 44535388872717) (lf 7010456377123196321800) (lf 44535388872717) (lf 44535388872717)) (lf 2056371)) (node (node (lf 6346382602072256233604) (lf 819747495050919976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129753983254668) (lf 1130488177992351752) (lf 129753983254668) (lf 129753983254668)) (node (lf 12544308436063486623764) (lf 6272559594774731063308) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3326223)) (node (node (lf 954848892909928580) (lf 918828887084367916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120623157) (lf 1130507970409906202) (lf 8120623157) (lf 8120623157)) (node (lf 52232909840411) (lf 936831191234248726) (lf 52232909840411) (lf 52232909840411)) (lf 3440993)) (node (node (lf 4228112411) (lf 963870381587251254) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1130522266477199422) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787955366) (lf 7969930293024530235454) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 1080956277062172679))) (node (node (node (lf 1409392645) (lf 819740897981153308) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 1117024657037197376) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 7231862342004387381256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974935)) (node (node (lf 1695889) (lf 954855485616947240) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 1103463281961631756) (lf 16040452263) (lf 16040452263)) (node (lf 65426780905495) (lf 7231817308207136849932) (lf 65426780905495) (lf 65426780905495)) (lf 3260711)) (node (node (lf 2214780937) (lf 963864885371519020) (lf 2214780937) (lf 2214780937)) (node (lf 34638576115739) (lf 1130514567882424352) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376087631) (lf 7453205266386399789082) (lf 6376087631) (lf 6376087631)) (lf 3309935)) (node (node (lf 15033704604) (lf 918834385582129206) (lf 15033704604) (lf 15033704604)) (node (lf 12027664488512300269574) (lf 1130522267282505802) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145129) (lf 8560262136579375169606) (lf 16175145129) (lf 16175145129)) (lf 1008905281637974068))) (node (node (node (lf 581639) (lf 85767947288604) (lf 581639) (lf 581639)) (node (lf 1044928033423917192) (lf 1080981565830021206) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040730831) (lf 909801896485978120) (lf 16040730831) (lf 16040730831)) (lf 25502318652)) (node (node (lf 5436088337) (lf 8265105207707556298792) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 1130534357749841932) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 7010438369321756573716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391803)) (node (node (lf 50029859676187) (lf 98960341942324) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094009373) (lf 137999849750566) (lf 4094009373) (lf 4094009373)) (node (lf 123709890896033) (lf 882795691481890852) (lf 123709890896033) (lf 123709890896033)) (lf 3506553)) (node (node (lf 12013854883) (lf 116553870213178) (lf 12013854883) (lf 12013854883)) (node (lf 7047094341) (lf 630578717843881992) (lf 7047094341) (lf 7047094341)) (lf 7449960527) (lf 6040272903))) (node (node (node (lf 221195) (lf 8264916056523206393896) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 1117024657037197418) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670284) (lf 7674737322161552801800) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3252619)) (node (node (lf 14161191059) (lf 8264952087519248678956) (lf 14161191059) (lf 14161191059)) (node (lf 4228309015) (lf 1130493676490096662) (lf 4228309015) (lf 4228309015)) (node (lf 8120901717) (lf 936830091722620948) (lf 8120901717) (lf 8120901717)) (lf 3457357)) (node (node (lf 18143888187405) (lf 9150539922645040398388) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592289) (lf 1130525563669954602) (lf 4362592289) (lf 4362592289)) (node (lf 16040927459) (lf 972881979022753840) (lf 16040927459) (lf 16040927459)) (lf 85766202163207)) (node (node (lf 99517145063557) (lf 7114276922) (lf 99517145063557) (lf 99517145063557)) (node (lf 58829979639883) (lf 5903633718300100444168) (lf 58829979639883) (lf 58829979639883)) (lf 132507124957392) (lf 131950455947328))))) (node (node (node (node (node (lf 286731) (lf 1117004867103031372) (lf 286731) (lf 286731)) (node (lf 810742502000967812) (lf 136347495776314) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291233317385788735498) (lf 7231799291609604079624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 811059)) (node (node (lf 1400971) (lf 6715425583125804515368) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 137999447662624) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 8191264170624869285896) (lf 5839167571) (lf 5839167571)) (lf 3482023)) (node (node (lf 1220629) (lf 819749696892747820) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 1130512368188047382) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 7231844335302459260950) (lf 123709622509781) (lf 123709622509781)) (lf 3473749)) (node (node (lf 88521223348365) (lf 1116991671688183860) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 138001997414448) (lf 1597507) (lf 1597507)) (node (lf 16040927399) (lf 972891874627551280) (lf 16040927399) (lf 16040927399)) (lf 810740295393411083))) (node (node (node (lf 1335435) (lf 756690506016423964) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 7114276928) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 7010483398720960593928) (lf 114912724082829) (lf 114912724082829)) (lf 991349)) (node (node (lf 139275) (lf 819747497198403624) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 137997836484616) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406084) (lf 7453151215494289850380) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277083)) (node (node (lf 5838921751) (lf 94564711399468) (lf 5838921751) (lf 5838921751)) (node (lf 991287) (lf 1130522264061280282) (lf 991287) (lf 991287)) (node (lf 15101305037) (lf 8560145016600784257046) (lf 15101305037) (lf 15101305037)) (lf 3424613)) (node (node (lf 1318945) (lf 1116992771199549494) (lf 1318945) (lf 1318945)) (node (lf 6778626117) (lf 1130517868833275972) (lf 6778626117) (lf 6778626117)) (node (lf 1908841) (lf 7674737355146901635140) (lf 1908841) (lf 1908841)) (lf 94562295316487))) (node (node (node (lf 11074084997) (lf 85766202408988) (lf 11074084997) (lf 11074084997)) (node (lf 7046832169) (lf 1117004865827799116) (lf 7046832169) (lf 7046832169)) (node (lf 6376005711) (lf 7453232278088559411208) (lf 6376005711) (lf 6376005711)) (lf 16712130743)) (node (node (lf 1695919) (lf 92366090797096) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 1130493675819008012) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881991) (lf 7231844329804901122060) (lf 122610110881991) (lf 122610110881991)) (lf 3244331)) (node (node (lf 729111) (lf 1116987273641672748) (lf 729111) (lf 729111)) (node (lf 11584834534455803985946) (lf 1130534359092019232) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123160269340878) (lf 7231979448788838760480) (lf 123160269340878) (lf 123160269340878)) (lf 3457393)) (node (node (lf 2885984291) (lf 954863183272247350) (lf 2885984291) (lf 2885984291)) (node (lf 5436399685) (lf 1130534362313244752) (lf 5436399685) (lf 5436399685)) (node (lf 61030076604459) (lf 8781650096957661364312) (lf 61030076604459) (lf 61030076604459)) (lf 1116991672963498036))) (node (node (node (lf 1122313) (lf 9150503880653881835548) (lf 1122313) (lf 1122313)) (node (lf 32438747488291) (lf 9150666042126304673878) (lf 32438747488291) (lf 32438747488291)) (node (lf 16040714439) (lf 7231979435594699227144) (lf 16040714439) (lf 16040714439)) (lf 7986864191)) (node (node (lf 10805715081) (lf 1008898682219397160) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 1130494775867523092) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 7231817312605183361044) (lf 5973401685) (lf 5973401685)) (lf 3211591)) (node (node (lf 85232590831888008332066826) (lf 954862082686713908) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148511) (lf 1130517866820010022) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013431976446263456) (lf 882796790993518630) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3416479)) (node (node (lf 29140078370853) (lf 131948912050234) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047159889) (lf 8190984947447971807240) (lf 7047159889) (lf 7047159889)) (lf 1974385) (lf 9329000506)))) (node (node (node (node (lf 548899) (lf 9329000538) (lf 548899) (lf 548899)) (node (lf 10846892702916925472774) (lf 112157300195392) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 113263389532298) (lf 7969669054559328321544) (lf 113263389532298) (lf 113263389532298)) (lf 2007267)) (node (node (lf 80999653353768227677749252) (lf 7896017203845363302440) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068316684945203691532) (lf 138001460928574) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14295916739) (lf 8191327221019652587528) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 117108525670547) (lf 918828887084318764) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220161190) (lf 1130525562327777302) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117015867454570708) (lf 8560009908611962896406) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3359067)) (node (node (lf 990878240020267148) (lf 98963160858676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277955) (lf 138003608223792) (lf 13356277955) (lf 13356277955)) (node (lf 16040878247) (lf 7674728344649111994430) (lf 16040878247) (lf 16040878247)) (lf 92368305340456))) (node (node (node (lf 1597603) (lf 774704904525938716) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 1080987063388209216) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 7969714090555602108424) (lf 114912724033677) (lf 114912724033677)) (lf 2040053)) (node (node (lf 385055) (lf 9150404808059149271080) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 1130514566271811592) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 8559955859918876213260) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277089)) (node (node (lf 117657878806662) (lf 918828888695078956) (lf 117657878806662) (lf 117657878806662)) (node (lf 991285) (lf 1130493677161185312) (lf 991285) (lf 991285)) (node (lf 14832738461) (lf 7969876227838769135638) (lf 14832738461) (lf 14832738461)) (lf 3342697)) (node (node (lf 53330676293661) (lf 100061598449718) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 1130514570432561222) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032805) (lf 7969930296323065118788) (lf 8121032805) (lf 8121032805)) (lf 94567328989228))) (node (node (node (lf 13221601413) (lf 85768618328092) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 9150548947436481200212) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731147) (lf 7010528434717234380808) (lf 7449731147) (lf 7449731147)) (lf 2039929)) (node (node (lf 2214731789) (lf 918826689671823400) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 1130507969470382092) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135804250415255) (lf 7010501415318493364236) (lf 135804250415255) (lf 135804250415255)) (lf 3211569)) (node (node (lf 5972860937) (lf 1080958476085919788) (lf 5972860937) (lf 5972860937)) (node (lf 4094124077) (lf 1130507971080994852) (lf 4094124077) (lf 4094124077)) (node (lf 53332287299617) (lf 7969930276531855818784) (lf 53332287299617) (lf 53332287299617)) (lf 3391859)) (node (node (lf 3422904355) (lf 9150593966940080570422) (lf 3422904355) (lf 3422904355)) (node (lf 5973352519) (lf 1130534363923857512) (lf 5973352519) (lf 5973352519)) (lf 1630361895557480490) (lf 1008906381149601846))) (node (node (node (lf 756683911430455428) (lf 6641602578033813061672) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 131948912345178) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965261) (lf 7969849198544423469064) (lf 7583965261) (lf 7583965261)) (lf 210014640652350)) (node (node (lf 1812111379) (lf 1080956277062664232) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 1130512368053829652) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901719) (lf 720657307461222420) (lf 8120901719) (lf 8120901719)) (lf 3424585)) (node (node (lf 85772310036618) (lf 98962757910580) (lf 85772310036618) (lf 85772310036618)) (node (lf 12819284142) (lf 138000118186026) (lf 12819284142) (lf 12819284142)) (node (lf 1859779) (lf 855777391849898026) (lf 1859779) (lf 1859779)) (lf 3539325)) (node (node (lf 88253503491431971867082756) (lf 1080976068271767610) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101532535098593296452) (lf 7010429355525432049672) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 62129454063665) (lf 117656804573248)))) (node (node (node (node (lf 1204357) (lf 136348770959460) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 1008922871206674496) (lf 11342766243) (lf 11342766243)) (node (lf 44535388921925) (lf 6051225685288554807304) (lf 44535388921925) (lf 44535388921925)) (lf 2023603)) (node (node (lf 112711552868493) (lf 810740299017388072) (lf 112711552868493) (lf 112711552868493)) (node (lf 129753983303844) (lf 1130480481410842632) (lf 129753983303844) (lf 129753983303844)) (node (lf 963886882651390098) (lf 5903624713299868942348) (lf 963886882651390098) (lf 963886882651390098)) (lf 3244303)) (node (node (lf 117110136348821) (lf 94564711350316) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 1130494776270176282) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354476007638) (lf 7969759134248457289750) (lf 136354476007638) (lf 136354476007638)) (lf 3318163)) (node (node (lf 4228128799) (lf 100059853570102) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1130512370872401982) (lf 13624729795) (lf 13624729795)) (node (lf 16040648871) (lf 7969885257028256448574) (lf 16040648871) (lf 16040648871)) (lf 92368305684520))) (node (node (node (lf 1409359877) (lf 810733698726395932) (lf 1409359877) (lf 1409359877)) (node (lf 7046766631) (lf 136347495727168) (lf 7046766631) (lf 7046766631)) (node (lf 8117504253868195217548) (lf 6272631650169745866760) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 991351)) (node (node (lf 1187979) (lf 1080956277062320168) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 1130531058946473992) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470535) (lf 7674521151578461880332) (lf 52232641470535) (lf 52232641470535)) (lf 3162407)) (node (node (lf 1543675913) (lf 9150539918246993887276) (lf 1543675913) (lf 1543675913)) (node (lf 34638710399019) (lf 1130507970812559392) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332690034719) (lf 7010483408616565243930) (lf 53332690034719) (lf 53332690034719)) (lf 3457387)) (node (node (lf 123705863938193) (lf 1080963973643763766) (lf 123705863938193) (lf 123705863938193)) (node (lf 954875284410613892) (lf 1130531063107223622) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121032745) (lf 7969930297422576746566) (lf 8121032745) (lf 8121032745)) (lf 918833289358835764))) (node (node (node (lf 73735) (lf 918820090991345692) (lf 73735) (lf 73735)) (node (lf 92919873962120) (lf 1117009263874310228) (lf 92919873962120) (lf 92919873962120)) (node (lf 14027448523) (lf 855758700152225800) (lf 14027448523) (lf 14027448523)) (lf 136905708437720)) (node (node (lf 3288473609) (lf 8855392010868080934952) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491159056) (lf 1130522263121756172) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804653068487) (lf 855760899175481356) (lf 135804653068487) (lf 135804653068487)) (lf 3473717)) (node (node (lf 729121) (lf 819754092523339828) (lf 729121) (lf 729121)) (node (lf 4362575901) (lf 1130525563267301412) (lf 4362575901) (lf 4362575901)) (node (lf 123710025179345) (lf 7010528450110397169700) (lf 123710025179345) (lf 123710025179345)) (lf 3424633)) (node (node (lf 12013838499) (lf 1116992771199942710) (lf 12013838499) (lf 12013838499)) (node (lf 5973270537) (lf 5903588682303826657288) (lf 5973270537) (lf 5973270537)) (lf 131957301805228) (lf 4295442439))) (node (node (node (lf 92368641532038) (lf 7822194198753371848744) (lf 92368641532038) (lf 92368641532038)) (node (lf 95669055742090) (lf 9150666047623862812768) (lf 95669055742090) (lf 95669055742090)) (node (lf 132506252353741) (lf 7969876220142187741192) (lf 132506252353741) (lf 132506252353741)) (lf 3195139)) (node (node (lf 10134659219) (lf 810742494819418156) (lf 10134659219) (lf 10134659219)) (node (lf 134152566636692) (lf 1130534358286712852) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510288981) (lf 7453205263087864905748) (lf 6510288981) (lf 6510288981)) (lf 3260747)) (node (node (lf 18143888236557) (lf 9150503893848021368884) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819284142) (lf 1130514568553513002) (lf 12819284142) (lf 12819284142)) (node (lf 13134604255219359170596) (lf 7969849217236121141290) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3441023)) (node (node (lf 99517413499043) (lf 1080980466318344250) (lf 99517413499043) (lf 99517413499043)) (node (lf 50033081294923) (lf 7969660047360073564168) (lf 50033081294923) (lf 50033081294923)) (lf 132507192074449) (lf 7114063879)))) (node (node (node (node (lf 1204359) (lf 6346436651858344083484) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 1117009263874179136) (lf 11745419427) (lf 11745419427)) (node (lf 1495239061920104516) (lf 7305604282303086018568) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1859795)) (node (node (lf 7526974222789667537028) (lf 819747495453573160) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 1130491476527284232) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 666609713886167052) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3227927)) (node (node (lf 954862087049461892) (lf 954857684640202796) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 532535) (lf 1130511268944838682) (lf 532535) (lf 532535)) (node (lf 50033349713947) (lf 972859988790083606) (lf 50033349713947) (lf 50033349713947)) (lf 3490145)) (node (node (lf 6375596059) (lf 100061598400566) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1130525565012131902) (lf 15235375299) (lf 15235375299)) (node (lf 1071984269831225510) (lf 8191327250706466537534) (lf 1071984269831225510) (lf 1071984269831225510)) (lf 1080956277062172683))) (node (node (node (lf 2483134469) (lf 819740898383806492) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 9150539935839179931724) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898083468) (lf 8191093033839028895752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974903)) (node (node (lf 1433739) (lf 963862685005905960) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 1130484879725854732) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 7305604284502109274124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309863)) (node (node (lf 270359) (lf 8855401020266358947884) (lf 270359) (lf 270359)) (node (lf 34638576050203) (lf 1130517866417356832) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087583) (lf 7674566195271317061658) (lf 6376087583) (lf 6376087583)) (lf 3342703)) (node (node (lf 123156108116112) (lf 918834386253217846) (lf 123156108116112) (lf 123156108116112)) (node (lf 13893165251) (lf 1130525565817438282) (lf 13893165251) (lf 13893165251)) (node (lf 16712016041) (lf 8191327257303536304202) (lf 16712016041) (lf 16712016041)) (lf 98965375451188))) (node (node (node (lf 1122439) (lf 85768618377244) (lf 1122439) (lf 1122439)) (node (lf 127554691580040) (lf 1117010363385856086) (lf 127554691580040) (lf 127554691580040)) (node (lf 13893198023) (lf 936823494652854280) (lf 13893198023) (lf 13893198023)) (lf 2056429)) (node (node (lf 5436219409) (lf 9150548923247225389096) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 1130485979774369812) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 7305586274501646270484) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277119)) (node (node (lf 50031738724379) (lf 98962086772788) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1130507971215212582) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 936838887815643172) (lf 123709622460577) (lf 123709622460577)) (lf 3187075)) (node (node (lf 15235080355) (lf 117653516058682) (lf 15235080355) (lf 15235080355)) (node (lf 5436383241) (lf 7010393326728413020168) (lf 5436383241) (lf 5436383241)) (lf 13503521126143666798638) (lf 9328869434))) (node (node (node (lf 352267) (lf 774711501595705384) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 137997837049864) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 7969885227341442498568) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293443)) (node (node (lf 10403111059) (lf 810742498040643628) (lf 10403111059) (lf 10403111059)) (node (lf 3691307031) (lf 1130494776001740822) (lf 3691307031) (lf 3691307031)) (node (lf 8120967257) (lf 972858889278455828) (lf 8120967257) (lf 8120967257)) (lf 3342673)) (node (node (lf 10478020867438799962132) (lf 963869282344288308) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 35738356162593) (lf 1130531061228175402) (lf 35738356162593) (lf 35738356162593)) (node (lf 15638225095) (lf 891820483057057840) (lf 15638225095) (lf 15638225095)) (lf 85770967187484)) (node (node (lf 99517413499013) (lf 131948912263226) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979607107) (lf 6124994647185017716744) (lf 58829979607107) (lf 58829979607107)) (lf 132506990739664) (lf 136347495432199))))) (node (node (node (node (node (lf 548875) (lf 1117009265149542484) (lf 548875) (lf 548875)) (node (lf 810742502202318980) (lf 1117024657037197370) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 113813212455107) (lf 7305586267904576503816) (lf 113813212455107) (lf 113813212455107)) (lf 679987)) (node (node (lf 1663115) (lf 810740295796162600) (lf 1663115) (lf 1663115)) (node (lf 33538393350181) (lf 137999716098084) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107603027) (lf 7969930263337716285448) (lf 6107603027) (lf 6107603027)) (lf 3383707)) (node (node (lf 5704491029) (lf 819749697295401004) (lf 5704491029) (lf 5704491029)) (node (lf 105015642742935) (lf 1130514567211335702) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043093) (lf 7305631311597431685142) (lf 136903762043093) (lf 136903762043093)) (lf 3490133)) (node (node (lf 720662262378037388) (lf 1008905279289163828) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 138002265882672) (lf 4765294659) (lf 4765294659)) (node (lf 16577798343) (lf 1044953867785797680) (lf 16577798343) (lf 16577798343)) (lf 810740301231980584))) (node (node (node (lf 1597579) (lf 9150341751067296202780) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 131948912263232) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 7231844327605877866504) (lf 112713566560397) (lf 112713566560397)) (lf 958565)) (node (node (lf 253969) (lf 8264961092519480180776) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1130507969201946632) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 7674512144379207122956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3375389)) (node (node (lf 84023517546408279781031942) (lf 94565114052652) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532533) (lf 1130525562596212762) (lf 532533) (lf 532533)) (node (lf 15101304989) (lf 7305793441184017317910) (lf 15101304989) (lf 15101304989)) (lf 3457381)) (node (node (lf 6509830175) (lf 918834384642506806) (lf 6509830175) (lf 6509830175)) (node (lf 6778691653) (lf 1130522266879852612) (lf 6778691653) (lf 6778691653)) (node (lf 66528037642341) (lf 7969885260326791331908) (lf 66528037642341) (lf 66528037642341)) (lf 94567060209708))) (node (node (node (lf 13221568645) (lf 918820090991296540) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 1117004865827848268) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747535) (lf 7969741112153366380552) (lf 7449747535) (lf 7449747535)) (lf 2023639)) (node (node (lf 927837190414745734) (lf 1080956277062369320) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 62125695672337) (lf 1130494775330652172) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 7305631306099873546252) (lf 122610110881943) (lf 122610110881943)) (lf 3309867)) (node (node (lf 2214764553) (lf 1008900881242652716) (lf 2214764553) (lf 2214764553)) (node (lf 11584825526706189451290) (lf 1130494776941264932) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14967029966) (lf 7674701306558673305632) (lf 14967029966) (lf 14967029966)) (lf 3482023)) (node (node (lf 2886000675) (lf 954863183674900534) (lf 2886000675) (lf 2886000675)) (node (lf 5973270597) (lf 1130534362850115672) (lf 5973270597) (lf 5973270597)) (node (lf 58830516477995) (lf 8781695132953935151192) (lf 58830516477995) (lf 58830516477995)) (lf 100064618348598))) (node (node (node (lf 139273) (lf 9150548916650155622428) (lf 139273) (lf 139273)) (node (lf 58827831894059) (lf 123152416637018) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 7305766411889671651336) (lf 16040845519) (lf 16040845519)) (lf 7986733119)) (node (node (lf 14026940553) (lf 1008898682622050344) (lf 14026940553) (lf 14026940553)) (node (lf 1482805) (lf 1130496974890811412) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 7305604288900155785236) (lf 5973401685) (lf 5973401685)) (lf 3227975)) (node (node (lf 85232590957989897477251082) (lf 963869282075672628) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341815) (lf 1130522264866586662) (lf 4228341815) (lf 4228341815)) (node (lf 1013430876934635680) (lf 972868784883105830) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3441021)) (node (node (lf 55528357437477) (lf 136347495432250) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973352457) (lf 5534689829625983565832) (lf 5973352457) (lf 5973352457)) (lf 62129856913489) (lf 136348770959418)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959450) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012546469894) (lf 1080976068271767616) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 112163810721930) (lf 8191029983444245594120) (lf 112163810721930) (lf 112163810721930)) (lf 2056439)) (node (node (lf 81000833945388945089052676) (lf 810740297943646248) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 138001997799494) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 8560262102494514708488) (lf 14295916691) (lf 14295916691)) (lf 3293453)) (node (node (lf 117110136283283) (lf 954857684640153644) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161174) (lf 1130534358420930582) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123159866687700) (lf 747680004737122326) (lf 123159866687700) (lf 123159866687700)) (lf 3391835)) (node (node (lf 990879889489035404) (lf 1116991671688265780) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624713411) (lf 138004279394352) (lf 13624713411) (lf 13624713411)) (node (lf 15235342503) (lf 7969876249829001691198) (lf 15235342503) (lf 15235342503)) (lf 92368036954152))) (node (node (node (lf 7158066364012550996100) (lf 774704904928591900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 1117015860944044096) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323533) (lf 8191075019440519381000) (lf 130306155323533) (lf 130306155323533)) (lf 2007253)) (node (node (lf 647199) (lf 92363272175656) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 1130517864806744072) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 8781316788803793485836) (lf 1761367) (lf 1761367)) (lf 3178789)) (node (node (lf 963870385950048390) (lf 9150503889449974857772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532521) (lf 1130494776672829472) (lf 532521) (lf 532521)) (node (lf 1826911) (lf 7674737329858134196246) (lf 1826911) (lf 1826911)) (lf 3359083)) (node (node (lf 6509830161) (lf 1008906378532094006) (lf 6509830161) (lf 6509830161)) (node (lf 116561924366530) (lf 1130517868967493702) (lf 116561924366530) (lf 116561924366530)) (node (lf 7047258153) (lf 8191291225207982391364) (lf 7047258153) (lf 7047258153)) (lf 1116987274916986924))) (node (node (node (lf 11074183301) (lf 85769020981276) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 1117009263874228308) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989319) (lf 7305676339897124077576) (lf 6375989319) (lf 6375989319)) (lf 13872496543863466164312)) (node (node (lf 3288473613) (lf 8265096200508301541416) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491191848) (lf 1130512367516958732) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 122609976631495) (lf 7969732107153134878732) (lf 122609976631495) (lf 122609976631495)) (lf 3244337)) (node (node (lf 729109) (lf 1116987273641754668) (lf 729109) (lf 729109)) (node (lf 4094124061) (lf 1130512369127571492) (lf 4094124061) (lf 4094124061)) (node (lf 1585320401457315920) (lf 8191327234213792120864) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3252619)) (node (node (lf 6644129827) (lf 100062672486454) (lf 6644129827) (lf 6644129827)) (node (lf 7047094343) (lf 5460866824533992112136) (lf 7047094343) (lf 7047094343)) (lf 16175177933) (lf 100064618692662))) (node (node (node (lf 79174032212100) (lf 6715389554328785485864) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884532267570048622602) (lf 131948912394330) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62128917192781) (lf 7305793433487435923464) (lf 62128917192781) (lf 62128917192781)) (lf 210014640521278)) (node (node (lf 1812127763) (lf 1116985074618499112) (lf 1812127763) (lf 1812127763)) (node (lf 134152566751396) (lf 1130514567077117972) (lf 134152566751396) (lf 134152566751396)) (node (lf 729175) (lf 7010483405318030360596) (lf 729175) (lf 729175)) (lf 3490121)) (node (node (lf 10403070090) (lf 98963160563764) (lf 10403070090) (lf 10403070090)) (node (lf 1564854) (lf 1130507971483648042) (lf 1564854) (lf 1564854)) (node (lf 1859747) (lf 972870983906361386) (lf 1859747) (lf 1859747)) (lf 3359103)) (node (node (lf 88255274378863047984037892) (lf 1117004865827602490) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101532535098593296392) (lf 7231790284410349322248) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 1657386792662138960) (lf 9328869440)))) (node (node (node (node (lf 1335429) (lf 131948912394247) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 116554944118848) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921869) (lf 6125012661583527231496) (lf 44535388921869) (lf 44535388921869)) (lf 2056419)) (node (node (lf 112711552835717) (lf 8855247895680004816936) (lf 112711552835717) (lf 112711552835717)) (node (lf 129753983303820) (lf 1130484879457419272) (lf 129753983303820) (lf 129753983303820)) (node (lf 46734814781461) (lf 6051198665889813790732) (lf 46734814781461) (lf 46734814781461)) (lf 3260687)) (node (node (lf 117110136283269) (lf 94565114003500) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362526773) (lf 1130496975293464602) (lf 4362526773) (lf 4362526773)) (node (lf 136354476007636) (lf 855766396733620246) (lf 136354476007636) (lf 136354476007636)) (lf 3375457)) (node (node (lf 6375612447) (lf 918834384642457654) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1130514569895690302) (lf 14161600707) (lf 14161600707)) (node (lf 16577519783) (lf 7969903271426765963326) (lf 16577519783) (lf 16577519783)) (lf 92368037298216))) (node (node (node (lf 2483101701) (lf 810733699129049116) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 131948912394304) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707800064226900869260) (lf 738665108900970504) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121147479)) (node (node (lf 1187975) (lf 1116985074618155048) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 1130534357481406472) (lf 16040452267) (lf 16040452267)) (node (lf 65427317907527) (lf 7969669056758351577100) (lf 65427317907527) (lf 65427317907527)) (lf 3211559)) (node (node (lf 188437) (lf 963864884297777196) (lf 188437) (lf 188437)) (node (lf 34638710399003) (lf 1130511269347491872) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510338135) (lf 7231844337501482516506) (lf 6510338135) (lf 6510338135)) (lf 3244399)) (node (node (lf 10805805200) (lf 1116992771199598646) (lf 10805805200) (lf 10805805200)) (node (lf 116561924366468) (lf 1130534361642156102) (lf 116561924366468) (lf 116561924366468)) (node (lf 13282196226605860028456) (lf 8191291226307494019142) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 954862086377865268))) (node (node (node (lf 188423) (lf 954848888547180572) (lf 188423) (lf 188423)) (node (lf 127554691580068) (lf 1117009263874359380) (lf 127554691580068) (lf 127554691580068)) (node (lf 14027448519) (lf 882780298319101960) (lf 14027448519) (lf 14027448519)) (lf 1121531563521933528)) (node (node (lf 5435957257) (lf 9150539916047970631720) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 1130525561656688652) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 972854491231944716) (lf 122609976533143) (lf 122609976533143)) (lf 3522869)) (node (node (lf 729097) (lf 819754095341912116) (lf 729097) (lf 729097)) (node (lf 4094074925) (lf 1130534359360454692) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179297) (lf 7969759141945038684196) (lf 123710025179297) (lf 123710025179297)) (lf 3449251)) (node (node (lf 15235063971) (lf 9150666024534118629430) (lf 15235063971) (lf 15235063971)) (node (lf 7047012361) (lf 6051162634893771505672) (lf 7047012361) (lf 7047012361)) (lf 1957999) (lf 9060220986))) (node (node (node (lf 1138699) (lf 7895981175048344272936) (lf 1138699) (lf 1138699)) (node (lf 94569476931722) (lf 136347495776356) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085556881) (lf 8191237149027105013768) (lf 123709085556881) (lf 123709085556881)) (lf 3219847)) (node (node (lf 10403094675) (lf 810742495222071340) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1130488178931875862) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 7674566191972782178324) (lf 8120901717) (lf 8120901717)) (lf 3342667)) (node (node (lf 33537319477275) (lf 8265096207105371308084) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738356260913) (lf 1130517867088445482) (lf 35738356260913) (lf 35738356260913)) (node (lf 13134604253569890156580) (lf 8560145027595900534826) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3506559)) (node (node (lf 99517413531813) (lf 1117009263874179130) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829174317131) (lf 8559955857719852957704) (lf 58829174317131) (lf 58829174317131)) (lf 132507124990184) (lf 9060565056)))) (node (node (node (node (lf 1335431) (lf 756690503197851676) (lf 1335431) (lf 1335431)) (node (lf 12282290339) (lf 1080981565829988416) (lf 12282290339) (lf 12282290339)) (node (lf 1495239061920055308) (lf 7453178234893030866952) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1859763)) (node (node (lf 7527046280383705464964) (lf 7527091329569755938856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 1130493675550572552) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486509076) (lf 7010429357724455305228) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3277079)) (node (node (lf 954862087519248516) (lf 963864884029161516) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120705079) (lf 1130512368456482842) (lf 8120705079) (lf 8120705079)) (node (lf 1558297154224275530) (lf 7231979443291280621590) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3514795)) (node (node (lf 4228112407) (lf 100062269489206) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 1130531062570352702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108013066850189478) (lf 8560262132181328658494) (lf 1108013066850189478) (lf 1108013066850189478)) (lf 1116985075893731368))) (node (node (node (lf 2483200005) (lf 7527091322972686172188) (lf 2483200005) (lf 2483200005)) (node (lf 2751766537) (lf 9150548943038434689100) (lf 2751766537) (lf 2751766537)) (node (lf 1695823) (lf 747672308155727880) (lf 1695823) (lf 1695823)) (lf 7986667575)) (node (node (lf 1695883) (lf 92365017055272) (lf 1695883) (lf 1695883)) (node (lf 1071961176664260774) (lf 1130485979237498892) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122610110882003) (lf 7453178237092054122508) (lf 122610110882003) (lf 122610110882003)) (lf 3326247)) (node (node (lf 5972959255) (lf 9150548925446248644652) (lf 5972959255) (lf 5972959255)) (node (lf 32439015923739) (lf 1130522264463933472) (lf 32439015923739) (lf 32439015923739)) (node (lf 105784551419033653416149022) (lf 8191075029336124031002) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375473)) (node (node (lf 15033704592) (lf 918834386655871030) (lf 15033704592) (lf 15033704592)) (node (lf 14430036163) (lf 1130531063375659082) (lf 14430036163) (lf 14430036163)) (node (lf 136905372803241) (lf 8560262142076933308496) (lf 136905372803241) (lf 136905372803241)) (lf 98965107064884))) (node (node (node (lf 1237127) (lf 85769021030428) (lf 1237127) (lf 1237127)) (node (lf 127554691563656) (lf 1008923971389489238) (lf 127554691563656) (lf 127554691563656)) (node (lf 14966972619) (lf 972852292208689160) (lf 14966972619) (lf 14966972619)) (lf 2056413)) (node (node (lf 9731940489) (lf 92366091010088) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 1130488178797658132) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 7674521155976508391444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309887)) (node (node (lf 50031738740763) (lf 98963160514612) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 1130511269750145062) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714764496) (lf 972867685371478052) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3219847)) (node (node (lf 12013887651) (lf 6040322106) (lf 12013887651) (lf 12013887651)) (node (lf 7047159877) (lf 7231754255613330292744) (lf 7047159877) (lf 7047159877)) (lf 16175194319) (lf 123151745236999))) (node (node (node (lf 614411) (lf 774711501998358568) (lf 614411) (lf 614411)) (node (lf 33538393350187) (lf 137998105485324) (lf 33538393350187) (lf 33538393350187)) (node (lf 1080978823360118928) (lf 8191246156226359771144) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3318163)) (node (node (lf 12013723795) (lf 9150395803058917769260) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1130496975025029142) (lf 34638307581975) (lf 34638307581975)) (node (lf 794713) (lf 6272586621870053474326) (lf 794713) (lf 794713)) (lf 3375445)) (node (node (lf 88521223397525) (lf 963869283418030132) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362575921) (lf 1130534359763107882) (lf 4362575921) (lf 4362575921)) (node (lf 15638225063) (lf 909834881834975280) (lf 15638225063) (lf 15638225063)) (lf 1116978478823964700)) (node (node (lf 810742502202319010) (lf 136347495645242) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 99739700883462732043010058) (lf 6272568599774962565128) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974947) (lf 136348502523968))))))
set_option maxRecDepth 524288 in
private def p27010 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bd4025814b00de2ada213ce21084e10945db8bab078a2f12134c75f0d2502b61038b7f06de09a41838b6b054e071c02c82f7168a02b43d4807d029205540a88af5178e2adc02180f5025a131c5e58e511c8224dc03680b3044a24ee49d86989c1702cc72b86aa926f2d143d480cd01a6398a134c26916891eae041816a8f53186c307805f00c20c44726469f828e04ec57a8b0f060703d409542678d3e1ce435d40a7814e089413381ff16ae08e45c84269827a2c3a133c0a7044a186c30582ef05e2013c10081d116d608b45c840a7814e081c5bf807d0c1e182c18187a91286244c134826706de0dc449082f70172031415c8b6b1722082c35c867b0d2a0e0c5a287ab126e06fc1988e0b12891eae3d587a9095e151c5e58e511cca02ca733c41307fd081e04282069ccb033c06a8e6395b62adc549c04100dd24e6212840c86070c0c053836f06e20bdc18380bd018a0a7415a8b6b1cba2e445bf8059038e082c595807d0d7219ec34a89391796394428d80b317820374067840d178a109456d49398c2e183c2a384d70b450c0e0538b0f06062f2c1b880c5056a151c5bf84af152603ac07789389cbf0dd410d83109c1b021c7064303961e029c29c83030a362cac041816f040e03ac5bf8a9380ae0dbc1b882f7053a0ae40938b6b0d42071c49dc20b0d0f19fc35e43038a7214bc1818a930c32183c5e080871c42081c26f8b7f122224ec2b585c90e5e1a1c3b08e5f165605bc01584111cc303141b84e5f8672196a398c3710d6b0ae418846738eca1cc232ac6bd016619fc34c4207856a09d209ccde71795029e05380ad168a04e45958199161e017c18182250ce6081c095830716d608a41198b57156e013c37f4207844a186c305865505e207fe0ff8017040d195630d860b0ca919ce1128199161e186c3058015005203d4100865596ae0bcc0f488f902be23d209cc0ad168a020c0b5816f02fe005407e8af5161e029c11281351c8e2ada056c19103262cac58780ab81063972053c0a706e102a60e3820a814f02b405580a9014e02f406282b9056a397c5b58b9116fe2f2c0e385470a860dbc17b820b0d6a1adc33986770d961b0c166826b0caa2cac0b780fd01ee2c3c57a8193168a04e42ab8bc68cab183c305819902be2c3c26386550662251272fc1a1033a2c3c5958e5d81fa05ba72dc2cd1cb302cc3658e578eba1a4272ac0dd059a1b2c3398691016611042218e4e9ca7012404d4e51889e112c727cbb71c422f02726c0c106e9392e05c83749c930ae40e882229c8f01740394e45894604723a2c5f10d0b1a143a24e4181720dc26e8c6350cda25066e8864e927319c4595490581be01c237fc0e500d919c6041816e86072414181894f06ba18d4336876f0d0e1d443388503178d1a0e30d860f062119c631a86170c1e138432785a50b36086c2da887c86070c0c4a08a9306ba39045e586710ede1dd434386830dfe1c2c72284e10a12142c2ab893912662d1431d8489097a04cc24d4e458c1e182c32a4e419282183c30585391272382e2848654920b2414705894e860725044a3853317960c0c06285429c170dd415c8b9116d6185c307859b0b7a08b443e430386060dd24a6c62f0a0e1952496c1db03ba188a482c32512091c5e317866286070d744a3852f0606253c31a8e410ede1a1c38b875109fa193c27e852f0a9e11a42d285b108d625344968e0b0bf9390e0ae817c9c8318d43374e3f8c9e18943068752929718c44a543038606150271ec6871c6b1d8432d4e2d8d02153a4a5c2dd05e10c0e18184bf8c8a38ca181c947098a191429784bf0c3e0c0c2d1859f1c5a16e43b7894d0d0e1c5c71a482d869206c43b1c5510d031c64306c6810ec6196a25fc4bf0c8a18b44a3852f0c1a188c4a585431c7a11642338bc508e238bc4a6460d89c20d744a58e3d0ce21dbc34387170aa2153c71a81ab08d620b44968e0b0c1938f6322862d0bb225342dc86529c7738dc2a84e3983aa00ba71bc7010eca1c6271ac4e108e2153a719c62d0ca91c0e3ab87029c63013c1004e2f8c5a16e432086528e1b1dc438647098dfe1dc438446d38eae1b4a716c5d70a5e0d743384e2b824a12f2306c6170c1a3772241c2b304e511ee23d80bb090538a631484e5090a1262713c2b504e5389602e825300e5388e29281b89c43021c22e83950821387e31882ee9c3b0b4470dc6b50eba1b2a70cc57d0b0e188a70bc0bf018600ba70ac6270af2384e32d87250eae1d9a0eac1d503ae188a708c06308ba0f0a707c0871566383622f84109c17173c2e9894c9c130174074806e9c0f03940db4e0588ce031a701c6110c3a136a239c44108e538060728dff80ba01ba6fecde71bd937ee07a811a9bf3149421e4df78ba6198a32cc62d0cb137d62ac8df388b212026f8c5c10c8219526f7c05d04a601c22adc55b0cc537b6556851b15651026043838f081137ae22b84809bd3017407380709bcf15646f2c4590a85378e02e8de181ce01ba204c42108aa10226efc4570785377629686628a3f0fe428f865b0e1a376e3b887609bb30adc13a4dd78ea61c8e3b287229bab174c6e9c5250cc537463a88dcf8ee21dba428cdcf06920d544284dcf90c20d3c4f24dcd86aa0d6c494483190c20d4c4184dcb891a123c0174dc9858a17ca327c6250c9d290e23684711485) (q (ReplayFast.packedGroup 6 0x2cc34e81269dd303740594ee78bb20b52772c7710db13b8e074855d037d3b8609b8aee9dbf183c30b8edd9c42168a76dc0871c4210345678425175d3b6606c80d515393b5e3618e8305a102960528e6f1d352b1613e8ac49dab185c307859a9da7094c2cd4ed18c36183c18883749d0b3a140484ecf9cb20b42766c2f70151376e304865b1bb61d2a764c66f0edf196c6ed876e9d8b373c3904ec3975e3b1c5e14ea9959e3b1c56b4e719bfa2a723b3ce130ae919563b3865a858f038c025809a814b02ac03680a5054a08947378ec31c423b1c163865516b22dec58b8b7508a62a4e03f8a9300b23b1c5bd819d01661a5433d836f0d720bdc1074a9380be032406a80cf15462a4c56449439d6a3ada33bc27b00fe016434986950cee19ec35186f10d72083c10682f700120034725837502ca0ffc05e81710826022c0508ac88cab021415a82751d52393402f82cb80823ae2163cec31d8e02ac03680a5054a089473782c70caa17144058b1505962da2405c07d00b2071c068873784da1adc352c75f0d850b2e0368e6f044a029476182c70caa1714226826100fa0a9432e86170c1e067428d880b1286166c2de85bb052a07dc5388a6f13060b2c1948e5a85970b2c512465580fa3b1c71080ab00be2c845b18bbd033a071c2298e55019203540678aad15262b42163c07d1d8e388405582a5044a09ec13e82810e6e17ac16282c70d4a2c845b18bbd033a016406884530ca9205e73886b88d4b089422685c50d4a205c02c8ec91015205e112844d0b8a1a9403e88170cf61ae40688b150a36289240bc695016614f451246a580fa2b5c5aa8b6917860204025805901c6027c0688413085a1adc5d4867707121a9239bcec701560a941128ec5089a17142ee87370cf61ae440b8b691d9701640684817844a197440b85bb0bed205e40b8a6f01a23b2628d8b149d8b0a0413e827b00fa3b1c71080ab054a2b445908b6316a22ef402c80d10096114c0ce86b70d7219dc33d86a30d2a1cdc05985dd01ba098c7628bb89d8f118c7494ec5810238840558b21054a038c22b809b1d2605c45de8453033a02cc0b180d901da2cec7298aee9d8739bc760c6170c1e168a75fcb63155a034406a8e1c9d7b06440ba80b3011e3aee348875d0d113aa604282b504ea3aa47264eb981be01ba75bc0810082026a75ac05f1d6701bc758c65f0082010c0c6493988aa24e2757c44d08a22eb2756c67b1d571a540594ea981020ad413a828f04a93a9e3a786e69d4b1af438a86e89d43016402d8b609ceb117c2a34e5d838209e2068c1c704190296737806d01a239740648e7500be2a4c0524e9f970a3a461c583ba814b2d6c72b8b6d038e02ac58c80c9014a0abc02c8225154a034c06b8b331712379c12a8b8d00963a4433b86b704193a460408e970d861bc47488939170e171428d826d080609ec209809e9273020449c4e75960239d40688e5d019201745494e9b8c36183c188836e9d1f0e2c25c83ba9cbb03440408e6f16b601b47508e5716da0dc40628e5d1d363a7a72ec1c7055e0164112820d01562c6474b82af00b21ae433d8695016639740ce8b33171a379c7478b889d47118c2d14ea180f601f458c8b6d0ce20ad401482789d3f2c0474b82af00b2089405986950cf61ae417e8059041602a40e08b6d1d3b0ad413c4e9b810239747368e999cd62cca068c0d106dd39760c88193163239745804e9389ae151a341c6950cf61ae410640d19cde01b40688b8916b639341038b6d038e0abc112805905ee082c35c867b0d2a2b2c03c8e970c36183c34180b3019a2ccc74983109d2f11342288e95970e38845c24e93959601e46f38b8d08a602cc0658aa50156197c7038e8d03193a46229845508ae2e1c5c285c50716146c20246838d0602ac58c819d03222e346f38b3281a32d6c726820716da071c157822500b20bdc10586b90cf61a54565807901a2111c059868301562c640ce8191171a2ccc03c84470d6e19dc3788e8f08be118c5c38b850b8a105c1c584009d1f150c2a3855709ae2e2c1e68b849d1b010c7004e8b9c422eca744cb1f1c422c826f7c0451bdd0b4e16980b29d0f011403846d18da2111c5574e858d163a0e3af86cc9d03021c22a80c69cff03641c18e5a9cfb0e0c5a04e7b80c201c234ec69d1ce31d3c34a46d1854a39c455780b30bd60b4e34c82d30cff19fc3684e7984862a6a73bc199033a2c3273ac141154939ce03d807d162d39c606e80d5155d39be15c83709cdb2c640cc8b009cd32c5c0cc8afe9ccb04dc5744e538102061472946a58de21002053c7390d4901b603680a70cba0a5472bc2b506e1386e70d82cc9cab0a8402c80b30d2a19ec1b786b905ee082a09cce551cb62f14728813880db395c7328ab700da2d147208e689cd706043d54e69836e06140a58af49ccb395c025805d1c8201ba34fc24d00e101b61b880c105722dac34f806d156d1a7e1b882b916d6030434f8e57014e2e44117828f16fe071c02c80d9053e09ec732406d9cae029c1478b7f038e01645c880d9053e012c720827b00da08941b78e6587060bdc1668e1b0415398e02e806c9caf029c726c65d052e0a6c04282b5015924de14d80ad83a609e2053c20716fe029c0568b9105022b6c070820716fe02b45c880a705022b6c040827d16ae012c3d4809b030a) (ReplayFast.packedGroup 6 0x2dcc5c28b39172a0aa406a8f5186fa0b527a7c2fb172d3d3609d8b449ca3114c7284817902e083a7a5c36113393d2659d8e2116713d1e22580b28d8f21e44f146998d3209ac38a86c6815b2d2c5b6808501593d0e7a18b2a9e8b017c263812c9e870cf45bf4ebb9d7602ca7a0c69301653cfe5b6833d17011f3e0428e488f2f1f3c3cb4f3d867a09aa73cc4890a62148256fc07d04d522561a8834912bd1efe44a80b28f5319c407b818e829b05340a18adc8db7197414d416b8ee61d9436d4147810605ac32f867101ee063c04480ab0f522b740a38af88303060458c8e790f7e2b7c0c082251e253cee30d860f0619397e03481808d1f1c543474e4983b20acc13c47bf820a39240c0832b030208943df814b02922a6c58880e500e93926305861b05e1382e38a867c94bf0054020818f02d923f670581b2912b1ce434b47cf8f9e2be40a98a988f9f050c09f8a9c8f2f2c2c59f813b15611cc639888791e610c0e02f83028ec3175c2d147318ec21cc43e78181044a182c30d879712ae0bbc1788f0f1c923c9458c4797865606023b0c73103022c6c1958e5e8e630c840c0470f8eca1c3a0c0c60b0c3601e43cc88c50ec205bc07b818111520c5c178889483030604090861b0c1e0c3c0c081210c36183c39847618ec22c6c0c080790f2e050409b88fc8ec3060409080791166186c307835d06ce1d823aac7570ea91cde34c80b2830301e452f88950c36182c1788105030222cc46283611e561eb41b783711e1e0c1c17b80b9053a0ad458c8b15036e2c5c39b818505022b02795cb1b01562c0a52fc079120f0c9c462418180f222cc0c083611189060603c87990cbe060458880ab1e1e19c40b58af915c200540c78797120a04d454e4181827a060403c8797029205443d680ab11fb2b7c54d80431e551eb657b8f0f15b91c063b2870083032cd458d80ab03011d8618788a8830304f4581407983023c7c03c87608d9b16545ca407981563cec5818079166a064c02b8b810f5a197c0b7816b0052007401580f7031e23f45b786cd120e2e8452f843f089a10445cb4a5f853e01f473f4907966a2c0c32f860f0c32202c22d846708ca2e645ce8563172a137c2a584b914bd202e32e80c70bc6038c2dd85fc8d9b2e045b7829f0f5a03142088b970d9a0aec4058b5c8d9b2e045b7829f00fa1b345d048fd81562c0c0c980571e5a09e404c80c5053a0adc2068ba1172e01fc366c44d1cfd01e63d68f3b01562c0c02b8b8102de05ac7358029005603dc0b88acd15d601e4067803b011a1a2c3af86930d9a23f413c80c5053a0adc20882d117422e5c2f5844d173202cc6f381a1173923f6305861b0c1e197414b8927061e0bc4483831711f93cee0558f3b1e62186c307830e9e77186c307830f10f338f443c4f398bd6280a79ac91706c2249a39bc059162e39cc0e3873701511d8678f876104362c6458d83791e6338f44f147ad8cba021404082970f591d8658c8f1f16361d8478f8b1b0c36183c1868e3c9cbb0164054820b1cba2c5a71ec36706c226ca43cc363134106060c08f1f10f209ec79680ab0c36183c18789e313420d8c5c08b6f07060a047988b3490f3060478f8b1b16321d861bc89e28db3197423a85f88cf709c433d86c48303186c3078e3d030202ac43c418183021b643b88761069a3cd279bc63b0a6e19ba79aca830cb538f671e8b1b0ce238f458d80ab160603dc09b8aea9e672e5c2268ba09e5b020c7964f319cd62b32796c277005219c277bc1c104ed060671e81809cbf02ac041860b0c36183c187895705e203dc0b74e3d86ba0d9c1b0861b0c1e26cc10d830c83030d341a28e5f030238f454d818315820a0458c4e7184fa2c4a0c1c04101be37fa0c0c27b16362a9c0558b031ce22b3406f8eb7030606045758133166939c61408b809cbf3c7c729cb1b010602ac581816f01ee04d45754183810603dc0c1816c9c7b02ac30d860f10f3029415e8e5e90e3038472947a9827604d45708e6b15791e0e71e86d88f030af422d85f50bc50c6e103860b0c36185c307865d1e3e3c740368e6f054a3cb4438887910fe1e0c3c08ef70bb2176c2cd85a31106220471086250c6a17e443e856b0f5239c47978f0f01560c44437831b05e221b2738c15f1d9e035406c8e709e5f2c5c2e28b208f5321e443887a90cbe182c30d86191c8237bc03882ef0086011c43684ab06960b6443a84871bb53cb67378f1f0f5208b411c8243168e2a840228f2b9c8201c2794c0451c8d3c9e1168b629e4b08b458a4ded9bda2a6a791c22d16d114f60af853d164d3c8632e8de708ce17f42f14f1f814a3c7615e83709e3701140374f198c2e183c2f185bb0b3d3c5e22d80c69e2b0f445bb4f138086391a788c0df1d6d3c3e07b86709e1b3c347878abd02e62b02787c17b02ea2b7a786cae1162205e45614ae395c604cc57d4f0b9676064c5834ef3966206440c98b1701562bfa134c0b304d21b0a562cef3158a2b22712c0451c493c2609d8b049e0f2dd47108b729e0b01641528f0381661a5433dc67b0d720342780c085056a09e40e08e549dff071c1084efd80b2083a77dc74f0d713be606a80cf15293bde30b860f10fe166c2dc85d911013bd6113822f153d3bce144828116913bc65568e2115553bbe2e28b629ddb11342288eeb96c638845b0469d80ae))) (q (ReplayFast.packedGroup 6 0x2d8c06b844504cb071c0b0c22f0d05025604782b70182146c132408f8a36023c04a845b0bc624ec1b88b96812b023c32f865d0f462efc0b080871c421034208802d004200641c780c7087a025440582010f020f44784c3cb174905865df85e3011e1e8c28d819d00f62e5c0b08ebd8cba17f42c28ed09cab04ec59d4bbf811e1e8c28d819d00f610fc2328461175a2e5c0b08bb906ea3e8406b82f701de12e434e829f170d1e8e28d819d00f61e8c7da8b7707a23c1a3d1cb9717722dd406b8445010a39245b18b87045e3c02047c51b0036023c22d85e30bea19e472a893b0f17116c2f186790bea2e1c7d88bbf048e1e8c063806100c63c643c547a3970e19743d14e558a363c1c5a7c3d716f919e60428279003e3af2047cb4f06ba197c32e808f04c20aa433c80871c42118420684110bc600b40108019071e1794063843d0192038404a880b0bfa16141008e551e1119e604782a9169e146c0ce807b00aa3e845dc80d7088a02cc34a874f0d720f445d6859516c60bfc77f408f8a36067403d808f0cf2021c230802108212d3e28d801b0cba017c5a7845b0bc63af47bc8b75170e3ec406387a381022b4414b82810f453ec65c38b750cba03a40718b3b1f5b2b4414b8f8585023dca7bcc0871f76103275ec65d010a09d413c80c703a63eda5a7c05f06ba067403d80550cbe197433c826105522d3c0438e2108c2103420880c70bc600b400c838f0192179421e80e1012a17f44058585040239545d78b6116722e14222822f1edd39560ce807b00aa113c1e88b5316ca2cf45c4822b1edd2d3e28d819d00f601545dc80d7088a02cc34a874f0d720f445d685950b062d8c5df823701a119e628d819d00f6023c7da82659e0e3eb475e408f96ea021472482790382074c7d9401b811e006c0a08b0c803705740af807b00aa006c13284690cf20a7415e82b71eea2dbc7b58b81019600cc1408ebb011919e6132845b0bc619e449dc087081a104423c8021018d19e6132845b0bc617d400d851b011e2e5c5df8ed10b2a0f5c5d642658036197c32e8265010e11842068411071e10f40448679057a3dd41e88f9c8cf31974132808708c2103432f8411071e10f400c8021005a3ed4710801b011e031c0708095101608047bc878107a22d4c5cc867917111e067ce8b4f170a19e613e831a84cb023c0a08fa08037146c19e8fb1003e006c01080c1018609e47c2408f82be017c04782651e3a2e72132c07b0cba0cf45bd80851c920adc13a8fb504f22da45de81c103a60ab45aa822b04ca2f0c22d8fb884cb015406b84410d05023e02f8fb1011e3c747ce41619772111449d408f80be3ec428d816102ba057c03d80550772113c72a8fbd08d2116c3c08f75172e032c0198087081a10442098385011e1a34345874f0ebe19e4349800f04ca02ca3c0c6170c1e0af43c08375060e167a7dec15f0a36017c7d883b9089e395403d865f0cba24ec0438461081a10441c7843d01123ef415e83d11ee93ef61e88371173124ee02a8b9717720af406b837505ee0c1c5b182a7038e08cc49d80b29cab017c72a845b1f5e2dd45b78087081a0af42f18fbb88f2031a72ace551f6a3c745b74e5580f62dd45cb8bb9010a0ad472480d704f22d8c0e082331caa2e1a7d8c51b02be01ec32e833d1f623e6c0428e49056e09d413c81c103a63ed45d68fb308ae3ee60638fb781c60a6a7dac085056e09e4016846108213ece02a8bb916c62d4406b8445055a12da7d8c33d0a3605740af807b00aa0ee42278ebd1f5a11a4074845b1f5e2dd47d28087081a032c01980c70826023c14e8eba9f5b146c32f865d1f56021c230840d08220e3c21e80e107a2031c15b8b769d7b113c1dc851b00f601547d6846908b63ebc5ba8b311f4a021c20680d30066104c75e82a316d93ebe22d86170c1e021472482b70bc617d42cf4fad8a36197c32e8fab010e11842068411005a0e3c21e808907a23e9415b82789f570f445dc4fa98b2a2e127d3cadb12722f127bacb9d17322b3428d8f749f4b2dec5648b770a3624e45ba4fa396062c1c7c08f8a8d371a6c0594f91867a171428d851d04de09c4548866506b63e427d0cb0d0a362c1a7cfcb0f089a2c1a7cccf07089a2dfa7aacf551f313c267848b389f3b2e545ce8e210a362e5a7cdcf070a362dea7cccb6f05562e827bccf7916613e5e209840c9f2b1f3c78a4f9387962eaa7c8c1cf039a376a7c7ce5f1e5f3cbc5954f8d95a22b6c28d8f8b8b8a10127c4c66917813d561548f549f0f0f2c5b84f8588222dd27c1c35b1bb53e06154833d001600340b483fd04e13dfe1eb8b8e9efb19a45c64f7b973e0f5c5ca4f7982762bfa757ceaf176e11245e04f778d2202ca7bac939172d3dce1be833d12153dc67ab82a316dd3dbe0598ecf0d221d743658f5116de09f45a64f039ce63c0c58b4e898896113c7444f6d971e160c5c24f6b8896113c5cb8e2117293da67b482af05622d727b4cb6b055a2e82745ce8b17793d9e2088bb3071e0f2c5d44f65871e0f2c58e44b784561a0a25ac4b7096a376a7b1cb7107963c1a7b0c5c513f53d2622684511e913d7e2e28b6e8d071a0c059474d8eca1d34304468f811a1a3c35e4f5d86c2226a7a5c3631e953d6e4d6836713bd3d6619e836a9eaf0aa414f8b809eab0ac45bf4f538f9e19742f285f70b2a) (q (ReplayFast.packedGroup 6 0x3b1c2318afd0a8e13140a18b6682b70214158805501661a543a786b90d221d743658161018203142a382d11d8e1314357822f0f1a09dc13d82cd06ee1a0c10781c905fe2a040ad478d8d2a1d3c35c80550f191abe5c5814316010b4604286950e9e1ae4348875d0d960ac402a8b85045e08ec13d82770052070410582f705fe04ac582423b85620b34168837d0bd62ce46f38bae82c3021432f865d04ea09e400f81c103a60a6c0b084630a8e150c0638679098a03842b341618d2a1d3c35c82b100aa2efc5c24037810a0ac403d819b00aa02cc34a874f0d721b9c01b8b63170e08bc106820f0382003417b82ff04f20eec58380c1095e04c201bc07b00aa02cc1c5816116b600dc062854307aa0f445b3855516c900de04286930ebe19d4348875d0d5e01ec02a827504f209ec00b80290382074c5a380370476003c0f680ed05ce0f541e58ae516ce39145af41618716021402a80b30d2a1d3c37383d1077612bc2a380c508b209e45c481c102c13d36158807b0336015405986950e9e1b9c5ba8b591e9a2dcc76384631ec62bfa7a6c05507160eec1e884af16ee11642a34ead803619ec5e08ead1d5e11047638bc5161e379c7a64ead96fe02147248b6b06ba3da40cd807b1d5a2edc7638463161e3d8e2a380ef05fe12bc34e4ead87aa0f445e38bc508b215542a1467b8cf62d3e3e7859516e616145a7467b88ce151c5d0867b17923b1c262881f1cef2de40a18afe97932ea45d68b7308823ebc5d74ba9877211242218b751f5e2ee25d0c2a3055a2d6a33dc19b00f6015405986950e9e1b9c35c867b0f4624ee2338547095e066c03d8ec7103e2d6404a8afe903f197415b85e30b0619e42fe47a380aa2d845b98b85010a0adc13c822f0f1b0704106467b88ce151c25780551d2212da29ecb770aaa2de225bc3b916ea3ebc7d5409581de0bfc34e401b812a006c065ce2117660f2c1e88ba908122f0a00dc095003603545c6401b803602545e58bbd089a032c5ce8e5716f6171425b8e6f16d112de00d80951796395c5bd807b02b22e34052822f1e0a14f445940cb803602545e5844d00f601540cd82b101661a4c3af86a30d86032c3e78b7b0b8a0cf47c882710012058a065c01b012a2f2c226807b0336015415880b30d261d7c3618b6901962dec2e2833d038e09c2065c09516d2006c5e5844d00f6066c02a82b1171a08bc25b85e50bd62f0c06580b9018a11fc209867a8d8b170c6ed467b889a02cc349875f0de21764200800d0d05032e5c6822f010a01540658278896f021415882ab9d9e072e13d8277019707043414095803602540e584b70cf60aac06580d71cde3dd2155c1cb0036025425b867b084e0aac0438e51033a01ec02a80b30d221d743448e6f17023e741e88b990d8a3dd2019c281006519ee0ce807b0cf619a472882a900aa02cc348875d0d1238845db8b9107a2021c7d38bc50d8b0a0422a80339f2e00ca33dc0cb01ae19a47d341cb839612dc3e78e6f16dd12de00d8edf0129109e0368ba08397072c062801b012a38840438411071e19a4180cf93176d072e04a830103961f3c7cd8f9508123e1a180c0870192035406580d71f4a09e400f80c708aa2e220e5c01b06ba3da404a8e51033a01ec02a80b30d221d743448669039500ce01980908397021c03d8b7f04ea09e413d802d03a6103c5ab8413084e00dc0488ada812b146c00d8e51033a01ec5e0809503962dd41808b9705721b1433d43018a36006c7c441cb812a006c28d84b682b702cc34a874f0d721a0c10781cb0602376a04ac01b0a362f040ad8b75055639440ce807b00aa025436280b2812b006c28d8bc102b62dd415586950e9e1ae47c48b9706ea0bdc04a8e6f16c5056e00d851b178239440ce807b02b61b1606a8b868cf72d8c5c3853b845e3c1225bcbc1056a19a45cb415b80aa0214724827916c607040e982af096e2d4204ac055046602a2047c2f916c5006e047801b010e38842308f668127021c230841100423de42f1401b811e006c03d8055177a024c14e82bb057a0adc5c68b69173a2dec06a81c7045e066c04a83fb0cf5025602a86828127024c22d808f177a006c03d80650bc617d45c686791792091c5bd8095033639dc0c88b9d00be2d041ba80e9060e031c12e878c812b0a7c12380d500aa0f5c5d9859516d2071c06886830d720fec3a786c504e1024e0478bbd00f601545e180d70882024c14e82bb057a0adc5c68b69173a2dec11781c703361a0a049c08f177a2f0c220809501262dec0ad819b06e22e720adc08f177a110406b807b00aa0f445d985950b062da45e482a7038e08dc34140938bc617940478bc301ae006c03d80550cba0214724827504f22da413d801f03a6031c5aa822b171a17f414d82a11d9e16ec049815b103d02560478bc308ca0f445d9408f812a023c15b82bb053a031405e851b033a01ec3d18e21081a24e4210893b1f6201547568b610a762e12756c055089e3ab47b14fb181aa032c5654f6380aa1ae41e58b5f17063c260e38bbf845e083249dc51b1ec51e8e15b82bb053a01545ba8b8716c6035429dc22f0a751e0613f8dda8a77071c29d8682812b023c15e80951f3a0f445cc4095811e0aec14e80c5017a146c0ce807b012a1e047108411071e1e8c1e8880b87ba2e8a3d1cf09175d1e0602a8bb9170e) (ReplayFast.packedGroup 6 0x2a3c5d68bb3172a2dcc059833d0d2627ec3af85c70cce1a8c3618169001203cc078878104d52d861e88f611ec62d840cd819917762e54749ce9316052d861e88f611ec601ec5b08b9516ba207c1508f5f16dd2d8623483d11ec2006c03d80550cba0a8c05986930ebe1a8c77585fd1ece0cf40b480090b0608dc5b04f6788d2197477585fd00f601541e88f61054602cc34a874f0d723d8c3d1858316e51e8e40f87a29dd701ec02a83d11ec20a8c05986930ebe1bc4351801b1ece0cf40b489fd00160024236823707fe3baa7b3c3d11ec23d8c2f182b700f6015405986950e9e1ae43d1858307d22df27b1c07b00aa119c2328bbb16c22e54156822f01661a543a786b916c2015406887a29ec301ec5c08b850336119440f859516da2d6c5d08f5f838e08da7a9cb811efa2e4278acb970b8a29ba756c5d913f923862f5824311c129fe7b48a7f00d914f629e8e9b1d5a3abc782c6691ca93abe5cc845717293ab674d8bc508ae2eda74dc45b08ca2eba742c46708b62f0a73bcb7309ae131473b4e5597662dec5e58e21067a3d845de40cb803601ec5e58b7b01962ef4722c38b1f152eee0cd819d1739205e40b80b297630a9c054480d810a3d7c4064ba3887e150c7578baf081215545d183e117610fd620483f4976b2f0c3348bc4974f0ee42d14b67838e27ec0b3816904d6171c33380f301e23e0a372c6e515031d7c378440d810e10324f5c44508823a2a45ac2f90421054e5b4866916d500de0cd801b00f6002c1c58169067a12da00dc01b13d62eec45a8b6700362a042a1852f006e2e9c5da8de70aaa054c7638e9a976b01ec5b28b89175e10041178e2103322ee42268f051e022dda0a9cb3902a62ec201bc037176a109a5dfcf1d084d22d645a8bbb9cde2e9a1bbc65d06ed22d62348b6700362a042a384af006e19745da8427088e2e9c2fc8a7f014a3b0476384c51da20ad45dd85eb177e06640af8afd045e22d25dfc44700f605841f3822f1e0a2de25ddc07b02b22d6c7368b0101de0bf434e4bb59e3a2e9e5b3801b1502151c01b8b951d8e1314581814317352d9e00d8a810a8600dc1e88b671cde2d7c0a9838496cf0ee430b860f16ce168a5d2c6170c1e0a742f1859f0bea2d941508b8896cf0f4400d8a810a8600dc1ea8f1d16bf2e642aa8b9a870b2e646f38b3484df1b9c1dd41c98a8607241c2838b04de2a1e0438410839311442a384af03912a0601b801b0c2e183c2318467150e2a045ca4a87806e006c233846308b2185c30783d117322a0673785a294ff0a941578b5a806f006c01b89eb81a6035406b81ce8a7b11642318bae839f2ccc6f38b88839b1a8c36186f1039900e61dc8ec0806f00dc19e81cf007214f23c6c65d08d2111c727837785760dda29ec0870036117c208838f1c422e8c13081590cbe19745c283dd1db62ebc04482811bce0a5c59c818b02ea20a201cc0390036073c221830086ef0ddc2f14301810e117c208838f0602150a1fac55507aa0f2c5d340398036073c22f8543010e10441c7840d0826388401b82a9033601ec02a80b30d221d7434483f5174600e45c283dd1db60a0404843f587a20c061ea83cb174e15545d241cf8036073c21f854704760c045d68ec7098a14f45834301803600dc0e7823b087e150c19e844d08820fd41fd89eb14fe0c0415d878c94ff0d7430d860f14fe3b1c18a86c694ff2ebc5c28de716721f961be89e28f1b19742f18475175e160c2fe423b887e150c22484431772379c2aa8b3b02a62eea0e7c0370552066c00d807b00aa02cc349875f0d461b0c37881cf047607345d68ec708c62c1c2a384c50a7b050c5dd423b839e00dc154807b0336015405986910eba1b2c1ae801b04760c0429e82bb0b2a178c5c285851e422ed41238f52860308ec2a38bb7060213140a18bc68a7b006c11d8547095e00dc154807b033605840e38095046e0c02200cec3161108de02a8683045e08dc7b64301976e3b1c5874095833601ec04a423b88c6119c5db41cf806e0aa403d819b00aa02cc349875f0de21b0c351801b047607340e7854304df0f541e88bbb0aaa2ee20e7c037055201ec0cd805501661a4c3af86a30d861bc411d81cd003611647d541cd867a0aa40cd807b0a3a3e042e2840104e21f941378413001207140e781cd04f619940b1817106b6022c6ed8a7f150e012c051423b806e0cf400d865d060208ec5e084670576178c3c583778b0a17f2180c037055201ec0cd805501661a543a786b904762d8c5c3822f05f202a211dc037055201ec0cd805501661a543a786e70d261d7c36186a300363e041e8805504760b462a384af077508ee22c8467178900de0cd801b00f600dc1f980871c42117c2068411082600b41c782d102b639247da827704f60c047278b61170a2e8c223822f00723b6c742823a86033884228830085a3117c2a384af010e10441c78385004238841ae805502b639247da8f6901661a543a786e7060207241688b60839301541dd415b88be0fcc0e48f06806f006c33d8ead006e3abc223844d1d8e2ee47cf8de71ca900de00d80370f9e056c5b98ec708c62bfc2a384c502862de20adc7cf02b607262a183d507a214f20adc4591e2900de75682b100f6066c00d8f4d006e05840ad8bad1d8e118c7b18b0682b7006c0cd807b02c214740ad416196c2)))) (q (q (ReplayFast.packedGroup 6 0xcc0658b99084e2e547108b97101a17147c5840300160034209816504da05c413d8281159a038c05040cb8a7a3dc40a9807b067a27ec3ee816902ce072400480ed01de05c4135827b050209f476d822b1f4619a42e28e551d8e2eb2019c16101e602b40a9807b00aa03c401b87cf1ee202cc349875f0de21a443ae86890036032c5cc84271c8a2e5c043893908aa00cc56640cb82c203cc056815300f6015407880370f9e3dc405986950e9e1b9c349875f0de21b0c351801b067a1f740b4816700160024076817104d609ec140827d03920aac115866905a2032a115caf515b62d5c027822a8557006c19e87dd00f602ec22c845501963e34334809b15ea013c5ab41c993f619742fc8ead1789058607980ad02a601ec02a80f1006e1f3c7b880b30d221d74365801b16fe2dbc7b8837904863b9c51240f3815a054c03d805501e200dc3e78f7101661a4c3af86c30d462d3c07985950b0a3dea079c2bb00c202b400d807b067a1f740b48167001203b40b8826b04f60a0413e80f308b6031c2c280e315b216541eb8ace81e72bc45698b5306ee013c05d809a806f02b40a980f100f6015401b8f6901661a4c34a875f0e9e1a8c36186b901e60584155801b015a098429e8f6902a601ec19e89fb02d2002413582811db607247778b6a82c303cc056815300f6015401b8f6901e2006c0b08b99172a3abc5ae8b6f1c4219e41178b970172021405986930ebe1bc434181c1001a09dc1ff827b08263b3c2f2847e82c303cc01b82b116d605847b142b1815a054c03d8055006e3da4078801b045e0ac4079803700362dfc78383f31e9a3c12158c08501661a443ae86cb102e1a0c17b81c11e9609dc13d82cc85573c245ae422b81c6026a079c60f006e185c5d34037815a054c03d803701e63d5c11582ab1ebe2d72155c07b00aa02cc349875f0d861a8c078801b067a1f740b48167001205c4135827b050209f411b82aa845702b40a9807b01e63d5c01b8f5f16c903ce0568153006e3a6c0798b95103e2dba079c0f3015a054c01b8e9b01e2006c03d80550c36183c15180b30d221a543ae874f0d961ae43d18f0716b208bc11585e505aa0c347a5422b80f6015405986930ebe1bc40568e9b0036178c05c823708fe00347334153833606441c28bba806f00dc0a98f5701e2006c03d805501661a4c3af86a30d8608ac5ae833d0fba05a40b3800902e209ac13d828104fa0aae56382c7168d08ae34a874f0d72072602a8f0882a702b400d861b0c1e2e6419e830d1e96277a01bc3b9015a006c03d805501e6116c7d78ba516de066c059869307ae0f2c3af8b7d16e21a8c37885f5081200dc2f184b701720ffc209847e81e703c40568b6516ee2e641568085056e09e413a819b038209ec7b040f1815a006c5c480f101e62e4473780a516b6054c5c28e9508ae06645b685c50466237a0ccc2b50cf1054e737803881e703c41ae85d7177d03c60568b8901e203cc5c2845717021e045c840f39702066c03d805501e22e4415880b30d2a1d3c37380ad17222e247a98459039103c60568b8908b603c415d8fa90bc617d47bf40f1815a2e2422d8b8103362a2c00d807b00aa2e845ad80b30d261d7c35186c301e22e1474a881f0d5e2db479f8b67171903c65c0819b015a2e2400d807b07723ebc79f816902ce0f541e580eb01da05c45c58b8315d20144251811a815b006c30d860f015a10fc2218447088227ac727878d1e3a03cc7108ec7172e2d8c078867a81e7110c220843f175a021c208838f101503c618a8b07067a0bfc4ce40ad88d2006c32e80f10bf203cc03680a511c203c40798e6f00da3b0453f84690cba17e403d815900aa2d6c05680b3033a39b47638b8c815b015434986950ebe1d3c37886b902a62db404282b504f20dd405681c105ee08ac10541539c422e1c00d807b0b8a100c2368a6e81e711a432e80f10bf20f4400d80f302a606643e78bb7055617ac33489fd1caa0cf473b8546855703c40cc87cf1eaa01ec02a801b07a211a432e85f901e62edc0cd80b30d261d7c37886c30d460564547419982a603c476082ab033606647498bba855703c47b480f308d219742fc83d1003601ec02a8b61084e2d745db85eb045e02141554bab84f63bda5b0c0f11ed201ec02a80b30d221d7436580f308d219742fc83d100362d842f5866913fa0d8416a822f02c22da25b0c0f11ed23b04031815316d60f9c1ee8bc717560e341e184af09960254587415381e611a432e80f10bf20f4400d81530f9e3d545db819b16c12ede2138b9516de17ac7108f1496c301ec02a80b30d261d7c37886c30d461f3c234865d01e217e41e8801b02b22edc2318b60976f2edc5b985eb067a27f20a9c0f11d82118c5dd801b01e211a432e85f901e63b047108f69018a02fc03d805502a6109c5ae8b970bd608bc5378ecf0b8a09ec13a8b6e82a703c47608463018a02fc775827904ea070413d8f6102a53d8e3348b689ec301ec02a80b30d2a1d3c35c801b045e396c10582f71e953bae03d805501661a4c3af86f10d861a8c234865d01e217e41e8801b02b22d8672a8669151f393c5bf8f431f0227f423683fe81e703c41e88b81170a2e4407987819efa1abe2a384d7098a1aba079c4631ef903c678e83d108d2006c03d80551ec22d843e783771ee2119c23084651776) (q (ReplayFast.packedGroup 6 0x1b403385c50a762d8a050c0ab1da20002049c00106ba002c58c8b21162a024c2268bbe812708bc0058b2100fe000402a80b31e021a541558b170e9e0af435c8ecd06e9000600580011ca500de22486cc800300047108087001602940008035010e00dc0b7802b08220f4422a845f176900de00580371eca2a1a01bc00b08aa0c0201ace2100161184543802b071e19c458e83cb163d000601a80010f9e0aac041816f01ee02ac049803500021f3c155808302de03dc055800b1cbe1f3c01b4001814200d40058f69029a020c055816f01ee00040cf801b160a118c0584001806a02847b4814d010605bc07b80ab012600d47b480a1029a02ac30d860f062a002c72f819904c20004065844b089a0fec22080f317890006796808302de03dc06980ab026a099403f805501661a543a786b90d221d74344827b0016397c1178e5b1e961a0c10783f90002070c17f809115f60a3c55f4199810605bc07b80ab05a207220a6c00b16562c645908b1f162a01fc226814d033e006c7638af6829b08bc06a800b00aa053457b82ff102d05360058ec70561028601a80a10f9e0b1c155403781e200dc2e2819881e308ec58740ad970e2db42e28b90814300e401ac00b015a00d4050806106ee0aec2ca8b1f01061eac0b780c701ee051a050c035015a002c1fa8083015605bc07b80a1033e006c20080b18a8e13140a68b0a814302b401a83f5010602ac0b780f704ca02b40788547095e00d41fa808301561eac069816f003a03dc05082b701d62e8402a8135045e02c4068807d038e1af411b87150d4212dc58382ff024d12de30d860f062a002c72f83fb02c104d6580813515d103c6056803507ea020c055816f01ee0994056803507ea020c05587ab01a605bc00e80f701420adc5d080b10126071c03e8237089603c2050c65d0bc6031c0a385fd0b0602820a3c65f028d0fd65d0800b16422c7c58a83f50a8e135c2628af702862c921fac00b163e207c58b81c700fe2c6406a801b164e3a2411b4035815a197c1fa80830f5605bc00e80f7006a0ddc15d80c7028f03a4071818e806b02b41dc83f501561004069808302de03dc30d860f062a051c15b803501251006005860f0c32067c0ca801b15f2151c2a183f78aae1372069c0d301aa3a647d840358716112403f8ba1010605bc07b80ab00aa02cc34986950ebe1d3c33a86b900ce00d4132cafd026a2b9201ac08302de03dc07580ab00aa071c007803515d22b7411782ff0151051e041816f003a00a43d580ab0772185c30785e31e32031c13c859f019217d41328543036a051a132cba10772002c30786190036137c1328b8716c62c1c5de822f09720bfc451426580aa01fc22483d116ee2d941328b8887eb02b40058b2107ea16141eb8b2887eb002c58c83f50a860f54592855506010fd60058b15045e0fd415b8b17038e112403f82a301aa015400d868287eb0ee400586170c1e178c2cf85f506030f4459140ad817e119418080ab02de03dc05680a0870b3d5c7b88b6c815b02fc180816f01ee02ac22d83d1015a2c22180c00b08b6119459183d1163d0b1e041816f01ee02ac163809305a3020c0b780f70156002c72f85c501610b1e041816f01ee02ac0e442b18cd22c9a155c00b1f1d02860508b048477171457f41c9961e066609a8af48127024c58340f1961a04d457940b1806e2bfa056c13515e1029658f80ab02de2c1407b80a1826a2bb2049c13515dd019e0558aff010605bc07b8037826a2b9a00dc19f03462c340558b268017019c00d800b087e02c401b809300da39bc05280cb01e2114477681991f3208bc05040939e3a00de005801b006e024c72880cb01e202b419e89fb0bb62f2c6f38b4502b70df44ef40ad8016024c72880ad1e66109c5ce8e2108a22e8a049c037001607240ad80610b2a0aec049823b172a11245cb423b887e178c049801b067a1e2c4fd87dd07ee031c23c89e882b70724005843f00ca056c11d8f6b173a2e542a38de709ae13143cb423b803608ae79d816082b707240ad8037001610fc224844f04562e745cb83f50a8508ae005844f089202b400d833d04560c0411d422b84c219745de8939052e2b5c1408912839300dc005843f015a006c30d860f17320ddc19e8b6503922ebc7108bb90896100476182ff062a26720e4c00b015a11242278bb906022f0a0adc00b015a2e240ad82bb1f52024c2248b8682b72e04005801b0c36183c0ad8b851d2a112c5c68ec7062a05867a58f5a82b7002c0568449089e2e1c1808b8c806f002c056801b0c36183c01b8e51019603c40798451089a3e640428e491d16379c5d18f491c423b1c18a8b9702a70df47ad40f38c36183c2138b7f179602147248de7168a0df41868f5a81e3002c72880ad178a2f0c228844d174638845dc40cb9d2e2e4201bc00b00662dbc01b8f0707e6112c33d8b7a806f113c5d4815b16f500ce21f8fb5103e2f22005c01b01e2002c019806d1cde029453f80370486028602a80650c2e183c45888df04c617142ec8edd1d7d00de00580331cde29fc052806d01e202b400d807b02b2015430b860f006e02840cc8b59045e237c2ec85a307723c1c5498e69016619dc76740a19cc2002a01bce5716ed00ce78e800b81e202b400d807b00aa054c01b87cf1ee202cc349875f0d461b0c37880f302c2) (ReplayFast.packedGroup 6 0x1ec000803305a2119c06380df0de22a92168cba1033601ec32f86cd0de2037c063845b08ca158c75084b716ca2cbc1688b68896f01ec0cd8ba1096e1a543a786b911691bc60008aa1153a3b6477a805906fa396a366c0010cbe2a945998b8d01be146c063845b0ac62e242a58a2306c227e2356c0410d591b165978f85158d199632e829700022a8c3668aa485970b2c33246ad8b7601c2047cb5905960fd2045c61b0c1e022c5c38b75067a0c34047837913291a6606e8445016514f60008dff155910065ba8b870cba3eb2045c08b0d5a379c20086c50a7a1a640208e088d33379c0008ded045514f619e8ba1033601ec32e82970a7a0a0406789130f42245c28d83fb16d202cc0e386988d8b379c33d44019bce1002356c08b08b62e840cd807b00021ab45508b5916b62cbc02e80e7067a0df406c87d513c6277c1fd851b01662da434885430eba152435581b302e605d45728ac7009201ba356c08b08b62e840cd807b00b20b2c2a185470a921554257826901c61ab419e81c70d8a1bc4020822b0f022cfc1bc89e307f227642168b3707be0f1c5a1858316711e0602e805906fa03644f183fb00e2089434146f18aaa000454e8ab11db20df44f189df07f20fec4ec8095085a2a645548ec7078e2aaa362c08b00b20b2c5d0845b0a86152413486ad067a15545998b8b04560dec4f183f913b210b45c183df078e3db2356c45b0a8615542a48ba116da2cc45bc837d01b208ac35689e307f20fec4ec893b085a2dcc1e38b708d5b066c03d861b0c1e05740d986ad0e721a5c05983fb179238f4357cec7062909a602c819b00f6197c32e829703161abc19e81c70d8a19e43788ac30502033c48b826b07f609a2378c6cd1ee62b1436ec0451bc51b360008a9d1f0a2a52362c33d16662b2c0ba837b10891abe0cd807b16da2b245988175019e0df4350c1b310be216c35683fb0f7d19de34b80b2859701645d0819b00f60ac4165833d0cf608ac28d8b4106fa03644f183fb01661a5c39c86dd0ced19ee29d8b8c859702242348fa504550ac632f865d052e062c158833d059619e428d8b411f0a2b5a33cc9df12260df41408ac285972ccc5658b8d02ea146c42542b196da2b245988b7b02ea0df428d885a82b700045518aa5153a37b419e815a81170ac41658b59067a022c0368b5b16b22d9432f865d052e10e4563841705022432332c53b16d10b2e158808b059601b4332467785f23d6233ac4411dd119962338547095e150c2ab852f1742197c32e82970872199419e867517122b4c140891712260fe44864675888219d45658ad501ba025455f83cd1d5119d619e80e500ba105c4868281050a3c6c5a5466597422db45648b7716f2033c220893b079a2dca165c0591742066c1658401067a071c29d8bc30882039403d8b8d01ba02cc349875f0d461b0c135827b1d6e21c40b88af302c703b40b144018a762dea165c65f0cba0a5c21c82cb067a14f42008b8917860a0428d89128a7b2b5c29dc51b0455100620b890d13d20a0428d8b8c8597186c3078ac916f62ddc28d841713d20d9c18689ba81170ac402e82cb0115059e06f8059033601ec1fa833d038e12dc349875f0d461b0c135827b1d6e10040b8816702c603bc7d044b788222e2459e8bc301b23d1a208c4410166037406d8b328803037c4a143f58cbe158c5b68b3116f62ddc168c37d0a36152c511408b8cbe186c307865d0872062c0458467058f150c2a38567098e0c54163408b8cba0a5c32f856307ea0cf4168851b109627a44fc89df1226022c0d68ac287eb197c2b18b6d15922cc45bd8b77082e0df42a58a0a85632e840cd807b00022a845578aa3154a016406e8441067a071c05986930d2e1d7c39c86a30d861b74135827b050209f454a8a9f0102012c158887101c22a5c04d80ed02e2058a158c33d0336000432f8a9d05620df423385430a8e3d642b382ff098e2a62180c5c50d8d029628d866901490b1e32f865d0872062c180833d051e0fd417f8b65165e0b1c56343f595f22c241638abe86032ddc5988b5915922bfc20b817505fe20fa168cad716822f0c163c175082e211a158c65f0ac600046f68ab3155e2a74155c54b13f10a3e4d0899d07f2265a132c33b066e19946ed423b88b2031a11bc001156e083e3348ab281233aec048419985f206620e4c83b06c621120ccc2fb15f9053619d83370a3a051e33286c4826b05d456640f3973a2cd432f85631732152c53340a59796197c2b180a51789034e797818081630be45b540a5867a19a44fc854b168902867c48bbc81273ad4703406d80823802033c4af1d21002e063801300dd00060008e6f001500d62338376801700d400080a1010605bc0148e9d014202ac000800b1cbe029403680ad012639ac726831b00ce17141408ad08127024c0058e5f1de6171478540a5800202ac15e8ed08143000472b80011e3a0aaa049c0011cde024c01ace210c2e183c01a85a28127024c0a0800105720dd4183800b02961eb2049c09301a603540058b188127000430d860f01260a741ba80a101560c42050c00b162a0a8458c4093814200040058e5f0126176c0364093814210fc049808302de00743d580011e1e02ac15e85e3018e051c75e40a18126000405082b5014a01f403f8b74814b002c72f80010126028415a82bd015a))) (q (q (ReplayFast.packedGroup 6 0x276455a842d07922aa2049c44908822eba033cb3d17862ddc28d833d06f6277a01cc65f0ac6016c5b98bb3175e2ce419e854b0fbd007e5a48b55165a0cf428d82aa8037186c307865d003e2c6c5908b190072006c6f38067165617e406540679632379c5918b1500b201fc58d8ba108ce150c2ab8b2500ce19d40cf8af71d8e0f3458f401b8072007c590807f16362c9c00d86691655006e59380011536039458c8b151636186c307861900360c34115837905f214e429989ab135e157404984da80372c9c58d801b162a01645d08b1916461a64033c6950e9e1ae458a80591636186c307830d1e4a0de417c87cb1cba02a415b8b168073007c58a8059164201fc58d8ba116322c440ca837d01b202c403380d31656021422680950072072c72d409596562c6458d861b0c2e183c32e85f9164617ac13286af0b45019e58d8b150302186c307806708920fec58f86af02a5019e06c819500b201fc05986950e9e1b9c06885e500ce2c8c01c809481a303640ca805901661a443ae86cb06fa3d44169827b01a22c5c09ac0851bb103461188b2900022a6c02e818104c60a044f28ac101be1ab2033c4670bda2ca42c1854700ce2c7a058c01f16322c4406c8b1b032a2c5402c8b2100fe2e845938e891e4a0be440b409580b2116c2f182b71e0500e60008a9b01ce089c1188b131bde2ca200fc01f0072000404a8aa68143011c6f14039803e2d745c082a100b22e5c03d8b350322036401c84271e6602cc348875d0d9602841c1822d05aa17ac5cc8de502aa2d7a050cb35032201ec5c080d916ba01641508f33172e00045538b9d0a3602840738ed51bde02c45a681c30d0502865ce8427166a2e0432f865d0bf22e642b1854b0bd629a201ccb81166a03640c88b5d0542016403d8383045a04d45ce80a1007202cc2248b9508ce034201cc46701b20a84348875d0d960b542f280390bc60adc5b740a197022cd406c84110d221a543ae874f0d961b9c05082d4826b01ec225851b1cb61fbc4ef8a2504f6098c6ec8b6e81a3150c5af8ec7027e2c0a058c001154e0174112822700e201145a640398d2a1d3c35c86910eba1aac23380d90322000455380390a8615240c181350365028622084670bda2e7c2c1854700ce2e5201cc2a100b20b24068401f800200e400f8aad012b039402e8eb3036d007e00f865d007202846f385f90c36183c058809501970c341bc80cb04cb27941b389b48197176479840958cba379c2fc861b0c1e2d6c545830d05f2025443c8361019508de1b0828e82c70cf4180413996ee2b4c19e828106f2242a058cba1033601ec5c88b6b178a016422080dd01661a4c34a875f0e9e1a8c36186b902c602140588379045a04e45d5820a82c7000455b80e5033601ec5bf8f43038e09ac13d828115b63adc438817102c62bd20e6c00115462abc19e85c51e71028600f80a1003e186c30781cd0cf614ec5b48a91061a0de417c8094841f000410740cb8bb2268a04ac1610a3a0994798408b815a3cfc3634039803e2e840cd800100722ab45b18b8717822cec02c837d012a3e245de8183170e2cec06c807b0cbe2b440c5808b02ea031442f85430bb6152447e409596760004556808f8802010406f853c8073007c01c808f019608dc04a8379168a2a14597861b0c1e3b04763831515f2058479882ff0a3a09962e18265132902565d08001012a060c550409584d2060c0cd807b01b2016422680b30d2a1d3c373837d000209bc2a384af012a2a647638e91155509be0428001018a116413a827b0da109a60008183156d08de2978ba1033601ec32f818b011603142a185470a9212bc11b8b2f168a3d245618059019e02cc04a869515f21d3c76386e71d222ce211bc19b00f60df406c8237158e05d43bd86a0846f066c03d80590d4205d456d844d012a02cc55f86951d521d3c1c5826e8197007c0658183046d073629d8bca8197197c0c580cb0a762d02065c37d019614ec5488ad702cf05d442d8845029a217a065cbcb15b6146c0ba885a811f2e840008aa516b62ccc065853b171a060c02c819b00f62b2c06680b30d2a1d3c373808b018a151c257809516023b1c74f408b810a197449b82748073007c30b860f057e022c04780a500ba00e404080df1d46031a0a3c5ed179900e600f808b0cbe197414b818b028e1b140478ba1007211642a1854904d100e600f808b0cbe062c0a3833d0cba0a5c33c808f0c36183c16381c700b22e840cd807b087e118c0b3875f0d26104401c8bae82cf0cf403d86c3039a09ac1408ada828f197414b8b7f15122cc4564837d02ea216c415884510be14741a6833b028d02960008ab715462a742e2833d0fc9023e00f808f05960ac40ad8ba102ce02945b4408b974202b45ad8b6d1e7e032c5c887e313f6278c1b181cd0ebe1adc77f401f9742066c03d865d0116098404282b704ea09e413d801f03a60a6c16880e10066031c378845b08ca2d8c5c38b5117723a8411384b68de319740458085056e09d413c81d305360b44070801f04f609845d0819b00f600cc063846708ca3a8433d822b0a363a1479184b781ba0de472d42d181160adc042827903a609d413d82611742066c03d82d116c62e1c5a88b3b00b2089c1be80d90066396a168c08b0cba021415b827504f2074c14d81c1003e09ec1308ba10336) (ReplayFast.packedGroup 6 0xfe00d80ab003e39ac3d5817f02b2186c307830f0e6205841fd83f9006a1f3c1c2803900e60394041816f003a197c32e80ad05f60aec03380c708b610e201cc65d0f9e0a5c03f8b0115ba2afc57f83790076033c140807112160da404840358036056430d860f01560c3c398801f00e639ac32f865d033200e4033401f80fe006c0ac861b0c1e02ac187873100de00fc112801f1e562cd45c08057032600d45ae87cf049a0e145b78b4d0b8a09f421380371cfd00d61c181591e56064c02b807f0e620bf415089ad132a0fec73f827b04c63cb45b7401f807e089400d806f00fe056430d860f01560c3c398816107f6007c3e7824d070a00d4338838502b2186c30780ab061e1cc407b8e65012a067c02b82fb012500d603f80ab15f22c04047837d00e1007e00d861b0c1e02ac187803f00de00d400f4095826e2b82049c0d906fa396c4ca826302662b9a01cc439014210ea01ac0ab02b21cc401a80390106197c305861b0f5605bc01480f7031e0bc404c8204807f006c01f806e80f3197c32e8de9087100fe00d803900ba020c32f87ab02de03dc482818e803f02ac30d860f062a01fc112815900f205841fd83fd0156007c5d0808f010605bc07580f701262cbc5968ae105fe070c01f820b001e382c35e4093810605bc07b819f174202ac00f809301b20df472d827b1e5a04cc571827d15cd024e0998ae8811f02ac57c8b0115f6065406c837d1cb609ec13e8f2d15fd01ce03f87ab02fe05c473580ab00022a9454c8ef9152a2a5c1518057033e00ec039808d0d161d7c349867501662abc2258de7156501ce000827b05023cb455140718f9e016c3fa8b050b2a03c2037c0ab00022a6454e8f0f02662a5a036c02b002a0eca033c06702c100d601a81608073010c041865f14bd00d61fc803505f600e2033c3f9007308dc4d3403595fa2be41bd82f9134d007e02b805915f9006e000860b0c36183c32e801b0f9e007c0c08a8316362c8454d8b1701a6171c15d8595163e112458c8035007209441268f210ca62c4c14a82ef164e0de413e806d11ee199c28c890b05b20d2c6ed4039800200e454d40359632165458f805b16361f3c58b82a900022a6c7398b11032a03641be8035044a09347388e5a806b2c6c5888b1906fa000454d8f2916321f3c58b865d16260a5413e8873047a1614594401f80361f3c000860b0c36183c32e801f006a2a9c5cb8b6f1702019c128824d0ca62d3414a82ef04fa01b428d8b9d011e109c2e2806e80db23e44a283291241019e01a801b003e0004553803980c201b201ac01f034a006c3e7860b0c36183c32e8067067a01c401a8251049a194c14a82ef00e600e46f385fd011e024c305860f0ca60de44f3832d12b5024e5c780ad1722073c2f38a02811f0aec7904073970e023c5a840398c36182c177833d00e600e45aa808f86f209f44854073971a00e628d803880e3007c00d8061006a01b67038eb10dfd00d6033833d003e006c3e78001154a01b401a837913bd00d60008ded1bfa00d2036c001154a2ab432e8ab7041e379c2fc81cc80cf006c3e783850336007c73980010cba2a8c5b68b7500ce0894126829506f201b45648ac5019e3cd449087a507f6396a033c01b0f9e007c0008aa300ce3ac4703406780021f3c55180e51cf500e64ef89ff0652257200fc01b0f9e39cc03080010cba007c5538b9717022dbc01c84270b8a019c073806f00e2010c02280411d620a545628f0d105d01be21387cf16de2e040008aa70cba094412685f7173e2d3414a85e904fa2542033c01f172e006c3e78b6f1ce600e421385c5166a2e0432e85f9173217ac1c18a3680732e0459a80d90322000455387cf070a0aec2ca8037172a016c01c845b0bc617942fa8b9f07922e4c0238de9044a09347b74039806e2cd40c88b8101b21f3c1c28595172a016c05986970e721c4c5b78a8d0cbe2e641bb84670ac62e7428d854b01e627e429f85c706720cfc25a401f80361f3c000801f155a023c59d401f8036025400f803900e60cf403380e700c201ba045c1d1040101ce073819b0f9e0e1473980610cba2db45bf8b31089a03641be8073008201c41128251049a17dc5be85e90ff23dba039cb311512197c0c58167159100e600f801b012a1f3c0308039067a019c0458eb900e5022e220844d178901ce00d87cf003e00e419e865f0cba10e403987db0fc60fe43ec40738cba006c3e7809500e6093414a8251044a007c01c819b070a39cc049821b0116058c0a3813880e7006c04a87cf003e00e419e806700c201ca01cc65d0bf22db45bf8a8916622ddc1be85eb146e289c0a689e4803f006c04a819b0f9e0e1473980610576165400f845b01ce178c2f285f500720cf40338de08127024c0528b33019e2b0a052c0d9019a2b2a049c0b30d221d74344809316662d2c5658175007a0a140464093958a3b3a033c65f0cba010c0208eb1008e3c3421d884b109e0fe4423403996da2cc45e48b7316fa036402d80b30d221d743658f51044a08f47438b48803f006c15d80950f9e0e14739806106ee02fc05d846705620fd436680410cbe158c3e785950072024c0cd806100e2089410d824d02c2019c00f851b01ba09f473e8e5a812b1f3c0008aa3154a2a740ad8665067a02941be82bb08ce16544f189df06ee178c55583f90bea)) (q (ReplayFast.packedGroup 6 0xeec37284048e5f155c2a2472d889a0e2c1dd43f580fe112c1fa472780561c1c6e5811a8e4b03942a446a38a4e141424586a28e3f15ac24f471d882e105465047178be21a143ac41439952050c648471581d203846534713810a0ad40634103820619c2385c053005d1c1e2b686490c451bfe14f82cd007e2b7a136c29f038a09f413646fd802e398a37dc5eb05a91be613185d91af11bde424835513b50bee17d8d108ddf121437744e3890a138c29b8e3b09311bc629b8f370aa20da43bb46ef89c63cdc24c87030ee91bb630a81628dcf148c33146e38a4605b2370c5d90cd90d161a483448dbf109c36dc3fd0e650ede31486cd09390ebe1d78019076d1b5e15886850be51b46071809e8d9b0cfc15f46c98c8638ca363c5330aa11b163808723084e180c241434586c20d12361c64b061d1b0624581808d7b13842af46b98e32153a359c70309310dae1b582c68d6307dc33d46af85ea38d20dac1b5018d1ab608a82368d4f3b9435346ab83a6072a354c11502c11a8e08a81808d4301643748ea70d0e3aac002820c8d3f01fc22683f4809b013404e4699881a2a1c1c78df8837b03a40de46978346068468b469581d208ea349c527031d1a4607e80728d1f174c21d468d8206054a2adc27d038a156a2c8c0510ae5162e2c585910c451a2e29487168d130e641cb86228d071494219467d823a14ac0c5467b85ba387a33cc0131bfd19d61128e628ccf017c06341bd8ab206f208fc11b023e03e470f4665895e04b232dc0f5025d195e096802b0299194e29f83b28c3301cc00a8dfe8c171e0c1a04609871a05322fbc2a10bd217722edc2bd1c09171e231814c8b8700b41d8457983aa08022bbc62d0cc515d615085e91c3a08322b9c4a30765156e14f8ed704d9152e709849e840b00a407f8163040915260228e628a7f0e4c1c8862285230a44331453d8ede19aa29dc3690a9d1476074847c862701146ff4079809201e2185c30b0c2a0c4a28cc0590d0512de02c8816896b010c6ff44ad80fa3cf2255c2a31ea112a603f8f8a894f112c74744a58a5a388a24fc6270aed082e02c820a84db01f4136416580f605920b4c07b02d10eee02d83ba84230164108420d80b20832093c057024d0ffe03f83fe880701fc201446f88de1072175c62b05d51276314849e893718a424e44998c52126a138c07d04e1101603f8404890718a424c442f9b9a20c2216c6270af1109e31385728823189c2ba440f8eae1c2a205c7570dd910063ab86c087fb1d5c39243fb8eca1be21fac75d1eed0f0e37186d6870b1b8c364436b8dc61aa21b4c71f0e390cfe38f870686771c7c37743298e8e1cd218ac7470df50c063a3872685571dc415542f58ee21cba179c6e10e790bc6370872c85df1b8437e42d38e2a1cea168c7150d650b2e3af86b0858f1db432d42bf8ed6196a158c7690cb50aae3a58608801f19f4007428f867a066c154836a84f301645d8427781be010473142758c862532139c085090509be0428e2684d7018c6ef426981ce37aa132c0e91be9028e04080a2813f020404f42378c620bca111c061044508ae043840a839f021c20741cd810a09e20e5c08504e506ce04282748333021413b41818c5e129a098c05f026101d602e8074813b020404e409b8102026a097c05f025d04b602f812c82ff18bc256416f8c5e12a20b6c62f0949059e31784aa82c718c417841618c620bd20adc62d0ca50566316865682a7020c0b6414d80c60f0a0a3c0011de104fe1ca8e108273039c6f74133808e3802095c001156d03de0008ab281e7000455840f180022aba069c001155503460008aa8819b000455240cb80022a8a059c001154102c60008a9e815b000454e40a980022a62052c001152902560008a9a81270004553409180022ad2047c00114f901e60c28078811b10bc2ad407981c2020404e809b1baa06e2039c05f025501c6038817502e63292038ccc902f233d2033c2a301b20df4166403f9d061b0a01dc0451c0100e62e98432806f157424040358aae06e2019c7150dbd007e37086f68037000430d860f0cba006c0ac80ab061e1cc400f8aad172e2e1c5838f4f00ba0de44ca80330f9e2dd41318071052e0a5402080df0d3d00ce00d80ab003e2c1c0198b3b0f5605fc7704033803e2e1c7938b630c36183c00d80ab061e2c1c7a78b9706f226543e4819f00ae0a8c0ac873101b200d45ba8f2d04f639fc2ed8033178100d605482631c35007e00d81590c36183c055830f0e62020c000807f003e39ac3d5816f02e205fc00e80351e562a9c5c08acd15d6015c07280cf007600e43e78b6f0b8a0a04213808d0576165401b868d018e2e543a784670dce3a3c5ce40398036007c7358035159a1eac0bf8aeb00760564795805717020004553808302de00a40b8807f0c1e185c5ae82fd045a00e401f8b6f1e5a09e436d82b71da500fe15080cf01520a043474039806a2e04116801b02b23cac17e8001154e020c00f816f002a39ac30d860f01560c3c3988079114a0fe444f4035803e006c3d5817f1cd6056430d860f01560c3c398865d00e605841fd83f9006a1f3c1c28297007200fc033824d158a0bec038c90300df0d844804067803602ac00f8e6b0f5605fc0ac861b0c1e0c3c398816107f60fe401a87cf070a00e4039808302de005403c82fb00cd) (ReplayFast.packedGroup 6 0xcb418c89b6966306240c680e1037d2b9e573843a965f16943d64afb89fe2bea596c59f0b3611940a64b2b8b7a1962594c5370a9d1c4616281a91a81136624584d8881f103c3884b27854a396a592c07309bd2c8e6d78db707963222590c5cf0aed127e1ab81eb093d2c7e0f581e910f5136628384d8963b0c9c51446058da618141754b1b8c9215bc3114b198a7214cc5314b178c8e145256ac32d15a9087e30e8613043d2c56235854e9627375c327421f843e168a587c3e507be0f4c6d2449f8caa1b4c1fe82eb161e127a588c32512a92c3e1d0810502cd2c3640b878d8f1a1ca2585c48514b92c260f581e910e52c1e27983a709052c16243873c8d8b0ea43624b0381c2026a566c6291599157e292855e96030c7c48e4aff93f63262575caeb0e512bf62eb85fa95f706c43404af98c920c4239ec6290e791d9631482bf067e1d922afc4750abd2bde32487ca95eb16b440b4af38096028a578c5bf02b52bbe0828aea95db038c04e4aeb867e127255fc455157d1d8e29b876284570e5422e822a94e315ac3b34a05940a21ac0ae8a7095d318ec29c8ec895cf2a1c22a843c95cb0c9c51a4ae380562a1a387c4710aa51ae638786b895c30cc44c84a318ce206324e8ca33063e27424e7ca31063e273a56ec32714712b6e248802e85d3127424182e9092d19b631e83630cd92b662ff864e95af1204074818a95ab0cc44b64ad3866225ba26cc64309b12b4619f8728959f03a42404ac195821fe2566c4fb155d2b2e23886808d9313843644ac98e8217ba563c3a708592b1632085989587056c32c86430a1d124e249862295830e9c36287528e6729cc2998a708b9b15ac2e6873307fa205a55fc4610bf12ade1d38e28956b05342d14ab389c238ca558c5d91ba106b60d68680955f18343a987f88db71b6c2084a258ea6193a41ac83512b60d3c41b417d835a05f2470c34b06b20d44422483586aa0d2441a420581ea081242dc2a311c11dee151885a8eeb1dec3ba46fb81ba1bea2bac2310ae912d607384b494470d3c72145a187ae1682424ca23144905a60ce8168905f0cc442444ad8c5e20ba154c2a9095912ae06c84aa8953113425444a780b6129a54bc441152d268e29689a2800300047074aad876205b2555c2b7018d117e22f840c851b07ac146476582121d92554c7410bb217c2553c5bd0f59215e30f859e80cf09f4033484b838e212a37bc6f706920d3c42b4aa587521c7a551c5230301053e0a78be6954316cc2d888ee953f10b454ec7dd0be12a6e0e182ad04152a660218dfa928315bc017466b8c6a25043354a97871210541ff427383b209ca54ac2ad05f212da549c0e500e927f629389fc95232fd40a08ce0951f139c2758a8d89e22942545c0471bfd2a2603a8e47017600640a64a858a52059a541c3c5191129fe243848294fb1c642a949fb838627ea340c6810aa529be29586c094cf145c28a85290916059a52fcc2718560f1461449eb878a302a2d0c3cf13d50fb62d083ec944f0f4c1ef8c6e944b28946d383eb1b5528961f083e31b75288e1e583d707aa36ca505c1c70a31280e1538eca93ff32041e38c7893fb174433149fb844e237a4fccc8308322f8a4f5c3c918e527a630e861109b91d6e3188ddc8b430cec3ad459d8b4218442ce49e58a521b024ddc9bb1a7205e466349bb82f605cc65e49a38ba6026421e49a1933a2fac5e7817517d126764ce8bd502f2304a4cec17b02e62f4a4aec1eb08591e26197878892a32fc41e28bee929b18ec764494387a2349a49dc02100220eca49cc64302b524de32288fc9243178c2d04913828a2fea486c13d17cd1dde5fd813717d5099e0a8814b02823362093c21104ce049a29dc66f0a761dda482c64502b523f6030805f05ba0c4247cc7f50d7123861bc822d05a9237e15085189197132c09648b5838622c6157820c9133011c7234165817606fa076c0ed02f2059243cc92d0445216e1bc824505a905a628d816890970a9c1084849865e0c9c44c483b8c6237da418c331136920be245881f8c96188a40bc3a7101b15ac213480b874a16b421347f98c6a193a3fac4f30b521fbe1d386c4892f180c24b849e8dbf17642b586df0b911f96170810f046d1f8e0a881570aa51f7e2e98099052d1f761fe87428fb707dc14947d986321f123eac62905b60d9c0f047cb8b72056a3e4c46d0bdd1efe3df8cb5082a32c23dfc417083234aa3d6c64102b51dae0a08c728d9b1b343b547a58c8238ca3d1c5090d911dbe292876e8f43373c33647978752109a3c6c33f09051e2e29684388f07175c336476f8b9e1dba36ac3010da91d5e04080850ead1e0629185050d811dee142827d19a91dd666682811ab11dc63b881e503d61e523b8c78703ce1ef23b7c087010211d421c476d8ad610423b5c4f50ed3121c24c4765890a139c24c475f84c60fe46b98d1305fe358a33ec0810046004c041867d030d15ee2bd86228ebb0ac434285ee8eaf174414b47458e8a0ac239dc36706c21f2a357c6af0b9507861a681e0853307dc14c47398e761ce4677817919851cee39d8d348e9f0cfc24c474b804601ca3a3c17b02e63302359c6b30ca91cf636684828e77338c0bd8cb88e7305cc0ba8c9e8e6b14cc3ee460b91a20e9446541e184c6182a0efc1df03c2188a398c07d053e1cda372c4490716))))) (q (q (q (ReplayFast.packedGroup 6 0xba662c2b90445330e15b81cc99830cf44fb4cbd8b7e196265dccbb02f205cc6624cbb997605ec69b4a7994f2328a65ccce502ea33c253cccf302ea339a479ca7911de16a44794a798b6616bc53c4cb5902a1ebc0f587c499630af42f14c89827a05440aa8c0c8dcf18bc3734c83804e0ec2640c1df03951eae3d5809498570f4466e434385b60d0a486c149034a099c4864c29854a396437d46ff838a09f437f429f80fa0a7c13e8e5a9827039c03a4bf583b20acc111400d81fa04b2003c007001a146242cc537036206ac42c4bf188a6111c2a74bef8ada0efc2cf4bbd8b4e189c71f85ff0ecd2e7608a894a89b7188430a84da96d318c45de4b578bb22b243b647dd88da0e942f787dd084d0fb610d830a86530fb432742618ad60c04194826108211a060d5834f0d0124de0e882228477039c02e823a9023021415980c68f9b039c2aa8b9c86330c6419387c68f770cb45b442ab85ae0aaa3c9c79310220c9419687cd17d61eea482c5bd12091e4e49b8aa70f2524de49b83210f9924de1998811126e0cac3dd426196ae078c130829497d7192447e417d86aa05f237dc2a50df52f2e3218bca8d1f0264347472781ea04b221bc02d0e4d10d621b866108692a6e17c8a9a8e5b1cb47528efc97d307dc12f4be38c4e18325e6c1070d652f2e2848158979307dc70f4bc785c2058a074c0e91e2d2f160f1842c978713b471f4bc1817202ec2f14b378106020459b443b8102021c21d4b0b909231d45858c8e93d304a44f44ba782520c425c8cb9f174d2cce40183270f892cb6324821b1659037e06f809e96232e446bd83831a9125664ac8b331621164e2c98622963319242cf4a6b8bc2073252ecb1914ba29aa5bfc491073d2a3e3258a8e905f20bc5bf4b6d8a6e38b2417c82f16d92efe199832511392eee0c7818b02162eea5dec2dd0e0d0d1613183448517098c14548f5869223d2103c0cd040e0292249c64709252eee041802e8eeb1dd46b68cd10512355259bc0b5166d2ede0438bb697732ee46b78cd7050a357a5dccbb904fa0a246694bb9999e0a046ab406f86c601ba103c20706360a0406541d383a60662548ca91029604dc60647a98f52062a5dbc38f005d2ed615a81cc97672a1c00d4bb182ce2ebe310816296db0cb41998888903f0b7440f4b0b879231f2527cb6d1616293a5d6cabf08192e3e3248b9f0c452dc65c78b7097570e345d14b9997323d7444e4ba992c2098c4c84ba78c96124a5d2c10b005d2e8e16f82e1005d2e7e1718b9e97431334261862294a3140c5284b9f85ca00ba5cec45908f92e661b18367115d2dc64f38367136d297629b8a5c94a313e427f8a508cc7198c5b84b978a56372c017810d03011e2e04c878a949713dc5254b9186f20dec6a14b7f96fe20bc19588c8915b2e4418e832f11592e464db832111912e3e1b183611349277e4ef853913b9221659d8885063a22225c6c5270aed03e607c80fb0c452e2e172830c8d1f14b43474b8988d60e8c2798dac96e32dc450e466389f6198a526c4f914992dc62738a209427008c5b8493189ee13b4498466389da284a211c4230cc52e1e323859a8ac3151c2b04a4d89de29324a1cd2b128630125c2c56b10152e0e1968b109703149c3314add95ba26425bfc82f12e517262b585c896fb0974189825696e714e45b94b7b8c6a1b6a46cc48511b12de65b08e1e96ef0c944da4b758662286238bc5d90e2e1fe25b9c4891c552dc6009811d16792d762ea866295931c8c5644a7f96ba29fa54fc3a7153d14862908e34961b0e9c2d48b0c96df02ec2a34b6d890e12245264b6b8a56060259ac45f16692da619887b0893f189c24f4b678c3a12345964b658c8e188c4a0c56d128108562b782150b3d2d8e1d58166963b00b41004b1186622c424accb3312b1261658e898496c307cc0fd802e938f0c944e34b5f858e0f0c08482ea84ff17642d5827e94e3124438345f1864e25ea17ac32513610a0e19289b284ff189c13f860d1c6a29c43a082f50be209f45ab427f84fe1d0439186730eda0a0c5ab46db8c9e375c3b644998e461c043b686db09312b4619889a8954b2b445524b5d95a21c7a3d0c7a10e7d2d6e2d483a709f22c3254ec5ab05922a743b64b5980e61372590cec50ed923e62968b208db704140f18236850f13d447c427f8ad617c413f82870db62d5a387c1b10e321c3a54fc5a9153d296e299853714b52d4e3138b5296770c9c59d4b578ad6172a5aac12d06212d4e709880c96a31f742f948f988e223e231fc3a70fea01a42388b4e897b11c42d487f51591103e092863f091214c473c840f09792d3e37583f086771ca419d83f0942f285c19788d0969b189c5384b4b95a210b25a4c10509c212625a3c4db09ba118c2a14b45865e28625a1c2c5058622fa547c4910c452a3622a840c8e930fcc1d084328e8b0dec764470d858a1d12290c70d0a41120e1b48748883b0b1416188c0862b121c1fc84f3074611ac241841d062a1c120c6c189031a038404f4a4b89fa2852272c4e509e614045478a4c89cb292c27b84e494972a3452544e589ca298a35cce790a621ae24acc959063a25ca5a0c59f0b3208642f14b3f91120d4c436467d816a06fc33e4b3d810602040c64b3b86320cac44e4b398c7218dc4d54b37837e062a599c32716652cd67108b249667) (q (ReplayFast.packedGroup 6 0xf445e747b3879232823cfc3c519411dee1c482e719411de603e8a0a8eef0bf425b46f58462089c1178cad192e2f3c37a8139194d1bd61e78cad07a238945e7426f81b2065c137442188423282055c0ab1936280c35f82f30de71a542ee40ab88c6017438980e5192a064c0558c908d2b171428cce21194909be2f4823104de01f40028c9b0aea0ad413d81b284df0a8402c85191d9e07040e3827b04de326a115c45d00c61c4c64d81c70aea09f464b822b084232841f18313179d099623180630b0632b400782650d2a031c65380e507d22f3a376c141192109962c18cad0b2a326411882bd056e178464f8c9b14063bec3678265194e17b43bd46cd854a17ac11280dd04a2094c64c8c97116a0f1477d8ca10d9e04cc33cc2d507063252336c13100e6131c00a8ca9079a0f546538de3179d16862b9814c8b0319a464f457b8bd232721c3c38708a20eea2b9c4d70ae319a465543f787ee137a26ac5810af513462688c7507a236b2268c3c50796321a267ce1f12961326027811a898313041968327142113064b1833112e912ee2e88a7c89630d041a6835312b5106620c89b106ce278220cc36306c2267a1ffc4c90982188a037c06f12060d9c48543d3899e135449643b5876a30b40a08d08876b055c489436d973e1b0a1a0c35106ae0d2c485431782a2050468242e7808e398a0d6c35503590b4616881b103562082168c8c10352208a14cc8891612230a133c267121a1dda142c3db1b6908d608a817b8a562cf2041c081010a0a62038c7b90ef21ed43e083f9010e02040418071046a34ec0bd8cbe846b021c040808300e233a20f6c0dd0dfd05c6198832d0f65003e00781710b5a1fca0b8c331001d03be096830e801f2cbc4078b2f01de1dfc007816b8fce204c05a80810106200c0df8b370692061c2958105100e18a436640ef965e003c40980bf016a020c0b881ab0372150c2998d3f02ba1f9a007c00f017e009c2d280ef17960532077cc4b100603bc3d7876f100a021440c80bd010e203c1fc87e706e20d841318d7281df1d5c62540658ba63772007c5a50f5a08d40f6800f00ca16943f382850fa605ac1448bc90f5e03bc401835f1032098c04283d71ae10a2630a861f0b3105ae2d2800f00ca07b411a8285010202143ed87d30fce1ebc401834d0bae2064131834102d619b211ac235001e07b403285a5050b086c12e4235965e1f620f6cb2f001e09243cf41e9937629e2090c28902422f5c13e8bda82430a041428c36801f01dc00740ef817a0db2076c61510ad033e376815a80ef02d433c403d992e15c4650400f817a003c01e864906e900f62d2803d00ee003c05e83750436033a03bc0bf017a248201ec03d00ee0484007835d183a1694076861d09be056c043880f1032202425984bb097232141fc88050ede204c1e7853a81db16942cf800f017a0dd410d815b17b22052067c5a502b620543cf85ab103501de03b803d819e307405f8027002616942a18547007a191c07680ef0aaa0ecc2d040ef902a07a407740ed8916141426e40cf817e009c00985a5019e13442638543007a205440780ed03d22ab407741e98ede3362077c807102a30740138013076a20141d483d318e903b6292852319ba2062067c0bf0a8d01de04380850106169403b8c1918a22ffc629851b03d901de04380810106169407681ed00ee2f845e9851b17c901de0078c1d010e008c04180ef183e3214227819d00e6021c03b82f7060e311411a82a7096e033c62d40ef8b4a003c0f68c1d004603bc1fc81e9025e19240ad881883d307a40f6c02300e619240ad880e83d30e2c2248023010612bc0f683ba81df30740f4800f183a008c04180ef03db1ba434381ed00e503be1c58449004603ba0f6c2f7060e212c60b851b189107a61c5844900460ffc3798ea701df19941dd40ed983a021c04080270026020c5fc8bd1181e302428d844f033a0e2c07783ff0de61bd475380a7077603b425883c917ce30342b98c0481df021c604808117a2009c009841308320ec4602400f965e003a01ec0bf0a862f2c2a3400f983a016c05e8087010201dc0428025010616940f487c50fce0b9c3e9874b06ce300c5ee8c691836313407782fd071631041118225062e30e401e81c5050a003c16881ec862f0214626808117ba07dc62a82810f5d0b9e2d288150c9233845ec41e9902a004c042802501060b9c18b864919c21f9c3cf820303d230e460a833d18690c5e3e983171005338610d859f0c3e0c32625ccd910292f662d7879e85132f6461a8289189533764038815010e009c0098805076a0ea41fc8c70983b2cbc6278c1c8fb31f643e94c4f817a0dc260ec083183a02146278c67067a1f9a66cc5a91035335e10d85bb04ad2c7e589880c94fb07dc14a47dd8b521f724c3c35b0c19251e3fa8a7c8ccf119433348fb9122261c0f388fa83cb2c7c4a381e511c9109613b829681c71094071845508fd30a606e8c28868f0b641318346970f17045c34b2196421b8266ac1e70ed9334e262813e85170d3414545c3802e170a5c8cb91005d334611f824316a32d4421640df8cc2062a020c04101bd333e5d9838f00352bd657a84f7162533363c085230a0a3326028816c86830d9c16d83408b9717642e54cc78a56059a341c4750d0503a604282b701d10856323821517de) (ReplayFast.packedGroup 6 0xcc64c805900f6040407f800b157a2aec33b844108860c22220c28f01fa324c0cd807b001600cc64c805905de19dc011801d087e031c35d8029194e039c64e8bcf045e280c16943098b16328a177c01d0046032406d80c708b6329a147c01d004632bc14780c901b612cc06342d3839a326a147ccaf01fa324c0cd803319320164005802b0052073464d81c7067a0a3c13885c5194a38342b8428f80f6002c3528f4108a2113428c8ca2806703f4649807b020203fc0058abd15760b4c17b8309060e188c64f819b08e6328c02d821b05de32bc3e7845119360cf4220873700660a3c1bc8c9c88831f3c64d8015003a008c06480db018e398c6538455179e329422085c5116512ce65384590ae111ce16980ff02022af455d83090b1e188a169c10101fe2af455d82d307ff328c1c3c58f0b2e188a169c10101fe00a411180fd1926002c55d8abd05de0e1c1698bce870f32bc228805b044a01ec0048251192a327465681910706036439b867f042d0cd6656824f192d0b4e55d8abd0262191c311857f0ac9002e55e8abb05a609b4657800b192203fc08082ee85e3325409d8bce8017050400542ef8b1a164a16ac54719550b4e64c82a11939087e171821f1635015e02b805907fe3242167c3e919590b2e00482ad82ae2f3a136c2a51939036e06b80db04d9002e0058bce83bb113c651845303b90aa60ef81cc8547036406a826d992a00245e74217854a085a105cc91024e082a134c245193909060aa8c9484571144229844d194632ac6698ca4842f17a416a42118c1232820f7c063001e031c389829d0572326c64c8c9d038e083406a86bf05e60fa42fb8ca70b8a08ac65241c59cc62f3a093c00b192103a61e88ca2807f054464a403d87ba328201ac3cf1959002e004813d192900260998ca10012049c6514009801608940048cad01ca0904018c549192d002e64e80e5001232b4007800b006200d46578133055a327c2f4803f15260de401e403f995a328422b826c807b002c1268c97055a327c1518009195a003c072805d018e204410b8c9b0d2209f40e28c93059e00fc15440358576199a018cc9100160ab401a8c9e8017002465680e519322a4c112800b0266084465180e91c020c4c64d8031192e00f40e38a030d6e0b2c0f7827d193908460998ca1024f00241e48cac801704cc0048cad1942002c1ef8ca8801732bc0058ca1001232b464c8a93044a039401d8c97007a22d41e483db0d7e328c65382f108ae15742db847d0c9a299a005cca1001232b42f285e7194e0f7c654855d04d20b4a004c127194600240058c9e824f084409381dd8b0632ba093c127193e07746488035806a051465441dd81ca37bc64b8a93044a049c64f8a9b1df61b3c64e83790df6329c22b85730cad002e2598c9900162a4a004c387195e0ab464c800908b6077465342ad81ca0bbc7318251195a0ab43ec8ca285df0bbc65685890b0a328c1c38cae85df011c65082ad05a70f2465142ad80ba039400782b9018e115c6538133054f0f6c6504127824e0022136c3db194d00d601a820b82822f3a01ac0e5006a0c4c03a8cab0cd232bc2c1859504ad03a623280e501bb01740428aaa801703946f78c97044a2a6c77d86cf0d6e1a9464e8379055a070c1c38caf0016326c15b808501ca01740748ca703ba031a005c38701ca37bc64b85a5157209f456f82cf059a0cd406e875c8013039402e800919460e1c65782bd0015002602e80e50e26326c6f78c971526327415381c3044a0824004820b0d6e1a9413685830d2a32ba093c1270423162464c412788ba115c231843f0b0632bc64e82af01ca37bc64b81c304120164652807f1956329c11680dd0bd604cc650871d0012082c35b86bf1df62a041778eab152e14d4239400985ee039464c82fd0c323242002ccaf0bd6111c06e829d018a12bc2d08c9100ae067c0018c990566326c39882d30de5000e0cf805705fe000c755869d1df6002410840038006001409345a1877e1682385c07d038e27ec46f8c97044a08bc2a48bce8dfb37fc5e746e982862f3a0c9c193032a1b366488307193d15961eb8cac8aaf01cc64841db895e12e40ed454d827a324229fc3d107aa329c2aa8ca8888309242bf8cac87a714fc3854035826632842ab83d319462af4072803508820f1465344418f9a37cc47c8a6687a71314544823d954e1452006c0db079a08f46548cab193a0f4c0c981911922324c263800c87ff0c1c64c43d3888201fc7128c9707fe0f4c65143ff8b122bfa1e9ce25192e110403f83d311321e7a1e9c25115fd08f63dc8c95032e01fc1e28ca1079e32b464e804701b6110c7238e25044a094464b8c990386237a0eec0bb078a2a2c65041db825e32420ecc1d1192e1bf455d8abd002e00b40ee81db07fe07640f180bb01ca039c64e829303b2326c13e8ca9194e32542a6802d157a2aec0a683d30b121594656823d10f50ffe1ff814d0176398a259c3870b0a32ba1c3cc9d01ca0e1c6f18e630d9a329a1c3c0e5151632842598045192e089c64c825100e9089e11383870dd21a1c45a44b3895e12cc3978c90896712e42598cab08b232743e08ca68e5f039409680151bc6398c65386cd193912ce25784b3097232a43978caa8fb304cc3d947c1879e32b43668a928f730f441e28bcf02663282366c6cd0f6b))) (q (ReplayFast.packedGroup 6 0x327401a8cab08b220440638c9b001e00fc65785c5008e11640048bcf0a7e1202023c00f195a326c15185e50ab6325c1278798806b00c46538c9d00122f3c00583d7007e32bc01a82a50716112403f82a300122f3c02a800b1d563a9c25383bb192203ac0ed403581fa06842ab4031806a00c2022c3cb194100d60048bcf07ce32a4376800b119500c6651800d8f6a002606d800d195a00d46578c9d0012039c653800f00ba002c2ca8c99054208c401886cf1df608340e081c3192e0114017838d054d00c601a8caf193a00346568595193208c4150800901ce329c2f680fe801300d46578c9d08ca011c0068cad001e002464a805d018e0a7415d82b7057a326464d8c9f0462071c1068efb0d9e019c0184035806a329c0068cad00ae0284651403580ae328c006803480af011c0068cad00ae02ec22b8ca705ce0a9a02bc00d195a09a464e804700b232640ec8009192a02ac6558057193e06541be80af194e111c05340af808e304a053c00d195a17a42eb8047194e17ec3ce879b1851015e0068cad0bd2175c023800f0012325415c823b0446329c2fd819300ae111c05340ab801a32b42f4800f0bae011c0048c9500ba114c0cb8669193e0ae4063822301ce015c65385fb014f1e741c18c2880b30164655858108a600346568009192a09bc64e4059801a32b41368009192a016405781950322327c649857b015501660068cad04da327415185e901fe01640068cad001e017400586cf0d963bec34f820d116a32940e08c97072a01140174047993a011c65380e70626003465680a7195e003c02e8047194e039c06d8457018e089464b810104323262080c00d195a17a414e82a3001232540e1820d0aea3bec13e86cf193612ac15a8c9e814f0034656800f00ba011c65380e701b6115c06382bb04ae011c05340db808e329c651800d195a028605087b2808f002464a854d00120034656804701b503fe15180090cf1036e1e78ca2801b049c2d2805b095e00346538139007e325c65780db1952132c60980a1194632741288ca1044e326206dc009048100360048c95001600340c8807a801b003464e405b801604b2006c009001a328c023cc95001604b42658155195100360048c95001a329400583c5194201740238bb70886016c06d8abd15760e0c1e68ca91c4a22640968c97044a1334261829f03be326a07ec1a103461b3206ec3e7195100fe656846901ba1c54073803f179d037664e845b01ba32a407f8101018e021464d80fd0b0a3262080c05d00be1ba207ec22d1952280c07e83830596325207ec22d05420a8c07e40ff85460a7415e82b70576327c64d8c9905f20de4116827901fb3bec36782cd04fa325c09c82ac81bb17d422d8481193a15542ae8cab192a07740cb858519320a8c3858151193603745e740eb860e160206cc3d7194501ee3388c92803b04b464840078d42001c1dd400b803a2f3c0048c9500161532019cc9f0e26326a00fc2fd19310076376800b803e002c65782bb19320adc64d8c9d05460af464f80c501fa324c08080ff157a2aec2c584d5194632b411884728017327408080ff157a2aec0198c9907fe00cc64c80d9179e090c02a80fd1926007c15c8c9f0566326c19e82a3003a01ec00584510e6e19fc075837905461bfc10b833481d703f4649801f0066326415c8c9f0566326c19e80d9179e090c1bc88ae81b303f4649801f0066326415c8c9f0566326c19e80b9002a19d464f8009192a0df415186ff192e09344574033803e02e400a8033044a08bc0e24033803a007c07e8c9300f6002c0198cab08a60a8c3bc8c9b056a2a5464f40a78dba329a019c02b014e111c2288ca70066328a053c0590546007400f80fd192601ec00587370d0e029c64f801d01fa324c03d8a94814f0ad464d81c71161007600f80c5017203f4649810101fe007401180af033a06440cd8cab192a327c2ed8009057232bc5e78c9d193208bc0538ca307aa32a42638546814f2af455d81ef1c3232b2019c4d704d5007e00f803315c63292019c0a7193e00cc0948374806705a4657844d01b2008c00e801f018e03240538c9f0066326407e8c93001603ac16a4169803e040407f802b157a2aec2c58ca308aa0364011801d003e031c06480a7193e00cc64c80fd1926002c22480eb195605a40c881cd992a1ee438a416980f612dc17b866c81d701ec0ce84b705ee0dd206cc0331932040407f8abd1576110465680d91c32328a06cc033051e326200fc033193205a400f828f1945007e0b482250066326406c80eb193610fc05d805901fa324c03d800b08c611742328cab194a32bc0ce851b0d36007c254877b04662f3a0b4c033193203640758c9b087e016407e8c9300f6002c0e68ca308c611742328cab194a32bc0ce851b0b8a1a6c00f8168839b0b4c653801503990b4e06c80eb193610fc0198c9901fa324c0058459195606743bc40d981b22f3c06a8c9c81b3002464a80d919390a3e37a8c9c839b02ec1e886fc82d310fc0158015080a100c1c4841307623282075c0290399029e07e8c9301d600a41478309014e0bbc2338461195632940b4833d05a50bbe14782ef01fa324c0198c99020203fc0148abd1576162c26a8ca3195a110416984738336002c0158779089211565438ca4888308c464e4309851e0bbc07e8c930336) (q (ReplayFast.packedGroup 6 0x9c63e78292838f071c51581a910d109be1978327112509b64b6832b118509ae30f86150c3618840ef87cf1986166a134c34b0c1909962d88328848f08d433e40578c8e015a120c27b096108ee2948b62840f393410342318b9e1a0a117c64717dd02760c2809c8457122c66642278c1e185c2cf84651c4232c400d421d972a388400d4217804e10da108c6411569083631d8b72840b0054102420b8c62207a0b8c171166507be2818a4c83bb0b8c58d4167871a0e5c0b3404d81c201320edc04f1c7107660158072839b14942b34035806a13441ea83cd078e31ca01ac035039a0f841ec8c7a839b36941f38c6e806b00d46d3410d822604344a041c7835606c442f41c58c4a195471f83fd0bfe202a0cdc4fd162a1c6438d87230eaa2b644054127833625bc44a8126833b14dc29d4127931a189c30681c512f21dcc0ce898904ea049a0e2c98d074e189c0e282b10e7a0c043018485084e25fc2d28938838b13bc364897e83870e8419d41c18c521aca0d1c15d0a41068623385e2833b25bc570819d0a1614244bc896f12fe18a444a895f13060d84574419f8c522f320cec96f0662264418e8e330c8a255a0cdcad3132106563128aae806b00d46da415588221b540aa41938bb22b2440641918f4217ba0b4c52902d9057e26e80f516b1055616c834b05d5053e0ae834f03520d7c51186a70685050e16d874c827713cc1d382e8827318ac27a8109027218ac5af41398c0e1aca093c97f12de257c091c3611e6d040627485311c5903fe07f882b069220a207fc353069a211207ec063175503ae639841718e1036e3df8d28818f031c06d88cc81d31a240a64017802e00a408d40dd817206da06dc3a30c150366088810b128103260288652818f0e9c30540af81f62b6a055c04915d9027607080490139029e170812e8143168c2cf85d70b4a19aa006c00d0b5a2c4a03ec02d033101ee01480150401019e2e78dd280b7122c2468b2c80b30eb454240578ada0efc2cc40478ba60a6a022c5230acd00fe01f8cdf0296302a01fc13702822fca01eca5b14d100de01b8d0b028230ba01bc151027a303a01ac4d107ba31f2019c5d10ba611fa018cc890769007e16c835903d60d1c131828d02f20baa00ec3a1178900362d6842c801707f408b82368013174c3c540078c3e18441864005952205140ab814e8007082c02d8003006e328a001cc9d000a326402d84af000632ac263803480070a840048bcf045e000c2278007032e0732003c0030192001a002c00300122f3c0028ca302a20732002c00b00e60c1402d8abd1576134c1c340038016003465180050006118c65581a1192200740964003803a000c653800d194600245e783dd042100760028003194e00346518009179e007464881a11956131406e401d8006329c0068ca300122f3c26580dc800b000c6538009179e00f40068ca3071a007464d80850006329c0068ca300c6327400f8713018e053464f82b70009007e00e8c9b003e395c64f401f993a00c464c82a1054600245e78055001a328c22e8ca508c632ac1fa86cb0006329c2328caf0bd6216a00ec01d193a00c464c82a100122f3c11782a30ef1000e00e800d1946018c64e803119320a840048bcf045e0a8c22b8003007e003c06382b719361de4001800d1946018c22b803f001e031c15e801e8007000c6528caf001a328c22b80630066007c3898c9b0b8a00c464c81c7003a32741508009179e08bc0058a030d6e1afc3528a8105e609c42ee85e508fe104c201815f00f500ce0018ca500fe00346518457003a018c64e803119320a840048bcf045e0a8c3bc8033003a32740188c99054200245e7822f0546002c25b82f705fe155a00fcc9f08ae067c0d18195192232ac64a84d70ab21512001c01f193e0034651813f003a3274151803119320a842578003192200de265803599520024156401f801a328c1ca8457003a018c0048bcf193a00c464c82a30e26326c13584090e1632841f08ca90996334c64881a1195500760048bcf003a050c00e8c91087e0034651806300122f3c1158caf003e32ac222844b194e3294740813b0bc200dc64a401f845632bc00e8c91001a328c64e82a300120994178401d801a328c0048bcf001604b426584d7195232ac2228453194e32bc1f5803e801b002c00682f70aae0034018801e801b00d40068ca700122f3c64e803119320a8411783d7007e32bc1e58ca1003a1cb42048ca4803b002c2578123003900d6005820b0cca0114224844f194a00d46554045993a00c464c82a100122f3c11782a3000d00d60068ca708b200245e783cb0a7e108423e403180122f3c0188ca701d216240188ca700120b3c5e7403180620acc64d82bb195e32741518009179e00d465682470bd2011464b855b0b8a32942048046808b00d40228cac808f0f8c650404583a200245e78031017a018400583e31942014c017838d01b100d601a8589194500d601882bb05660ae464f829d193a00245e782190442087401a8ca50812011201accaf08a2326c03e8009179e171401a88a9079632840238c97052609f443f4047854600245e7805500a6080413d88b306f20d9472d40358012090c5e7403180c232740048bcf0062329c7408ca5008e328c1218034808f00c4653806108ae031c0078589195900d60188ca700c2) (ReplayFast.packedGroup 6 0x269a29fc3550692211a290c21904a9025e323861f0a420f52023c5d303ee0ba4023811f012e0a6a29dc5d31792186c34542598ba209640c1829a8a6b0e9c4dc419f8c9a067a298c63109161e04115810f081112ce2b784b2803b007402e4521877e168a28dc63101fa102228cc503094e06521ddc44b0776058226ac3bf09a90b4e238831880b30b7c225805907a907b631c864f0eb21a143a986730db615ac55885d90e2e172c1b381ec833f198c18f82d2820f189432a83fd0c1a1d4c32785ff0c0218e40cf8ad10f2e1acc083883e833f18e430089c5033e2102284c40716810d5e246836486872cfc1ab835110e50b3e1a182ce89db193449883530cc5137626e884d06aa2782274c2190343068459244dd86920d3c42e448f825e196c2478aa28953184c30e8b40852b238441a4259852a0962228c4a908a112ae255882106a6207226bc4d103f607cc26644d58c420b845ac44d19c3e058408883d4899b0f5418b816286830d041a9834912010d064ca834d120509061a0824111ea23da264c325066220f2263ce1f02c601ec26444c586ba1e0a261c325106112fe5b78562886f18bc21b44b787aa12ce225816289630efc0af44a78b5a129a255c35b06aa21ca254c34906a62452135c63103ee12ec1358e1e894f0a8c192833113611246209859a8907177c1e0859c81f303e408d4473869622ba233c20700351196196846487af07a41eb83cf133a2fca232c33112c9118e32485e10442166a22ec33310411146492834d13c11126199844881ff03fc228834f06b6242a22dc02d0032080210bc019042d116618882dd025a03d40b1444b822e112a086c52b0c3a04340c0445186aa03fa151c45106620a8a22bccc903010a8e2da82a288ab08ac28283b1053d114e30e84d316311146229821b0c92169422844538b5a2b52228c2dd061a39045be4061891214e4030444f9e3e2eca225c10f005d112619888c2888f124420441ed83da17ba13cc5cf04f11116282829e8887173c3ad42618bb20982220c5251075077e0ef8198887f014c1da440f82ba103a21bc48b0811106e0a0813717ed105605d81b681d7036c0a080eb13f2105420d8be08843323c0a08d32882f1a445984307822a2eba02dc61d00b504ce09981830d250046008830683b700440ed42cd80220b32153c011054d0a8600882a0821b004408640af802202ba209c011128110260088b6481b3004406c43d380220f4a202c011171d08560088214880700445db43ff80222eea1fac011172d0f560088ba2878700445cf43bb80222d8210bc011042d06d600881b4805f004401743b58022372a1cdc76d03c6011a1c4c5a707520e241be438b8486310a1c4c5ff0c021e34213437d8d8a28920cfc4fb033d0de625f8b4912950dae30381e086cb00445bc43198aa6120c6e44169875605a218bc01102222e92075c0eb17bd0c2e27087a484b730440a88d0c83470cb40934143828204f461840c38a2e00d2060c485028502de08a86ad0c42331a031c1150d5a18840c04061869e068a02fc6211545011e04c804680bb04545d78cc68023017c5f5805d00220cc418e87d080bf017402f87bb0f85017602e87ad002216f418e8788802300443d8805f86320176060806100be0dc4185401180221e3c5f583210f8d00861168c36802302dc02f805d0fe20dac0088031036e04543f5893b09f20e9c696814118e900461b2836b016e03040fb87a70fe2078c02e8021002216440618317074e1fac08a877d01360d6c12d80630282308c5ea82810d563082031c06300be01745fd83cb1a0d096e270825b0ff606ac3c9850b177a1ffa18bc05f00ba0c5c6028323827a309a061c02106ca0dac2c880c304b61fec3f885a903ee1e9c05b8ee3036e21c408a84350fd60fcc3fb83230b990dae1b2825b0ff61fc42d481e30fae252c3e387f70c7a0d9c590436580c2017412a40c38fe2096c3fd80c3016e018c02f805d004200443f4847f07620e94236876b12850c8e13187d684b70d941b5825b06ca23f43dd425b86ca018402e86330c92191c3e387ed064613b43c785bb04b61fc40f185ad0db61fda1b6c51500610dae19287c686cb1ffc32087cb0ffd0d7e390872b1dca0e141e1801e86b3093c2d14347874a00320f2cda31b3217146bb417983ca23ea0b9c17302f205d467b4173800605cc66543438bce17b46c442958f9e0a5219dc8f30b5a2a842da88ec850b0f2414243359b6636ec1e28dbe849b093479443098c4e18a452a4307951e2e42182c39b16d10bfe32e87cf052d036e3df80db1966106c69842f78bb23682179c331065a25c2178ca3b064e264a177c141026e2fb2175ccdb0296300a174c1f702c10b9e0018cf9050233f216ac94b06dd0b4e16984e709f6272a169c9c309e22722167cdc10bd236120bec36b02f90b36310848d091e2d8435642cb8c2a187c2cd42b98132174c57342b589fe13e44bb429d853a1d4a0e2c5ad03890ace0098c82835b11c40d642ad81020a4a147c331051d0a8e2d688c2854302f45cf82a283930a840e442a783e207e401742a186c20a82151c64b0d6a0db2150c36710790a7e24586e2853b1c043b4428f864e2582146c327131509be1378839066220da137c32d064e218a136c26f04d909f613e88c7065625c213ec32f064e225a13cc4750bf9)))) (q (q (ReplayFast.packedGroup 6 0x143c28b864315e116d62df8ac289b3348c09e8d488993189c3b3440f840a01ca16aca510a2e0b54140c1630c2a188431882670626093405c8b1105f63204140890286db00ac097836c87cf076425b43d786de06ec26c83d70e721324421831d10c50f5e1f383a1083207241eb8e1487cf0dbc1f381c90795071607f81bb0af62ee4588891b081e071449244e99a4a04f46a542e796e20f2a06dc0db01d6049451f428185ce04dc65b8d1d0502345210ac0af042a191c27480568b63294c3b48a6c8b43254c53d8a0713ae1f5452c4313862637fc021816085530aa414940898a2e02222cdc4d103ea07f426642ab8056191c15545978c6217042c8c44709ad163e18183f686471524191458d80e6099a21ec65f0cba006c667843c830f17040c345458c62107c02782ed03e610fc2be858f04b9107e2c8825e87d70b7431880f9084e107a1f1c6470826168a1f0c303178e01ca0c3c33b012102260448a5101e5040e0818186839f2cd401581ce87bf0f841f183eb07be0f946394519961621245138518879716342a283cb07ba364a2c6cd8d18ca0f446c543e783d226841e58cbb00060f9c0ba8ce4887f124c223802e88430f741e88d7c87cf33c41e58cf287c30f8c1f383e107b2322a1f3cc7907ce36c201dc03b0ae10b363938420856708d408a82cc80c716041d782b30b860454031843f03010fa623d802b01c6101c3388ad687c70fa41f183db07ba323a1f1cc8707c636fa2c0c52b0a5a0eba2a2cc67078a31aa29dc53b010e0e3c25b44dd93a6210c4e689d709ba2692131c5450a3604dc4a8803e82bb10d42c640db81b621944f7892f1482098c0ae8cfe8a8b250c2a285808b2703ac523445984361162207c945121224644a4893f081e20ca2c8c58904a9163607589c08647297c191813d0b0327ac603457b8a0613ba0b7cbaf02dd15d65218a4914b22e2453a457398ee2a0c63f45358a6a26f22b8ce8d02c115be2dd825e87d336cc6d683e918e9014602883b28acb0ebc01a42fd85fa08b41198c5e85fb311c1218d6685f70bec17e82f91a450bee17d8d6a84b7295c1d18a468287050c12d443d887a10322b1cd51027a34ca2afc053075e0ecc2208b1c8ab700ac00c811a8ab3047c0b040e981d2167a22cc2dd0c921162074c6891c2e03a22abc51303de03ca2aac243047e08cc6a94375857a0dd22a6cc57078a31622a4c1410a8a250a191c323128515161ee83cb1a5d14fe0a58141185514ee028805302c1146e0a58141185600fa28cc84913fd03c607880d1078a034a0c8c5d903210b361d582cc89df13fc2778a6280b301641b244ed9e263ca40b042cf859e371c6c385eb1b7d00f652d803c89bb11c43138680899f187c1cf44b38c3e15b425944c393e2098c49944a7874e2bac40b449994c606ac433447784c624d2239c46b149100f653085390079109e70f8163009e37ea20fc58f062110161d38b4b156d0f0602885910056046a1cdc62905620c041d384270c061cf21a2c4710d010d062af8e7504610ca63918673101a1d242e443258e0e104c202431f88e62222184c871013611dc2b3430782ba0d1217ac081052d0b3602c8162803b0074354404786620c94023833311390b06160893c85570efc28b8b58853f0b0c48f40099346100c004429996120a640f388f684e318c45c040598c4201620cdc5ad0335018e295806284b308d416642498c4a0c2211dc48d0475067e16e84ce818309246684047808e2e0a05bc1e316f5011e2818046811304545374047808e146425380b7063e0304044819f0cf6252c22881e3020a1db436d87290c021d3a0cfc519008e0d0431c8519008e02dc253831f0182022457a845081832e7408a83070682331c31c83a1163e114205bc04701fe1462044c089123a0d344ed408986a60d2448740478c9a011c1948a510d620cc417a83310652022435881f70a32129c12c80b70ea6193c300863909862b445ad89b2816f129c39187ef04e22e141cd8a08808f140c05b80c103ee0964358804681831ac40fb86470f02122c3f281170a0a057c1b7829f077e0f041d88ccf0ba6020c28d40b78a32129c0cf80ff063e030405b84e109da0a0e08a830716d5030632482dd0436252c188810b025902de22882830c9e1d443a9834101fe189458f86db0ad60e840f180b7083e03041a689db05562772060c6251602247c060890a883f03fc1418b1f07421b6c0f180b70ad6193c3a88753068218941a9834916022444155c4850556126218fc31f124e0d344f1431f86a60d2448b419f83ee09640cf42838c6e18e459c8349133509c64f98349143107b629f89d9069e21520cfc6b10652067c023c0470c6a146411284a70c9e1d446e78271050607b418f837d13da0d24507431f93ea0d2450d41ed83da0df42a28349063e265a0f6c41f03da26a220fc349063e2662138c4a70c6a09c44e3837d139d0a0e14189d0865302240fb86a8850710643704271864a26fa044c6b10c6a146425384dd04e2022457a86f6811307dc12c853b011109c6138828284b316ec12c40898a060222138c3550692213a044c4a70c6a146432787530e4621440fb84dd0a922f24044853f1419022630f8615094e193c3ac86850ea60fec1d287c908da0ca420f85d70772022413885a28a93214426e86b1044a2e1429f854583da) (q (ReplayFast.packedGroup 6 0x1342ac824d04a6039c725803b154e144c2ac840f00a208bc1d9405181fe0b2c27483db1a3e04f46a2404d80620c4c07380370076141429184be8087104c1cf4031806e010c0098023016a02fc0db809b0236148c018850b0f461582018c043016a06dc3a580310086004c01180b5036e026c08d80a5006d010e318804d008601445e481f705d2047c02483030c2a186c310805f00610146028816102c607ec1ea8043000a0b84051812e80a301342ad804300a22cac026855b00860dbc02c806f082a0f840de8bb301fa07bc0238b7102b903f631880fc820f365c6ba85c51b4103f626d8e0309260d9206dca5703c227da02cc04d00860f7c01a806f07c20162037c0430b99016620a836f10e210f4318857d0b0e01bc0fd80f8808701343188043179207dc17486210c36185408f804900b2017e06e82a880b32a9c1748bc90c36170c01b844109c201641b783030b91016620c8b710b5a041c42886f7071207b2021c04d006e010c02f816102c607cc0fd82e1005e2a9c1f08b030c4218542ae851307ee03f41b7805901b603fe0238b7080b3138407f836f00b20efc1e5405f954e00dc021804d10e215741b7805f008e2dc41e080db886a38841e5405f806e010c026855d075e144c20a836f10e210f407f84e100b215141e540438086058c170858c80872a9c1b783030085016620c8b710b5a041a026c0370c62148c02c8bc903ee0ba4310861b0c2a0b7c225805f02da05a406d8521009a0aa206dc03700b2017c1748bc90c42185408b852302da03f40af815280bf016417481051792186c01b85230a0a142c251865b00be10542ae883b013a011c20680eb029e219202fc50b014a0ba2021c0470085016601b80db00b2017c0b1405981b600dc291836f021e045c090816d00b20ec41c7801b060605d42bb8cbd0ba905d6023836f02df2dc40abc15702bb348c0a08c6c82af05140ab8c0282a7123c01841218c420d5a02cc3ab00b1036e01b852306de141428580db02c2058c5d881fb05c20f541c6812f04ce15740238b71007f0bbc01f853f1805036e01b850b0a0a0dbc08784a30cb605bc06e855d02a621c402381b316e2011c1e5813f02ba10d406d859280df0dbc12f825504e616241e5806f0a9204820b7c0370a160296282804706de196c021cb710b9100de02180b5189e0c4c3a580bf0376150c2e480370e761cd43f0409b8e96099a021c04700862f240fb86210c3618542df809b014a38cc0b740a58b96026e0218bc90c3607dc31086150b7e0b7c17481bb0896026c719836d0147185426a409b80860ba45e482df0896186c0fb86210c2a16fc2e182e90946128404d850717920b8409781bb0a82176a04dcbc90c3e185430d86210376145441d83bf08f6108c1914043813606ec1b780a3008605840b1861b0c2a0b84052818304a605640398a510501029630a8e33008e05ba021c36f008e06ec052831300862a6425a811f04a609340ba8cbd14a22c4417d89b682eb011c5e08ac314a20b3c2d0416f94a20dbc0dd8b7118da05446a440a583761732051c5cb013708f40dd836f013632f4052816102c605bc0fd86210c36185417083d5071a05a45ac80a3025e15ec14040a5813606ec08781751e2202920bac09b037605d425a810f014905d608b810f047a026c65e836f008e06ec318817503e60bb41da807316e200c4165831304a602ec2fd84e9087a0f941e7858b1b2905d608b823d013632f41b786311c3e188430d861507aa077c0b481c5021e01cc30a8621168d02960398030813703fc11e81bb077607cc0fd84b70056026c11d80a3014a01cc13380e981ce0c4a052c1630c2a2bc428a80a504a6093411740a58376099c28a802b03c61a447a284cb07ad026e1dd81f303f612dc015823d0376128c25080a51e22028c04d85cf08f201cc2198e21064502961dd82ed03e607ec25b823d037618c407484b5014a05d428a864115e105d60158446814b0dbc04987ab015a02940ba81c881d30eec17681f303f612dc01583b506de011c31882e70626094c12680bb087a12cc20f822f01d10b9e25182ed005606ec31882e706460e541cc8467083e188a173c4a306de04bc265827505cd0eee1b7823d008e06ec0b08e1f0fca045c251861515e214542b7831301ce01cc5b883ba829f27bc4e08a41029e28421ddc3d50b760efc27482cb079e0f6c6c542cb9a4204f46a3423d86de08f40f981fb096e00ac1dd83130306094c12680e701762f0421e807307ce0b2c1b78047165610dc2bd82fb09b90f9e1dd8313047a07cc0fd84b7049a094c5e0841f005612421ddc23d03e607ec25b83bb0376076401843bb847a07cc0fd81bb07ce099c1dd841f8c822c5a1ddc23d05da07cc0fd83b5008e0dbc31884b30c46024c5538b70847b0dbc02381bb0c62058470f87e5022e188430d861505be0eec0ef823d083e0c4c5e081831656025c2bd8bb9162224aa20fc0310962196a11ece1f05be1f941dd8161022e107c1898bc1047a025e04b825100ad107e70f82df0fca107c1dd44238996073c1cf441f82c20c0c25084a30376387c30f861b0c4218c420f839f0646108c23d45db8b7a0dbc01b85c9028600f42d484188b9b0c0c01845cb954e145a2e4c5c902a204f460145c99a06050461245c38b762fa22dfc6310626060c05c82a88b6f) (ReplayFast.packedGroup 6 0xecc01a847f0572011c2f1806280af16f4170836f008600c40978057071a16242c1805d03de144c03ec2fb06de011c5b889d505ee275a02bc0430b7a015c0b08253007f00c40238b7105d20b8409780190c360dbc01b85270c6219c45188189031a023401f405785c2010c09785bd0c3e18541b78031022a144c02b85a304a2011c0b740578b7a010c01881150a260b84097836f008e2f045b8831302ad010e01b80310f46149c0218bc91c3e058c0f981fb0216015c03e84d71c2e19c404080b50316025c5be85950105025e32384a90b1d01f601383bf0429015e018804302c6042c70f81fb03e62f2432380370f46149c1298057004e020405e80bf07fe01f42c18083808e018a03ec58f0c3a178c1ac405786de165c0238b710125010e01880370c8e010c3d1805709ae020c05a831304ba1654023806480af191c310804305c2015c1df822f05760682021c0370f46169401886a30a4e010c26b8b3d020a011c40c8807102a13e42534043808600dc3d182e10c3e18841b78647004e00641df809706b205842c7804716e201cc2e440438c8e00dc01885830106006401382e10c36188432386a300fa026c1fb875b0ce2037c21884290085026e170807281070b7c310852709ae004c040874b07ee0ffa03ec3af029e0282035c0c506e501960078087010a0dbc40c8b7103c9018e042836f10321ebc3f3881b16e21be201bc031006e135c59b80470a5a091c5538819101e20144098315100d010648c8349125500de032803704d600c401b80cf008201940238b7106de018c1c683930056015c2ce82890b32387c20f824d025e055a031c02d0332011c1b7805d0b6a2dc4035805709ca14346c780631ae901962dd803680c70e9c52b847713ed00de020806500ae018c018804706de2a9c5b88037014a0e34347805d09ca14342d0806b0b52367a01bc28902c613bc28a8105022a35ec6d08d9f0bd200da032c06300620104023836f0b7a2dc403280a5071a0efc347805d09ca143403e806b020e363c1d38a5680cb00c40208063008e16f45b8836f0c62020c159838f0722006c3ad8065085601f42d0809b09ca14340838d9b08e229ca04dc5bd0555020e2de856d00ba020c5bf809a810716f429680190056009c1f4809b079609441f1406380c60e34018805d06de0efc23d8047154e13942868082818731940a08d1e81072dc42ba8d9a80c700c41b780db0036018c31880fe80c7018c020803100ba15b4061808281ff16041d7811505d22d72050c621099d018e01880410b7a15b405083af00c6093c35440db80820e740618031071e0e7402080a080c70064015802701420f8c28a8062818716f456240a180ba0284041c0830b31028623d805d0106168c12880c2810718543238e1f0a1a036a020c031014201042968b3709ae0e3402e804706de0efc5538b710135010601880a1014a0dbc02084d7010a1d2c2ca8b370cc2020c0238aa71032203c40287af0fce1d7c3e94041954e03fc0508595008207dc12b404181fe00c4050838d00ba16541cb836f014a006c318825704ba01040ec803b05aa0bb42c540ff8b060282052c087072a135a050c36f00620284052801b088603fa0a9cd951b360f3c6cf406b9402274c4a7806b14a9048615883b70e7a0c0424b40ff954e0dbc052801b00620284296875b008e2f045b880ff086200c4050852d166e06fc26b818b005619c207fc03100ba2cdc0df84d7005615b45bf80730a22139426c40a5814200c405280ff11f2183c57840ff8062028404384d7008e0e3c02e8b71014a173c1b7851714a22e6c3ad40a58062021c26b8047005611842f18bc10576048407f85bd0c82029207fc36f16e203fc3ad41218ce210a40df80de81ff186c113809304a6387a067ccbd15e218540b181150b6d0286050803101fe04841d78115019d048602e8ac281ff16f405040e980ba0e7c03784d7001e364206dc47b00c60482050c0a117920b7c0a98a6b0975028601880a106de053c00d815301fe0a0c1d7851901d2036a07fc2830c6217d452883af006a048418981611c3e02e405d810b0c421854640807301fd054e01880a1050611ec2b28bc106250286018815309ae02840fb86a90a2d054e023816b101d028605080190ada177c018804716e216ec1b78517083e0454354852b0b3e105c126803f0da214740c740a18ada0064015802706de053c00d80310a2e107c28a847b022a1aa42958259086e105c26f852f014203b4126803f08322dc428d85ad08363042050c4e106de3894127803f01422dc20a7c4610819048601a825301b503fe07f847b08fa17d4073851881ff00d406d8183007609441298b1105f62ee448140fd86aa20ca06dc0fd161e036c6d883cd1b5503f619a82851b5a0f3c6d340db87b20f1c6dc409b8a1a13942a08a5d1b3901be037809b14a9017e0238b7100bd02962b68e210a11017e50089d314ee0b6c02f40a39b1e35d412d806f0986026e1d183a7148901be1d283a7147901ae3ea8a7680bf28040f0894e80b3036c49a4051840a04ba026c35b06a6218a022c1ab035228ba01bca5914ea1bbc5324031806e00c4189803b00d6392c073804d008a15640fb825300a207341d740518cb215642078050808b00dc018803b0626039c022804d80620c4c035804d0ab207dc018831300d6))) (q (q (ReplayFast.packedGroup 6 0x21ca008c009000a0a8c5ce894b020a0cc452587f90ea61c0419988bb0ed222fa004c503000e0a8c3fc80090ea500363f7891c801309045f14007800e021400685d305e9001e07780090cf607d40f1894b009e0b7431880070546057c0488065002215a420883010eb2140c3fc40658c9a0192077c0090cf607d44a5804f05ba18c400382a3021e0ed40af809106490036004867b000a18d40f1800d02e902de1d388d480b3086c1178257078604a415340098546001c281864d105e086c12b80b70345001e0b882dd000e03bc0b585d10012009c0438c4f0ede1b0c00d845504e2109a004c059000e05c4077816b0cf607d40fe863503c6252c15180570312149c08584cd01b20efc0bb8475001105de1d7817516fe05dc546845f0d79062616e807d884e156c36182a106e1015e2e8867b03ea252c3518505088a148c373805700fa14ec726801a81df05c43268631000e05ac2e8815f01de2e742ab8b8081df05c4326867b129603bc28981ef01f503be0b8864902d6001c2e886350cf607d40f1894b05ba0164373810f16aa050c2c286d90a4617440ba834709c201f414b40a385ba008c62780ee80c7192416e842715f239bc18740078146192c0b882dd1c3e078c4a5864d02d6174402c82a30c6a001c528851702be05dc07d80f302ea14b4031813282ef1b6c1be8b74800f0b7470f81e305462e74087816902be05dc05584ad189e15fc003417783761eac05681c702ee2d32051c64d00b205ac0b887570146144427282dd1c3e078c4a586350c9203ec0af80f302660d1c0ba418382160022051c17105ba387c4a5804f03ea12dc5ce863100b2193405182170a2a057c07940a38666028a0b8c0590c9a20ba0b5c0590c9a170207dc2dd0c621924213819f15f203ec2bf824d01e6188a09bc0250026080a02cc5bb043604dc0c7800505460bcc0b585d300b2062423240598c6a149432681710c960a8c282822b02ba0f0c18681a306ba0162094c12915f105ae002864d0546130423683a5033104de2dd8005026e174c0b584fd05460bcc3fc81830eb104de002864d02d613042dd80050546063c257813705e5064e3f183f0826f0e940cd846b09fa18d43fc8533032609943a986e5026d063e0c7819d0132174c14d87df03e22ed40ca419d800a193426085bb000a0e9415182f308da06660c981a2832b086c32483ed171604b20c8c72715f1063e002850305460a540ca416b866205aa014c02905c6084c5aa418d82ba0fd20c5c6550c0a132202cc5d90dc2064402c8772831313dc560418384c2068a0bec35f0ed900361d28503001905d61988333117105be14e87f882d70cb44b54169866211720b3c3a90935057e00284ec82bb12340b441538c7606720a7c0811426198414d41438f9e2ed4186413787f611ba099c10b05ba18c40fa831707a60c143474107810a2cdc33082f481ff021415640fd800a18c42bc40e98146237427588ea81bf22b41988bbe81b7284451c83f91451033e24388d88017002c70f81f5096d028e28084f111b5001600282dd0436028c323830d189e0b74318864704360c3457c8f1f14e204a41b240ab822e10da052c5a90735028e22c800480df01bc431834f13cd0286210854c812f078c264408d89fe0d12041c6270a95000e65d8cb9000501f604e80ab0acd01be1aa834910a5018e009806280cf3c7c00d406583de144c1664063804e0ecc21d405f849a050a02cc4690651011e51c886b008e05f45394057891605a422589e4809b0134495804d01f90116022886280a30d4c386404794720d54435404383021b043098b668083018c020403f807e052409e8cda807f33bc09b8d02806f055c2ae85c8806300c41b3836313b100c64cb8361134d001601880370c6200141b78057007e019c3b7860f0c36006c26b8af102c60e3c08a8513068100fe01f81f7006e00c402b805103a60dbc0238aa716e2010c08a805d026600ea02bc031006e18c400280470f462dc41b780570b9e019c3b784750036024c26b840703061a6202bc0370f4600fc0188005008e2dc435181fb06de0ebc037805702c6042c5c986310b763644007859080af07ec0fb852705c20bb4338818c807f0dbc01880370c6200140238e1f0d52188430d861513fa019c57881df16e200fc021c3af0a2607bc051403f806200dc0028e1f0c361aa430a8af1049218c40238b7100ce27f416b862106de073c02f80591c3e188430a8af10c3e1aa402383af074e16ec0748d91077e003c26b403b85de0baa002caa7006200fc01d8031000a058c08a80431792387c028836f154e18c40238b7100ae0ee41cb821d03de144c2c5838700f9015e5538031008e2dc40028e1f179200fc0b181150086014402b4063869a0d4c4f3405786de07bc2898153096a055a01fc031000a058c08a80431792387c0288aa704a6144c0ba400580ae2a9c01880050077135c05f80bd008e178c032400585c2010c0978057006e2a9c0188527010600fc0b381ef0a26001401d8062807f020c0b08057154e010c076824d007d020e01382e1008604bc02b8037154e00c408a82ed01060ef40f7851304ae08640da80628107015c1448bc105da0c4c12f406386de2c441b7856309b22dc420c85a716ed015e0218031006e149c2de805709ae004c05a80bd017e08d4189814d0a26) (ReplayFast.packedGroup 6 0x129c1978a3680cf169431f401f803e00d61978a1a803f019c5a2400d801203bc02a800d0cf6078c4a58105119e0e9c27c849d0e0a0c0438f88e6801b2bdc0068055001203bc00f8035129619ec0fe81f5015e057c03180d9041606c40568165159e0614726843c806b057c33d894b05ba1914316850f09fe056407980fb026603242cd847b0d1200d207ac3271175015632287cb01de003413d800901ea09f402a85af02120cac15a4109865618fc060c32f12c9015613e80f5003e044c1938055111502961d387f50dd603041f840558f0a015405240ef81aa2e740dd800d02be18b416e800b0c8a252c33d81e3005a085c3d580ad0286056c13a81c7019616942a08b4d067203dc1c089de81ab2bdc06a40ed865e259a06ac6451566002407a827d01aa09d4004827d01ea03b4197832b08e2259c4ad8153066e1ae44b440ed801209f407a862706560cbc4b3847116d903563228ab30012189c13a80ed11122234443834901a903b60768351063d03b615f8369064e22f42388b28816f0cac093403d85ba19ec4a581110216022c5aa400d95ee025c0768009007a02dc006832f124628b450a841d153e1764515400d865e003450d85af09fe0e9c216872915de252a006c2dd0c8a16ac27f847100d2003416185f30e821d0c39f87230802102c6e7841104960fbc2b485ff04120ee418684c50b45003648e800d074e2d3a05bc03d01da002405b88e9119e21ec46085a909f203ba05bc01f0c4e13fc0848881016e23541a98120821313fc0d885a908e20c64238894710e903be1a9839a803f22ec46383a70fea16a43758719003d00f600480ed012e00f4077832f124628b413f8a2a81df002401e832f173a189c27f80ef021210bc43081ab0ec609d450f41098b5e189c23882c30be61d043918cd5130e217a077c627125220ac046890a807b2e7416884ab0376189c084803d11d2208c43d85a9058a1c447948c230dae0f7470a403d973a09d425584ff05a22f8c38c80ef0aa211c401e410985a2230446384ff1595025e32287cb012d0406197832b11ed025e00480ed0202025c1978108812f03d41a1810d012e044e19382b4812f189c193809711150436444813911750406076827502020cbc0808009021309f407a81ff08e209f4195806911ee0b0c6ae8c13186d040600480f5068613fc004827d01ea04045f1870e8203189c45e8471020222fa07ac0f5065e0cac4b540f591220c9c46040ef8aa621642a740ed95ee078c33d8009053205e413e832703620cbc43685a909fe0b4a04bc3a7024102166b082431879010e6ad8243187500860218555004230ca021c239045208fc61f4009800a001c0048aa70f8a1f9c1a5800f103215ac021809701fd010e2b587c5001e32d43d7815502520414084877f02f6201a004c009000a001c482804306920d2c4b940678b5203ba032c3a70939016e1728ba680b317fc2b587330cdd00a62a08a5d1b85007e27c847103250026482800880232a940b34009800e001400480f5000e00141d3898509f22c12004c0090052007c3c0848b0c9618bc10d80110b76120c1178257089e076a00fc007000a00a40048add088a0e8411587810a0a148c003800505e217642b5848b0c5e004408c85a90fba1b7c26083f3003e019c0ee4029800e001401480090c4e2b7402c85bb130a14e4244851f04f2130202cc63b0c4e0bc42ec853d0a722612021c28f13cd00a64c083271441007e0ae83f5075a044c0bf4009800e001402186270052002400f865507fa1c0c003800515ba016402d89730276287202dc627051e0c9c1b0897b11fe0dac583401f8012001400382f10086189c52885a908e2029456586d707062872004c0290012001c00285bb0916016456e856b0086189c32a8e35058e1b4c7728385003e25cc47f8afb175211a457e86ae803f15ac19389e712560b6424f801f0a5609ba02cc5bb19ae07e402c4009800a001c1788043000a0894003862708e2002457d8972801313fc23885a90c4e0c9c3fe880113ce09a43ae86d715961c645f882a5035e069c0a480091cb5010e1468a2e805300a400380050c4e38d46e7810d00c900a604285150af616ec0038627005214ac2a08a5d0376353c022837b129a1262014c05b0c9200a410d804302d205b40088b55005e0e34076410d864e28743b28a2081eb17c450e4085800a001c17885a90af6021407a8327073625ea07ac0a514390216002800705e216a428a857b0c9200a410d862702d605a41da816d03020044042811880230b9407a8010810b063408683f5010a0e343b0875c82d714a4295847b010a06ec36b8d4d070601120b4c01508ae18845aa412983d605f2091c46d16a101561d3805481ab18ec29b87450ec501562d48471050e1fd425e84f30dd61c643a08bf107e2154c2f9805501aa0e040cb8b2681df11c45ab4085948611cc53a4047940a011a032c98b12e6260409189608023086c57c400983d6189c0c54007800e0a8c004800500ca0cc419984ab00222b3445d4011800e00240028065066612ac19880110546021422283a116a62312042c00706620024002833300ca12ac31a82a3178622f2032c009000a0a8c5ce894b020a0cc419988bb117e13ec0b740118012001400382a3002205a419880650ea61fe41998501118101963138333130e)) (q (ReplayFast.packedGroup 6 0x2be45d0845309a616941f18f130bae011427c82fc808b230c43e805111d9010e731824d1c820c3201ec8c311ca209446888ed0c5206b2012c649001a252c16e819104421c9c01240358cf60032014c94b0019009e22488ef065e28d2001c00303d20f140b98d3d02e61d1c6754023964615cc1e883dd1b5100463638e370ed1003e325805a801b003c00680070022263a009c7090ed10046006800715c9003e0038ad4801b001c482826c8017021411f823918c100262018438800f001c00680230012003c3f3867b03c62064401834916990026013802305ba00343188009000e19240058011173a19ec4a5810b01b2004c2cd81f514e20efc32e81430ce2109406580950052088418682bd0b4500a61b8801b01260e3c0768cc08027252c06c8111021619ec32482dd0c62116c100808b15f20c3400983711c820af47318207170e1b6404f40138c92076c2698f1d043d00460058027004600340048011002619ec0fe81891295004e4a582dd0a623c4c02b81868023002c013802305ba0024263864905ba148c3c0853104561414789867b01160c34103830915e5002e324802700460b740068009000e002c5ce867b1296044401e81e303ea04140c8824d149e004c0218011030604cc23a818680230044014401391ba23c446b88e309ce0e9c53f400b8c92008c16e894b0322088400584270049002e01180450cf6078c16e894b032209340068007004e18c4004800b042e061c0378013008615ac0238035009a0e94068404d8742020a023c3ab08ea08c420383770db1011601182dd001201142634011802200d2022c02305ba00244a5867b0322045c0454029865e2872013c023004e19ec0fa81fd1296011c05782dd001a18c40048007008a00a42d2804d02160c5c204822f049a015412280cc80ab189c47588c911ae238c45b84f50a6620b2026c04500460b7402380270cf607f403e894a808304f46004029808a008c16e80470052009c2e8867b03fa18c40fa894b015e192c00680090082042c2048143084a0222020c0230cf6078c0068009000e0104021806f1699011601182dd008e009c33d81fd129600340048007173a01840dd8e47015a0b441978044808301045a688f0808f00340038023004e252c33d81f5008e144416e8191049a1394004810500aa150452e80691919011e5ce8046808323241aa8826806b0cbc508402780821694014802305ba0024013845b006a192c026894b062e075c0e8830d08c60dc2026c041004e0034003804d03c6002402c8627058e0e1471a8ee500ca0914197805e80cb232441388b711e20c1c471405f93ce0a2c51c405980ce220a020c00d00460b74004800700ca192c02f867b1296078c088808b061a0d740208be309921dcc02c405f801a0024003802703c601345a6805e80cb008c004806500e1015647588c911ae015446e4071801a00240038627009a01c402682d10c4e23ac074876311b901c61978a2f14420114275876280cf0cbc495402980460b7400680090052019c33d894b009e01c416e86310cf6192c2cd81f514e219740a18425030d01c6045820103ae192c1868f1d170d019e0068009067600a400680230012252c031867b009e0b7408784370b82391c0484061821e02aa014c00d00120cec01440478cf60b740c8824d0c62112c2a08a5d01ee085a014c02305ba00340048007008e2e7433d894b0a221394082806100ca166c3248191049a150452e802901ee161409983051b8a36f42ec80db065e23c2032c6490079011e011800d000e01bc33d81e3129604143138b4d008d018651d8a7514b20154532405f91e2010e1978a38806b1924004807b00460b745aa808b009e252c01140278cf6008a009c6270025008e004800d105d004e41388dd116e0184471400d801a02f401186450012009c16e80130f4604b4012c371061d004e01a80230026009433d82011296041c08d403584ea19140514027801a002400980270c8a00d40328e330a160ecc02f83a7026e02d40098e6301fe04043b8804280cb38bc006808701aa004c01383b3010202d405f8481086a0024011811d006a04dc04b814f03720cac038405f86561eda01ac00d00121e1c1938790801b19140ad85b90c8a00340ad85a51c66142c27087a30012017c03380b705ba252c0828f1301e619ec08581e316aa161401a80fb00c900d65a2856b006a17643ee8a9d0256110450440b7801209f400687a300be030406786451c66138458680b681db0e9c06840cf890e1214195897c818300343228e330a160302033c6451c66002428587a300ce0b7407740678c8a056c2d28e330a1613843d180090202019c0f380c1090e10141d380ed0f1a2572060c32b0181017e00686451c66056c00485a50a161e8c02f867b03c6033c07a88d4819f033c1bc80fb8e0a0c0456340f5801222ec469876d169a1c8c1bf8aa881e71914719850b00c503be01e84c680bf00343228e330a161384004827d00ce017c2438b0d120e049a033c06706560cbc4b44067917e0c9c447405f81ea222a02ac6ef06f6138a00fc67b05ba06ec213805f0621003657b862d00aa252c077800d003e19140ad8067020a00242d28df109c20cbc2538a2a80cf0cbc50a401f95ee0154077800d0c8a056c316867b129600240f181050b4a37c4270801f00ce) (ReplayFast.packedGroup 6 0x25800706de002c0188001006a00240028003003a13d400682d10376057c612814b001d00360028009003a002c018800309ea0dbc01a815f001a041408580730b920694007c011001d00360af836f006a058c04d803a8007000c023400b86de003401a80050cb6002c009400d800200d40048005003a005409e8145001a0c7437888a2802b00d40028017002a00b46814017806a00240ab803b0b9206ec08a850e801300d4003836f000e0022005c13100350026015800b0f4600140048163014e006a004c02b002e002c0fa87a3000a196c014850b02be00cc2e480370882027400480010031005e015800b0f46001403d812f002e006e01d8725007d005e00580051c62005c0144019818e030a00bc02b000a1e8c005815f006600ac002850b00f6116c0178651092a007a005c005000e006401587a3000e004c1b7815f000a000400d80370076002c09f8017071a009c075843500a2227a00bc14d017e134420a4013825e196c1708236801700ac0118005000e057c1b786411c66142c0008033003600ec00980171c3e047c310804900160092009c02b02be001c1b780050c8238cc285800100760414011801b004200cc3d18e1f030a188430f800b001e168c09a87750025008e0158021000a001c0af836f0c8238cc285800100661e8c05e8131003600ec06e81051c3e03640c286210b46003c15b8293004500860158005000e057c1b786411c66142c00080330f462fd4098801b0076041401082930eea004c007402386de004c01187748027001443b8875002621ba012c0dd000a0dbc0e58775004900d600380050031004e2738013041900ce0008043000e2e64049403184ea00aa014c0050089009e070803880130ebc029806d0a4a174c004400b80160aa2011c00b03bd00860058078803f002c0ea401d8002229c18e88c080372e642e4401980022e62007c04b000e001400088bf063a2292005c6310095000e18e804b000a22ec000c321009600ac000801d0f4608940038277152601dc44c8e471e263ca45448c130032007c02f8003065e20f2000c00b004200740058225009a142c3d1803d0002157c01181e30f4608940038e2f001e01ec0974001844a001c014801b00c214e40004023800e0134717805b03c6002c112801d0a16011c1b7855f0882008c01a8057083201540184023874614d2007c00700b61e8c02080590592003a005c01d0f4600f4112804d0a1600bc3288631000e04c42c4857f004e017400586210192387c49b804f0172031407c808b0a8e2e34030803300450176014801b01a602a425c80008017089400e804d000e1e8c0178651004e15fc01e863110f2188c06282ed00c2151c29c800a804f00bc3d186510a16162400381310c622ebc0b1861b05be21e40b0855f00ba149c01386930aba098a02ec0dd04cd01361128044803b00ac00e8225000e38bc026403d800e0cbc4d5401d844a00f418585b3044a001c032847100960cbc03489b10c4e018c0238995011a20f400e81c300b90196003832f135d018e23885b309e60292030c007065e0c844d6405f846e1344346404b80562a9c003804a801f003c161812512050136026805b86420cbc4da405980b208b41198c0080b32ff41218d0e80af08b41c540418f4a00bc02b80410f4601640a5814119f61c9c68d40598f461574003815102960504676865b1a01010602b87a3000a317461b855d1846001c03d812f0081015e3d180050142160c0038057186e318c2c4857d08b608442e3806b18c219a462a405787ba035c6ad85831b0604fc6bf844d00fe001c00285890afa116c03d8d650422171c09782af046601ac6c08d190d2e1dda02ac5a9074a048a028c31d11710136463831d000e22aa025cb3b110a012c190895480970cbc4424047800e26a419788a0805f1eb4015c02b005d01163d2803c807321c404e84a5007100b639285708057001401e401b803200b40228047003600a430b860f003200ac01683f31c42100c0a380d101e20f2404885f50b45006e32e8cc50446024c00d8abf05762eb409585f908ea150c107404780320114015802d008e3314049801b019a38842018b99047203c405880e305fe022a023c019008a02cc0238edf0051011e015802d06ea330c04980cb0ce20be404a833d019a08b444d404584ee398c05d80e71c9610f2021c00706dd008e29c8022807b001c06f4015800e069400a8f13007d0056723801500e500d66b4823318c900be003895880530dbc00d402780960a44100400f801e0a7c50f402590de0c74439401f800a3c4c13b8075046e0394081400f85920b02006c89d024a22f2003c00d000e1fcc193832f0f7a00143ca400d801a003c33d80250c960b740b1804f0cbe00140038043004e1e8c57b82751c66018c00f81f50b360efc014818301323b8c3d44029875e11ec078401f804a192c0078007001a00140138e3309c209d450b8af705ba19ec0b1804f0086023c082845101160afc18681c1019a0cfc243831b168616c2007c025001a0b743188a710c96001400380270f462bdc01a802900c2013c02281f50b3600bc21f83eb001e27a42bf84e1007a0cbc00f85b314650116003800d000a009416e802900c2285c3148035009e009c57b864b0c6201ec07e808b0826))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27010 : (runProg 6 (evenMask 217) (s27010,get4 s27010 0) p27010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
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
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h88 h93 h94 h96 h100 h109 h114 h115 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27010 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4463 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u114 114),(R (R Z5575 u93 93) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1894,(R Z6753 u88 88),Z1894,Z1894⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5070,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z5886,Z1079,Z1079⟩,⟨(R Z2081 u100 100),Z6867,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3331⟩,⟨⟨(R u65 Z428 65),(R Z5208 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1359,(R Z6192 u88 88),Z1359,Z1359⟩,⟨(R u12 Z2261 12),(R Z7191 u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3708⟩,⟨⟨Z680,Z5388,Z680,Z680⟩,⟨(R u28 Z1618 28),(R Z6500 u88 88),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u115 Z2644 115),(R Z7709 u88 88),(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z4121⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4908 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u115 Z961 115),(R Z5623 u96 96),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1951,Z6781,Z1951,Z1951⟩,(R u121 Z2963 121)⟩,⟨⟨Z297,Z5092,Z297,Z297⟩,⟨(R u7 Z1135 7),Z5980,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2175,Z6893,Z2175,Z2175⟩,Z3428⟩,⟨⟨Z493,(R (R Z5239 u96 96) u109 109),Z493,Z493⟩,⟨(R u28 (R u12 Z1402 12) 28),Z6272,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7260,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3775⟩,⟨⟨(R u7 Z723 7),(R (R Z5427 u93 93) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6600,Z1712,Z1712⟩,⟨(R u115 Z2664 115),Z7793,(R u115 Z2664 115),(R u115 Z2664 115)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4960 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z985 28),(R Z5730 u109 109),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1981 7),Z6809,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 (R u115 Z3046 115) 121)⟩,⟨⟨(R u71 Z328 71),(R Z5120 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1193,Z6040,Z1193,Z1193⟩,⟨Z2217,Z6927,Z2217,Z2217⟩,Z3510⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R Z5286 u109 109) u114 114),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R Z1469 u61 61),Z6340,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z7400 u88 88),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3827⟩,⟨⟨Z811,Z5462,Z811,Z811⟩,⟨(R u115 Z1808 115),Z6672,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7845,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4988 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z5799,Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z6836 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z362 71),(R Z5169 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),Z6112,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z7049,Z2242,Z2242⟩,Z3613⟩,⟨⟨Z618,(R Z5338 u93 93),Z618,Z618⟩,⟨(R u63 Z1557 63),Z6424,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2503 u128 128),(R Z7519 u88 88),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3873⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5515 u93 93) u96 96) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1833 36),Z6725,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u115 Z2858 115),(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5598 u96 96),Z917,Z917⟩,⟨(R Z1919 u109 109),Z6758,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z247,(R Z5075 u96 96),Z247,Z247⟩,⟨Z1088,Z5906,Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z6875,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3372⟩,⟨⟨(R u12 Z456 12),Z5220,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1387,Z6216,Z1387,Z1387⟩,⟨Z2274,Z7198,Z2274,Z2274⟩,Z3716⟩,⟨⟨(R Z701 u94 94),(R Z5399 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1666 1),(R Z6516 u88 88),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u115 Z2649 115),(R Z7729 u88 88),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4923 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z972 28),(R (R Z5630 u96 96) u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1960,Z6786,Z1960,Z1960⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z308 7),(R Z5098 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),Z6000,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,Z6897,Z2186,Z2186⟩,Z3458⟩,⟨⟨Z535,(R Z5244 u96 96),Z535,Z535⟩,⟨(R u28 Z1407 28),Z6288,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2391 126),Z7266,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3782⟩,⟨⟨(R u12 Z770 12),(R Z5433 u96 96),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1729,Z6620,Z1729,Z1729⟩,⟨(R u36 Z2678 36),Z7800,(R u36 Z2678 36),(R u36 Z2678 36)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4969 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z990 28),Z5750,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1990 7),Z6815,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 (R u115 Z3059 115) 121)⟩,⟨⟨Z334,(R Z5125 u96 96),Z334,Z334⟩,⟨Z1200,Z6056,Z1200,Z1200⟩,⟨Z2223,Z6940,Z2223,Z2223⟩,Z3534⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z5296,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u62 Z1504 62),Z6356,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2454,Z7457,Z2454,Z2454⟩,Z3831⟩,⟨⟨(R u1 Z825 1),Z5471,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1821 36),Z6704,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R Z2740 u54 54) u61 61),(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z5038 u117 117),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1041,(R Z5820 u109 109),Z1041,Z1041⟩,⟨Z2030,Z6850,Z2030,Z2030⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z369 71),Z5175,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1302 28),(R Z6128 u88 88),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2247 36),Z7062,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3649⟩,⟨⟨Z625,(R (R Z5344 u96 96) u109 109),Z625,Z625⟩,⟨(R u63 Z1569 63),Z6440,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2507,Z7597,Z2507,Z2507⟩,Z3877⟩,⟨⟨Z879,(R (R Z5534 u93 93) u109 109),Z879,Z879⟩,⟨(R u36 Z1837 36),Z6732,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2885,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z943 u51 51),(R Z5606 u96 96),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6762,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u121 Z2955 121)⟩,⟨⟨Z270,Z5081,Z270,Z270⟩,⟨Z1121,Z5942,Z1121,Z1121⟩,⟨(R u121 Z2123 121),Z6884,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382⟩,⟨⟨Z483,(R Z5226 u93 93),Z483,Z483⟩,⟨(R Z1391 u92 92),Z6236,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2291 u76 76),Z7223,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3737⟩,⟨⟨(R u7 Z707 7),(R Z5413 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z6532 u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u115 Z2656 115),Z7774,(R u115 Z2656 115),(R u115 Z2656 115)⟩,(R Z4140 u96 96)⟩⟩,⟨⟨⟨Z35,Z4934,Z35,Z35⟩,⟨Z977,(R (R (R Z5639 u96 96) u114 114) u117 117),Z977,Z977⟩,⟨Z1969,Z6791,Z1969,Z1969⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z316 7),(R (R Z5107 u93 93) u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z6016,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z6909,Z2194,Z2194⟩,Z3489⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5268,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z6304,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2402,Z7278,Z2402,Z2402⟩,Z3803⟩,⟨⟨(R u12 Z777 12),(R (R Z5437 u96 96) u114 114),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6640,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u36 Z2683 36),Z7810,(R u36 Z2683 36),(R u36 Z2683 36)⟩,(R Z4262 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4976 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1006,Z5772,Z1006,Z1006⟩,⟨(R u7 Z1996 7),Z6823,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3105⟩,⟨⟨(R u7 Z338 7),(R Z5151 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1205,Z6080,Z1205,Z1205⟩,⟨Z2228,Z6973,Z2228,Z2228⟩,Z3550⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5307 u117 117),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u62 Z1513 62),Z6380,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7484,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3858⟩,⟨⟨(R u65 Z840 65),(R Z5496 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1825 36),Z6714,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u126 Z2813 126),Z4362⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5059 u93 93),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1049,(R (R Z5833 u109 109) u117 117),Z1049,Z1049⟩,⟨(R u36 Z2047 36),Z6857,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z404 1),(R Z5188 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6152,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u12 Z2252 12),Z7074,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3663⟩,⟨⟨Z652,(R Z5349 u96 96),Z652,Z652⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),Z6464,(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2576,Z7653,Z2576,Z2576⟩,Z3881⟩,⟨⟨Z891,(R (R Z5545 u93 93) u114 114),Z891,Z891⟩,⟨(R u36 Z1844 36),Z6741,(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4446 u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4716 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u115 Z950 115),(R (R Z5613 u96 96) u117 117),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1931,Z6767,Z1931,Z1931⟩,(R u121 Z2959 121)⟩,⟨⟨Z293,Z5086,Z293,Z293⟩,⟨(R Z1127 u94 94),Z5964,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2157 u46 46),Z6888,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3388⟩,⟨⟨(R Z487 u76 76),(R Z5233 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z6252 u88 88),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2306,(R Z7240 u88 88),Z2306,Z2306⟩,Z3759⟩,⟨⟨(R u7 Z716 7),(R Z5421 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z6584,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u115 Z2660 115),Z7785,(R u115 Z2660 115),(R u115 Z2660 115)⟩,(R Z4176 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4950,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z981 28),(R (R Z5648 u96 96) u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1974,Z6797,Z1974,Z1974⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z321 71),(R Z5116 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z6029,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z6923,Z2207,Z2207⟩,Z3501⟩,⟨⟨(R u12 Z550 12),(R Z5279 u114 114),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1455,Z6324,Z1455,Z1455⟩,⟨(R u63 Z2413 63),Z7300,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3823⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5454,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1765,Z6656,Z1765,Z1765⟩,⟨(R u115 Z2697 115),Z7825,(R u115 Z2697 115),(R u115 Z2697 115)⟩,(R Z4284 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4982 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1019 u88 88),Z5786,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u71 Z2012 71),(R Z6832 u88 88),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u7 Z342 7),(R Z5157 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z6096,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,Z7038,Z2236,Z2236⟩,Z3589⟩,⟨⟨Z599,Z5325,Z599,Z599⟩,⟨(R u62 Z1519 62),Z6404,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2489,(R Z7513 u88 88),Z2489,Z2489⟩,Z3862⟩,⟨⟨(R u65 Z849 65),(R (R Z5510 u93 93) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1829 36),Z6719,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u63 Z2827 63),(R Z4377 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5065 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5860 u114 114),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2072,Z6861,Z2072,Z2072⟩,Z3321⟩,⟨⟨(R u65 Z421 65),(R Z5200 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1346 28),Z6176,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z7114,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3672⟩,⟨⟨Z657,(R Z5378 u117 117),Z657,Z657⟩,⟨(R u28 Z1611 28),Z6480,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2586 u54 54),Z7659,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z4060⟩,⟨⟨Z902,(R (R Z5559 u93 93) u109 109),Z902,Z902⟩,⟨Z1879,Z6748,Z1879,Z1879⟩,(R (R Z2928 u88 88) u128 128),(R Z4457 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4464 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z914 u114 114),(R (R Z5581 u93 93) u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1895,Z6755,Z1895,Z1895⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5071,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1081,Z5890,Z1081,Z1081⟩,⟨(R Z2082 u100 100),Z6869,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3333⟩,⟨⟨(R u65 Z430 65),(R Z5209 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,Z6200,Z1378,Z1378⟩,⟨(R u36 (R u12 Z2262 12) 36),Z7193,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,Z3710⟩,⟨⟨Z683,(R (R Z5393 u109 109) u117 117),Z683,Z683⟩,⟨(R u28 Z1623 28),(R Z6504 u88 88),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u115 Z2645 115),(R Z7711 u88 88),(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4914,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z964,(R (R Z5625 u96 96) u109 109),Z964,Z964⟩,⟨Z1953,(R Z6782 u88 88),Z1953,Z1953⟩,(R u121 Z2964 121)⟩,⟨⟨Z298,Z5093,Z298,Z298⟩,⟨(R u7 Z1137 7),Z5984,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,Z6894,Z2177,Z2177⟩,Z3443⟩,⟨⟨(R u12 Z500 12),(R Z5240 u96 96),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u28 Z1403 28),Z6276,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2386 126),Z7261,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3776⟩,⟨⟨(R u7 Z725 7),(R Z5428 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1723 36),Z6604,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u115 Z2665 115),Z7796,(R u115 Z2665 115),(R u115 Z2665 115)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4964,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z987 28),Z5736,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1984 7),Z6810,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z5121 u96 96) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1195,Z6044,Z1195,Z1195⟩,⟨Z2219,Z6937,Z2219,Z2219⟩,Z3519⟩,⟨⟨(R u12 Z555 12),(R (R Z5288 u109 109) u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1470 u61 61),Z6344,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z7440 u88 88),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3828⟩,⟨⟨(R u1 Z814 1),Z5464,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u100 100),Z6680,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2731,Z7849,Z2731,Z2731⟩,Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4989 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z5800,Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R Z6838 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u71 Z364 71),(R Z5170 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),Z6116,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z7059,Z2243,Z2243⟩,Z3620⟩,⟨⟨Z620,(R Z5341 u96 96),Z620,Z620⟩,⟨(R u63 Z1560 63),Z6428,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2504 u128 128),Z7572,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3874⟩,⟨⟨Z864,(R (R (R Z5517 u93 93) u96 96) u117 117),Z864,Z864⟩,⟨(R u36 Z1834 36),Z6726,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4633 u109 109) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R Z5601 u96 96),Z938,Z938⟩,⟨(R Z1920 u117 117),Z6759,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2950 121)⟩,⟨⟨Z267,Z5078,Z267,Z267⟩,⟨(R Z1098 u54 54),(R Z5910 u88 88),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2112 121),Z6876,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3373⟩,⟨⟨Z472,(R (R Z5222 u93 93) u96 96),Z472,Z472⟩,⟨(R Z1388 u92 92),Z6220,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2280,Z7199,Z2280,Z2280⟩,Z3719⟩,⟨⟨(R Z702 u94 94),Z5401,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1672 1),(R Z6520 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u115 Z2651 115),Z7769,(R u115 Z2651 115),(R u115 Z2651 115)⟩,(R Z4134 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4924 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R (R Z5634 u96 96) u117 117),Z973,Z973⟩,⟨Z1962,Z6788,Z1962,Z1962⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z311 7),Z5099,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1145 7),Z6004,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,Z6898,Z2187,Z2187⟩,Z3469⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5245 u96 96),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z6292,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u126 Z2393 126),Z7267,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3783⟩,⟨⟨(R u12 Z771 12),(R Z5434 u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1743,Z6628,Z1743,Z1743⟩,⟨Z2679,Z7801,Z2679,Z2679⟩,(R Z4222 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4971 u93 93) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,Z5754,Z993,Z993⟩,⟨(R u7 Z1992 7),(R Z6818 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z335 7),Z5138,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1202,(R Z6060 u88 88),Z1202,Z1202⟩,⟨Z2224,Z6941,Z2224,Z2224⟩,Z3545⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R (R Z5299 u114 114) u117 117),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u62 Z1507 62),(R Z6360 u88 88),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2463,Z7459,Z2463,Z2463⟩,Z3833⟩,⟨⟨(R u1 Z827 1),Z5479,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1822 36),Z6708,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2741 u54 54) u61 61),(R Z4320 u96 96)⟩⟩,⟨⟨⟨Z179,(R Z5052 u117 117),Z179,Z179⟩,⟨Z1044,(R Z5821 u109 109),Z1044,Z1044⟩,⟨(R u36 Z2041 36),Z6851,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z387,Z5176,Z387,Z387⟩,⟨Z1313,Z6136,Z1313,Z1313⟩,⟨(R u12 Z2249 12),Z7063,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3653⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z5345 u96 96),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1574,Z6448,Z1574,Z1574⟩,⟨(R u57 Z2512 57),Z7601,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3878⟩,⟨⟨Z882,(R (R Z5538 u93 93) u117 117),Z882,Z882⟩,⟨(R u36 Z1838 36),Z6733,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2888,(R Z4430 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z945,(R Z5608 u96 96),Z945,Z945⟩,⟨Z1924,Z6764,Z1924,Z1924⟩,(R u121 Z2956 121)⟩,⟨⟨Z287,(R Z5082 u114 114),Z287,Z287⟩,⟨(R (R Z1123 u88 88) u94 94),Z5950,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2125 121),Z6885,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3384⟩,⟨⟨Z484,(R (R Z5227 u93 93) u109 109),Z484,Z484⟩,⟨(R Z1392 u92 92),Z6240,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7232,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3754⟩,⟨⟨(R u7 Z710 7),Z5415,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z6572,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u115 Z2657 115),Z7777,(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z4162⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4935,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z978 28),(R (R Z5640 u96 96) u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1971,Z6793,Z1971,Z1971⟩,Z3018⟩,⟨⟨(R u7 Z317 7),(R (R Z5111 u93 93) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z6020,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z6911,Z2198,Z2198⟩,Z3495⟩,⟨⟨(R u12 Z547 12),(R Z5271 u114 114),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z6308 u88 88),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u63 Z2404 63),Z7288,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3805⟩,⟨⟨Z782,(R (R Z5439 u96 96) u117 117),Z782,Z782⟩,⟨(R (R Z1762 u100 100) u114 114),Z6644,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u36 Z2685 36),Z7813,(R u36 Z2685 36),(R u36 Z2685 36)⟩,(R Z4264 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4977 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1012,(R Z5776 u114 114),Z1012,Z1012⟩,⟨(R u7 Z1997 7),Z6826,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u7 Z339 7),(R Z5153 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1206,Z6084,Z1206,Z1206⟩,⟨Z2230,Z6978,Z2230,Z2230⟩,Z3566⟩,⟨⟨(R u12 Z564 12),Z5310,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u62 Z1515 62),Z6384,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7490 u88 88),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3859⟩,⟨⟨(R u65 Z843 65),(R Z5497 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1826 36),Z6715,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u126 Z2818 126),Z4364⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5060 u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1072 u117 117),(R Z5848 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2054,Z6858,Z2054,Z2054⟩,Z3318⟩,⟨⟨(R u1 Z405 1),Z5190,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1339 u94 94),Z6160,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2253 36),Z7075,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3665⟩,⟨⟨Z653,(R Z5350 u96 96),Z653,Z653⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6468,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R Z2581 u54 54),Z7654,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3882⟩,⟨⟨Z892,(R (R Z5547 u93 93) u117 117),Z892,Z892⟩,⟨Z1871,Z6743,Z1871,Z1871⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4448 u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4724,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u115 Z952 115),(R Z5614 u96 96),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1937,Z6770,Z1937,Z1937⟩,(R u121 Z2960 121)⟩,⟨⟨Z294,(R Z5088 u93 93),Z294,Z294⟩,⟨(R (R Z1128 u88 88) u94 94),Z5968,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2159 u46 46),Z6889,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3390⟩,⟨⟨(R Z488 u76 76),(R Z5236 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1398 28),Z6260,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2310,(R Z7243 u88 88),Z2310,Z2310⟩,Z3760⟩,⟨⟨(R u7 Z719 7),(R Z5422 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z6588,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u115 Z2661 115),Z7787,(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z4177⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4952 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5650 u96 96),Z982,Z982⟩,⟨Z1975,Z6798,Z1975,Z1975⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z322 71),(R Z5117 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z6030,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2209,Z6924,Z2209,Z2209⟩,Z3503⟩,⟨⟨(R u12 Z551 12),(R Z5281 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1459,Z6328,Z1459,Z1459⟩,⟨(R u63 Z2415 63),Z7301,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3824⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R Z5456 u109 109),(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨(R Z1791 u51 51),Z6660,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 Z2699 115),Z7828,(R u115 Z2699 115),(R u115 Z2699 115)⟩,Z4286⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4983 u96 96) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1020 u92 92),(R Z5793 u109 109),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2013 71),(R Z6833 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z343 7),Z5158,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),Z6100,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,Z7044,Z2238,Z2238⟩,Z3591⟩,⟨⟨Z603,(R (R Z5327 u93 93) u96 96),Z603,Z603⟩,⟨(R u62 Z1520 62),(R Z6408 u88 88),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2495,(R Z7514 u88 88),Z2495,Z2495⟩,Z3863⟩,⟨⟨(R u65 Z851 65),(R (R Z5511 u93 93) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1830 36),(R Z6720 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u63 Z2839 63),(R (R Z4389 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5066,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5869 u117 117),Z1076,Z1076⟩,⟨(R Z2077 u100 100),Z6864,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3322⟩,⟨⟨(R u65 Z422 65),Z5201,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1347 28),Z6180,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u12 Z2258 12),(R Z7123 u88 88),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3675⟩,⟨⟨Z663,Z5380,Z663,Z663⟩,⟨(R u28 Z1612 28),Z6484,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u115 Z2640 115),(R Z7701 u88 88),(R u115 Z2640 115),(R u115 Z2640 115)⟩,(R Z4069 u96 96)⟩,⟨⟨Z904,(R (R (R Z5562 u93 93) u109 109) u117 117),Z904,Z904⟩,⟨Z1885,Z6749,Z1885,Z1885⟩,(R (R Z2929 u88 88) u128 128),(R Z4458 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4548,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z915 u114 114),(R (R Z5582 u93 93) u117 117),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1897,Z6756,Z1897,Z1897⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5073,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z5894,Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z6871,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3335⟩,⟨⟨Z440,(R Z5216 u114 114),Z440,Z440⟩,⟨Z1381,Z6208,Z1381,Z1381⟩,⟨Z2269,Z7194,Z2269,Z2269⟩,Z3712⟩,⟨⟨Z689,(R Z5395 u109 109),Z689,Z689⟩,⟨Z1659,(R Z6508 u88 88),Z1659,Z1659⟩,⟨(R u115 Z2646 115),(R Z7723 u88 88),(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z4127⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4915 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R (R Z5628 u96 96) u109 109) u117 117),Z970,Z970⟩,⟨Z1954,Z6784,Z1954,Z1954⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z302 7),(R Z5094 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R Z5988 u88 88),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2183,Z6895,Z2183,Z2183⟩,Z3446⟩,⟨⟨(R u12 Z503 12),(R (R Z5241 u96 96) u114 114),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z6280,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u126 Z2388 126),Z7263,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3778⟩,⟨⟨Z758,(R Z5429 u93 93),Z758,Z758⟩,⟨(R u36 Z1724 36),Z6612,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2666,Z7798,Z2666,Z2666⟩,(R Z4201 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4966 u93 93) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z988 28),(R Z5741 u114 114),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1986 7),Z6812,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z5123 u96 96) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,Z6048,Z1197,Z1197⟩,⟨Z2220,Z6938,Z2220,Z2220⟩,Z3521⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5290 u109 109),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R Z1471 u61 61),Z6348,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7453,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3829⟩,⟨⟨(R u1 Z817 1),(R Z5467 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1819 36),Z6688,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2735,Z7850,Z2735,Z2735⟩,Z4308⟩⟩,⟨⟨⟨Z141,Z5010,Z141,Z141⟩,⟨Z1034,Z5814,Z1034,Z1034⟩,⟨(R u71 Z2022 71),Z6848,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u71 Z365 71),(R Z5172 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z6120,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2244 36),Z7060,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3644⟩,⟨⟨Z621,(R Z5342 u96 96),Z621,Z621⟩,⟨Z1565,Z6432,Z1565,Z1565⟩,⟨(R Z2505 u128 128),(R Z7580 u88 88),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3875⟩,⟨⟨Z875,(R (R Z5518 u93 93) u96 96),Z875,Z875⟩,⟨(R u36 Z1835 36),Z6728,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2878,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4636 u109 109) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u51 51),(R (R Z5604 u96 96) u117 117),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6760,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u121 Z2951 121)⟩,⟨⟨Z268,Z5079,Z268,Z268⟩,⟨(R Z1101 u54 54),Z5918,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2117 121),Z6878,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨Z473,(R Z5224 u93 93),Z473,Z473⟩,⟨(R Z1389 u92 92),Z6224,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2289 u100 100),Z7200,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3733⟩,⟨⟨(R Z703 u94 94),(R (R Z5404 u114 114) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1689 65),(R Z6524 u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2652 115),Z7771,(R u115 Z2652 115),(R u115 Z2652 115)⟩,(R Z4136 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4931 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z975 28),(R Z5635 u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1963,Z6789,Z1963,Z1963⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z314 7),Z5100,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z6008,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,Z6899,Z2188,Z2188⟩,Z3472⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5262 u114 114),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z6296,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u126 Z2394 126),Z7268,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3800⟩,⟨⟨Z774,(R (R Z5435 u96 96) u109 109),Z774,Z774⟩,⟨Z1756,Z6632,Z1756,Z1756⟩,⟨(R u36 Z2680 36),Z7808,(R u36 Z2680 36),(R u36 Z2680 36)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4973 u93 93) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,Z5759,Z999,Z999⟩,⟨(R u7 Z1993 7),Z6820,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3071⟩,⟨⟨(R u7 Z336 7),(R Z5142 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,Z6068,Z1203,Z1203⟩,⟨Z2225,Z6950,Z2225,Z2225⟩,Z3546⟩,⟨⟨(R u12 Z561 12),(R Z5300 u114 114),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u62 Z1509 62),Z6368,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2472,Z7479,Z2472,Z2472⟩,Z3835⟩,⟨⟨(R u1 Z828 1),Z5492,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1823 36),Z6712,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R Z2744 u54 54) u61 61),Z4342⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5057,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1046,(R (R Z5825 u109 109) u114 114),Z1046,Z1046⟩,⟨(R u36 Z2042 36),Z6852,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z5180 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,Z6144,Z1322,Z1322⟩,⟨(R u36 Z2250 36),(R Z7071 u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3654⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5346 u96 96) u114 114),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R Z6452 u88 88),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z7634 u88 88),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3879⟩,⟨⟨Z885,(R Z5539 u93 93),Z885,Z885⟩,⟨(R u36 Z1839 36),Z6739,(R u36 Z1839 36),(R u36 Z1839 36)⟩,Z2897,(R Z4434 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4688 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u115 Z947 115),(R Z5610 u96 96),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z1925,Z6765,Z1925,Z1925⟩,(R u121 Z2957 121)⟩,⟨⟨Z289,(R Z5084 u117 117),Z289,Z289⟩,⟨(R (R Z1124 u88 88) u94 94),Z5956,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R Z2131 u109 109),Z6886,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3385⟩,⟨⟨Z485,(R (R Z5229 u93 93) u114 114),Z485,Z485⟩,⟨Z1393,Z6244,Z1393,Z1393⟩,⟨(R (R Z2293 u76 76) u100 100),Z7234,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3756⟩,⟨⟨(R u7 Z713 7),(R (R Z5418 u93 93) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z6576,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u115 Z2658 115),Z7778,(R u115 Z2658 115),(R u115 Z2658 115)⟩,(R Z4168 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4938 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z979 28),(R (R Z5641 u96 96) u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1972,Z6794,Z1972,Z1972⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z318 71),(R Z5112 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z6024,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2200,Z6912,Z2200,Z2200⟩,Z3498⟩,⟨⟨(R u12 Z548 12),Z5275,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1449,Z6316,Z1449,Z1449⟩,⟨Z2405,Z7298,Z2405,Z2405⟩,Z3806⟩,⟨⟨Z799,(R Z5440 u96 96),Z799,Z799⟩,⟨(R Z1763 u114 114),Z6648,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u36 Z2686 36),Z7823,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z4272⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4980 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5777 u114 114),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u71 Z2007 71),(R Z6830 u88 88),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u7 Z340 7),Z5154,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1207,Z6088,Z1207,Z1207⟩,⟨Z2232,(R Z6983 u88 88),Z2232,Z2232⟩,Z3568⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z5314 u96 96),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u62 Z1516 62),Z6392,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2485,Z7503,Z2485,Z2485⟩,Z3860⟩,⟨⟨(R u65 Z845 65),(R Z5504 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1827 36),Z6716,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R (R Z2821 u114 114) u117 117),(R (R Z4369 u93 93) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5063,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5850,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2070,Z6859,Z2070,Z2070⟩,Z3319⟩,⟨⟨(R u65 Z415 65),(R Z5194 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6168,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u12 Z2255 12),Z7076,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3666⟩,⟨⟨Z654,Z5371,Z654,Z654⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6472,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R Z2582 u54 54),Z7656,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3883⟩,⟨⟨Z895,(R Z5548 u93 93),Z895,Z895⟩,⟨Z1873,Z6744,Z1873,Z1873⟩,Z2910,(R (R Z4453 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4904,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u115 Z956 115),(R Z5615 u96 96),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6772,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2961 121)⟩,⟨⟨Z295,(R Z5089 u96 96),Z295,Z295⟩,⟨Z1129,Z5972,Z1129,Z1129⟩,⟨(R Z2161 u46 46),(R Z6890 u88 88),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3425⟩,⟨⟨(R Z490 u76 76),(R Z5237 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z6264,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2313,(R Z7244 u88 88),Z2313,Z2313⟩,Z3762⟩,⟨⟨(R u7 Z720 7),(R (R Z5423 u93 93) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z6592,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u115 Z2662 115),Z7791,(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z4179⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4953 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,Z5715,Z983,Z983⟩,⟨Z1976,Z6803,Z1976,Z1976⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z325 71),(R Z5118 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z6032,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,Z6925,Z2212,Z2212⟩,Z3505⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5282,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1461,Z6332,Z1461,Z1461⟩,⟨(R u63 Z2417 63),Z7302,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3825⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5458 u114 114),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u115 Z1803 115),Z6664,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u115 Z2701 115),Z7837,(R u115 Z2701 115),(R u115 Z2701 115)⟩,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4985 u96 96) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5794 u109 109),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u71 Z2016 71),(R Z6834 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z344 7),Z5163,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),Z6104,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2239,Z7046,Z2239,Z2239⟩,Z3610⟩,⟨⟨Z609,(R (R Z5332 u93 93) u109 109),Z609,Z609⟩,⟨Z1553,Z6416,Z1553,Z1553⟩,⟨Z2498,(R Z7517 u88 88),Z2498,Z2498⟩,Z3866⟩,⟨⟨(R u65 Z853 65),(R (R Z5512 u93 93) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1831 36),Z6722,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2848 u51 51),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5067 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,Z5874,Z1077,Z1077⟩,⟨(R Z2078 u100 100),Z6865,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3325⟩,⟨⟨(R u65 Z424 65),(R Z5204 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1349 28),Z6184,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2259 36),(R Z7124 u88 88),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3696⟩,⟨⟨(R Z675 u46 46),(R Z5382 u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1614,Z6488,Z1614,Z1614⟩,⟨(R u115 Z2642 115),(R Z7705 u88 88),(R u115 Z2642 115),(R u115 Z2642 115)⟩,(R Z4070 u96 96)⟩,⟨⟨Z907,(R (R Z5563 u93 93) u109 109),Z907,Z907⟩,⟨Z1888,Z6751,Z1888,Z1888⟩,(R (R Z2930 u88 88) u128 128),(R Z4461 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4584,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z916 u114 114),(R Z5584 u93 93),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1898,Z6757,Z1898,Z1898⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5074 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1087,Z5898,Z1087,Z1087⟩,⟨(R u57 Z2089 57),Z6874,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3341⟩,⟨⟨(R u12 Z453 12),(R Z5218 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1384,Z6212,Z1384,Z1384⟩,⟨Z2271,Z7195,Z2271,Z2271⟩,Z3713⟩,⟨⟨(R Z699 u94 94),(R Z5397 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1663 1),(R Z6512 u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u115 Z2647 115),(R Z7728 u88 88),(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4919,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R (R Z5629 u96 96) u109 109),Z971,Z971⟩,⟨Z1957,Z6785,Z1957,Z1957⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z304 7),Z5095,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5996,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2185,Z6896,Z2185,Z2185⟩,Z3451⟩,⟨⟨Z519,(R (R Z5243 u96 96) u117 117),Z519,Z519⟩,⟨(R u28 (R u12 Z1406 12) 28),Z6284,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u126 Z2390 126),Z7265,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3780⟩,⟨⟨(R u12 Z765 12),(R Z5432 u96 96),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u36 Z1726 36),Z6616,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2677,Z7799,Z2677,Z2677⟩,(R Z4202 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4968 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R Z5748 u117 117),Z989,Z989⟩,⟨(R u7 Z1987 7),Z6814,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 (R u115 Z3058 115) 121)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5124 u96 96),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1198,Z6052,Z1198,Z1198⟩,⟨Z2222,Z6939,Z2222,Z2222⟩,Z3524⟩,⟨⟨(R u12 Z557 12),(R Z5292 u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1472 u61 61),Z6352,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z7456,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3830⟩,⟨⟨(R u1 Z823 1),(R Z5469 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1820 36),Z6700,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2738,Z7851,Z2738,Z2738⟩,(R Z4318 u96 96)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z5027,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1038,(R (R Z5819 u109 109) u117 117),Z1038,Z1038⟩,⟨(R u71 Z2023 71),Z6849,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 Z3230 63)⟩,⟨⟨(R u71 Z367 71),(R Z5174 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1288,Z6124,Z1288,Z1288⟩,⟨(R u12 Z2246 12),Z7061,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3645⟩,⟨⟨Z623,(R Z5343 u96 96),Z623,Z623⟩,⟨(R u63 Z1566 63),Z6436,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2506 u128 128),(R Z7584 u88 88),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3876⟩,⟨⟨Z877,(R (R Z5519 u93 93) u96 96),Z877,Z877⟩,⟨(R u36 Z1836 36),Z6731,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2884,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4644 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u51 51),(R Z5605 u96 96),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6761,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u121 Z2954 121)⟩,⟨⟨Z269,(R Z5080 u109 109),Z269,Z269⟩,⟨Z1108,Z5926,Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6879,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3378⟩,⟨⟨Z476,(R Z5225 u93 93),Z476,Z476⟩,⟨(R Z1390 u92 92),Z6232,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z7216 u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3735⟩,⟨⟨(R Z704 u94 94),(R Z5406 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1692 65),(R Z6528 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u115 Z2655 115),Z7772,(R u115 Z2655 115),(R u115 Z2655 115)⟩,(R Z4138 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4933 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R Z5636 u96 96),Z976,Z976⟩,⟨Z1966,Z6790,Z1966,Z1966⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z315 7),(R (R Z5102 u93 93) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z6012,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z6900,Z2189,Z2189⟩,Z3488⟩,⟨⟨(R Z543 u76 76),Z5266,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z6300,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2401,Z7273,Z2401,Z2401⟩,Z3801⟩,⟨⟨(R u12 Z776 12),(R Z5436 u96 96),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6636,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u36 Z2682 36),Z7809,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4975 u93 93) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1000,(R Z5766 u109 109),Z1000,Z1000⟩,⟨(R u7 Z1995 7),Z6822,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z337 7),Z5150,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1204,Z6076,Z1204,Z1204⟩,⟨Z2226,Z6955,Z2226,Z2226⟩,Z3547⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5301 u114 114),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u62 Z1510 62),Z6376,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7483,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3854⟩,⟨⟨(R u1 Z830 1),(R (R Z5495 u114 114) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1824 36),Z6713,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u126 Z2812 126),(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5058,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1047,(R (R Z5832 u109 109) u117 117),Z1047,Z1047⟩,⟨Z2044,Z6856,Z2044,Z2044⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z5181 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6148,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z7073,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3658⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z5348 u96 96) u117 117),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),Z6460,(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z7639 u88 88),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3880⟩,⟨⟨Z887,(R Z5540 u93 93),Z887,Z887⟩,⟨(R u36 Z1843 36),Z6740,(R u36 Z1843 36),(R u36 Z1843 36)⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4440 u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4709 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,(R (R Z5611 u96 96) u114 114),Z948,Z948⟩,⟨Z1928,Z6766,Z1928,Z1928⟩,(R u121 Z2958 121)⟩,⟨⟨Z292,Z5085,Z292,Z292⟩,⟨(R (R Z1126 u88 88) u94 94),Z5960,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2145,Z6887,Z2145,Z2145⟩,Z3386⟩,⟨⟨Z486,(R (R Z5231 u93 93) u117 117),Z486,Z486⟩,⟨(R u28 Z1395 28),Z6248,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7239 u88 88),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3758⟩,⟨⟨(R u7 Z714 7),(R Z5420 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z6580,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u115 Z2659 115),Z7783,(R u115 Z2659 115),(R u115 Z2659 115)⟩,(R Z4174 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4939 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R (R Z5647 u96 96) u117 117),Z980,Z980⟩,⟨Z1973,(R Z6795 u88 88),Z1973,Z1973⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z319 71),(R Z5113 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z6028,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2206,Z6913,Z2206,Z2206⟩,Z3500⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5277 u109 109),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1450,Z6320,Z1450,Z1450⟩,⟨(R u63 Z2407 63),Z7299,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3821⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z5441 u96 96),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6652,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2688 u51 51),Z7824,(R Z2688 u51 51),(R Z2688 u51 51)⟩,Z4276⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4981 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5784 u117 117),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u71 Z2010 71),(R Z6831 u88 88),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3121 u92 92)⟩,⟨⟨(R u7 Z341 7),Z5155,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,Z6092,Z1235,Z1235⟩,⟨Z2233,(R Z6988 u88 88),Z2233,Z2233⟩,Z3570⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5323 u117 117),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u62 Z1518 62),Z6400,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2487,Z7508,Z2487,Z2487⟩,Z3861⟩,⟨⟨(R u65 Z847 65),Z5506,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1828 36),Z6717,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2825,(R (R Z4370 u93 93) u96 96)⟩⟩,⟨⟨⟨Z194,Z5064,Z194,Z194⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5858 u114 114) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2071,Z6860,Z2071,Z2071⟩,Z3320⟩,⟨⟨(R u65 Z418 65),(R Z5195 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z6172,Z1341,Z1341⟩,⟨(R u36 Z2256 36),Z7077,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3670⟩,⟨⟨Z655,Z5375,Z655,Z655⟩,⟨Z1608,Z6476,Z1608,Z1608⟩,⟨(R Z2585 u54 54),Z7658,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3885⟩,⟨⟨Z901,(R Z5549 u93 93),Z901,Z901⟩,⟨Z1874,Z6746,Z1874,Z1874⟩,(R (R Z2926 u88 88) u128 128),(R (R Z4454 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4907 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u115 Z958 115),(R Z5622 u96 96),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6773,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2962 121)⟩,⟨⟨Z296,Z5091,Z296,Z296⟩,⟨(R u7 Z1132 7),Z5976,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u46 46),Z6892,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3427⟩,⟨⟨(R Z492 u76 76),(R Z5238 u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1401 28),Z6268,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7257,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3763⟩,⟨⟨(R u7 Z722 7),(R (R Z5425 u93 93) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z6596,Z1706,Z1706⟩,⟨(R u115 Z2663 115),Z7792,(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4955,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z984 28),Z5723,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1977,(R Z6807 u88 88),Z1977,Z1977⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z5119 u96 96) u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1177 u88 88),Z6036,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2216,Z6926,Z2216,Z2216⟩,Z3506⟩,⟨⟨(R u12 Z553 12),Z5283,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1464,Z6336,Z1464,Z1464⟩,⟨Z2423,Z7304,Z2423,Z2423⟩,Z3826⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R Z5460 u117 117),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R u115 Z1805 115),Z6668,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨Z2710,Z7844,Z2710,Z2710⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4987 u96 96) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5798 u117 117),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u71 Z2018 71),(R Z6835 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z5168 u109 109) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),Z6108,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z7048,Z2241,Z2241⟩,Z3611⟩,⟨⟨Z615,(R (R Z5336 u93 93) u117 117),Z615,Z615⟩,⟨Z1554,Z6420,Z1554,Z1554⟩,⟨(R Z2501 u128 128),(R Z7518 u88 88),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3868⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5513 u93 93) u96 96) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1832 36),Z6723,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u115 Z2857 115),(R Z4393 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5069 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1078,Z5878,Z1078,Z1078⟩,⟨(R Z2079 u100 100),Z6866,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3326⟩,⟨⟨(R u65 Z427 65),Z5206,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z6188,Z1358,Z1358⟩,⟨(R u36 (R u12 Z2260 12) 36),Z7176,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3707⟩,⟨⟨Z679,(R Z5386 u117 117),Z679,Z679⟩,⟨(R u28 Z1617 28),Z6492,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u115 Z2643 115),(R Z7706 u88 88),(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z4116⟩,⟨⟨(R Z912 u114 114),(R (R Z5564 u93 93) u109 109),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1893,Z6752,Z1893,Z1893⟩,(R u57 Z2939 57),(R Z4462 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27010 ok27010)
