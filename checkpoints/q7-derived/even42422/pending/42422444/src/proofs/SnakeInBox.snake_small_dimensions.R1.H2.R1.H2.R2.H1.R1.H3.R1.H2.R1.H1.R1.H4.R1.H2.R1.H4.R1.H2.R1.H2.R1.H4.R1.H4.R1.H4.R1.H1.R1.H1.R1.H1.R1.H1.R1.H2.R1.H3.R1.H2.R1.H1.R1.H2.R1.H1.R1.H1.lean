import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s41291 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 6125057704176870785044) (lf 90117)) (node (lf 29140078370853) (lf 7527172387765978988572) (lf 127557308973160) (lf 29140078370853)) (node (lf 1477237858288345096) (lf 112156226453562) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 7315693645) (lf 114360618803242) (lf 7315693645) (lf 7315693645))) (node (node (lf 1138699) (lf 125353386082344) (lf 8560181045397803286550) (lf 1138699)) (node (lf 26941055131661) (lf 5771837480) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 126457259802696) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583256) (lf 6051162634893771505672) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5570256915) (lf 123154631229498) (lf 108863999754272) (lf 5570256915)) (node (lf 34638307680295) (lf 94565114003500) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321755) (lf 16846028917) (lf 6510321755) (lf 6510321755)) (node (lf 3326223) (lf 7305676339897124077576) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 15436177510) (lf 972878685722574886) (lf 18143888236565)) (node (lf 175926222913568) (lf 13690830900) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798886) (lf 1130514567211335702) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244351) (lf 6125012663782550487052) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335429) (lf 3416479) (lf 8191264177221939052564) (lf 1335429)) (node (lf 125355399856260) (lf 10469687324) (lf 8560289153779092930622) (lf 125355399856260)) (node (lf 128107132035209) (lf 126450951569466) (lf 128107132035209) (lf 128107132035209)) (node (lf 1958118) (lf 1044931878828441648) (lf 1958118) (lf 1958118))) (node (node (lf 81000834017446539126980612) (lf 918828891312324652) (lf 6493992588950267789338) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 1026930672914726952) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1026932872340865100) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 8559955857719852957704) (lf 1007707) (lf 1007707))) (node (node (lf 1220755) (lf 109960223178824) (lf 7305658340891777351716) (lf 1220755)) (node (lf 101717107859607) (lf 8265060173910305767468) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269275294) (lf 1130514566271811592) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293467) (lf 999900281473581064) (lf 3293467) (lf 3293467))) (node (node (lf 103364630364300) (lf 1008892084880736284) (lf 999913477626380326) (lf 103364630364300)) (node (lf 5570650179) (lf 900819985864540214) (lf 5570650179) (lf 5570650179)) (node (lf 9076843046387410583718) (lf 138002669191194) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 936838891842076684) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 85770967367708) (lf 855766396733489174) (lf 2483101701)) (node (lf 126455045701766) (lf 10469851164) (lf 1044957173300133982) (lf 126455045701766)) (node (lf 927853687049044106) (lf 1008911876090413120) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007667) (lf 138002669486142) (lf 1007667) (lf 1007667))) (node (node (lf 647199) (lf 112155286732811) (lf 7305703371390492999706) (lf 647199)) (node (lf 7449468971) (lf 737320) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 868438) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303889002688) (lf 828747002958528520) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10134659209) (lf 125353654517846) (lf 8191147092427720228900) (lf 10134659209)) (node (lf 136352328261814) (lf 1008900881645305900) (lf 136352328261814) (lf 136352328261814)) (node (lf 140752589668560) (lf 1130500272888872972) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227943) (lf 972891877848842248) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 85765799706652) (lf 114361558761520) (lf 14966579355)) (node (lf 15369609417) (lf 109963377180726) (lf 15369609417) (lf 15369609417)) (node (lf 66527500738601) (lf 138004682096672) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342681) (lf 972878683977744396) (lf 3342681) (lf 3342681)))) (node (node (node (lf 188423) (lf 9060122664) (lf 6494019608349008805910) (lf 188423)) (node (lf 1400875) (lf 105557411659816) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697804) (lf 136352327729216) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 958565) (lf 118761215451224) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 100064886997046) (lf 747687700647411744) (lf 3288473613)) (node (lf 11879678096) (lf 94564040212524) (lf 11879678096) (lf 11879678096)) (node (lf 16711885001) (lf 136354475212896) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 7010501413119470108680) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 737291) (lf 7010528451209908797478) (lf 1269787)) (node (lf 34638576148527) (lf 12214255668) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280612) (lf 1130507970007253012) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309873) (lf 7010429357724455305228) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 8412535038512355262492) (lf 972891880533196848) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 12214550582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930565173323) (lf 138001058676774) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391845) (lf 8191029990041315360788) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286727) (lf 3252619) (lf 828753600833699860) (lf 286727)) (node (lf 55528894308389) (lf 9150485866255372320796) (lf 1071975470918910040) (lf 55528894308389)) (node (lf 13490512009) (lf 13690830906) (lf 13490512009) (lf 13490512009)) (node (lf 15906676909) (lf 1130531061228175402) (lf 15906676909) (lf 15906676909))) (node (node (lf 614411) (lf 126453166161960) (lf 999913476552638486) (lf 614411)) (node (lf 11068532859376786292772) (lf 475176) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085573325) (lf 1008918473160179788) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775456441) (lf 7305541231908302716936) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161191059) (lf 475147) (lf 114362497417248) (lf 14161191059)) (node (lf 65425170161703) (lf 8265006130714777223212) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321693) (lf 1130484879457419272) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 828759097586614280) (lf 3277077) (lf 3277077))) (node (node (lf 51129237069845) (lf 868363) (lf 7305766428382346068006) (lf 51129237069845)) (node (lf 141300197744825) (lf 123151745499188) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777095) (lf 1130531059885998102) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375425) (lf 7305604284502109274124) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335431) (lf 3539325) (lf 1044949472692207636) (lf 1335431)) (node (lf 30239321546787) (lf 85769021243420) (lf 1044949476047650886) (lf 30239321546787)) (node (lf 50033081294923) (lf 7527172407557188288576) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040902862) (lf 138001461477438) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552966797) (lf 1008900883859898412) (lf 6494001596149522546714) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 112156226453544) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728707) (lf 1117004865827848268) (lf 1728707) (lf 1728707)) (node (lf 893021) (lf 6493929528659879837704) (lf 893021) (lf 893021))) (node (node (lf 1220741) (lf 1117002667811340360) (lf 6494019616045590200356) (lf 1220741)) (node (lf 100617327796375) (lf 9150503889449974857772) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690051105) (lf 1130525561388253192) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522845) (lf 936853185225015304) (lf 3522845) (lf 3522845))) (node (node (lf 2214846491) (lf 10469310492) (lf 8560289140584953397286) (lf 2214846491)) (node (lf 1728707) (lf 1026920777309962294) (lf 1728707) (lf 1728707)) (node (lf 7047274597) (lf 1130534358689366042) (lf 7047274597) (lf 7047274597)) (node (lf 3195211) (lf 828753600296828940) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 1026906486276390940) (lf 6272631657866327261206) (lf 9463472261)) (node (lf 26940786663461) (lf 94561892663336) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 1008911876090445888) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 1130534361105285182) (lf 2056439) (lf 2056439))) (node (node (lf 1187975) (lf 126452897726516) (lf 891813891624452122) (lf 1187975)) (node (lf 1450033) (lf 1035953265466703912) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 1117015860944044122) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 8559982879317617229832) (lf 3219847) (lf 3219847))) (node (node (lf 14563860617) (lf 136348502523990) (lf 972878685588357156) (lf 14563860617)) (node (lf 11585104751532957909018) (lf 9150611975841031946284) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778806339) (lf 1130514566540247052) (lf 6778806339) (lf 6778806339)) (node (lf 3457321) (lf 8191327221019652587528) (lf 3457321) (lf 3457321))) (node (node (lf 999903581552459926) (lf 85767678754844) (lf 1071957878195994672) (lf 999903581552459926)) (node (lf 1876173) (lf 8486421108292781178934) (lf 1876173) (lf 1876173)) (node (lf 7047028777) (lf 792723702625468452) (lf 7047028777) (lf 7047028777)) (node (lf 3490139) (lf 999913475881549836) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 100064618266664) (lf 7969786155846221561878) (lf 1237127)) (node (lf 58827831861283) (lf 125351036878888) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 918844282260521032) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 127557308473448) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 1035927979182309430) (lf 114360215437344) (lf 9731940489)) (node (lf 3691421747) (lf 1116987273641361452) (lf 3691421747) (lf 3691421747)) (node (lf 15101272265) (lf 1117018059967381604) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 7969732104954111623176) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 15033491552) (lf 8560054953404329705510) (lf 50031738740763)) (node (lf 11732412989545260630046) (lf 1026926274868150324) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15906709733) (lf 138002669142036) (lf 15906709733) (lf 15906709733)) (node (lf 3473717) (lf 7969660049559096819724) (lf 3473717) (lf 3473717))) (node (node (lf 11208532131) (lf 900805692213379100) (lf 8560262124484747264048) (lf 11208532131)) (node (lf 927851487757353094) (lf 1026920777712959542) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076604459) (lf 114360350318630) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359079) (lf 7010456383720266088468) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 7453277320681902964756) (lf 548875)) (node (lf 88253503491431971867082756) (lf 8265060165114212745244) (lf 8191246185913173721150) (lf 88253503491431971867082756)) (node (lf 128106595147913) (lf 126450683035706) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960551) (lf 1130507971886301232) (lf 7449960551) (lf 7449960551))) (node (node (lf 1663115) (lf 1105960) (lf 8781623039076013375510) (lf 1663115)) (node (lf 97318390292621) (lf 1008911876090232872) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 1026932871938129996) (lf 123709085556881) (lf 123709085556881)) (node (lf 136904835801273) (lf 8559919828922833928200) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161240211) (lf 1026926274868150283) (lf 118761215164448) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 9150449846254446313516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 137997836353544) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 936845488643506184) (lf 3227927) (lf 3227927))) (node (node (lf 10478164982626875818004) (lf 16643981323) (lf 8191210143922015158310) (lf 10478164982626875818004)) (node (lf 869299194305118384) (lf 1026943867054456884) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143526599) (lf 1130494776270176282) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506497) (lf 855760899175350284) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 85771235426332) (lf 6051225692985136201750) (lf 1597579)) (node (lf 56628540203047) (lf 1008892085552283676) (lf 8560289158177139441734) (lf 56628540203047)) (node (lf 58829979623499) (lf 8486403099391829803072) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657385143260479536) (lf 13960151163) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7527046286980976582794) (lf 94567328989228) (lf 7453232287984164061210) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 13690830888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777813) (lf 7114276950) (lf 1777813) (lf 1777813)) (node (lf 2056381) (lf 7969669054559328321544) (lf 2056381) (lf 2056381))) (node (node (lf 10256632915856606773254) (lf 1026932874287022156) (lf 7969759141945038684196) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 1035922479141011500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348640) (lf 666609718919331852) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277089) (lf 936857583271591944) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 774704903586414620) (lf 7969786166841337839658) (lf 2080595991)) (node (lf 15235342531) (lf 7379562420672666271798) (lf 15235342531) (lf 15235342531)) (node (lf 7047274569) (lf 138000520839200) (lf 7047274569) (lf 7047274569)) (node (lf 3440973) (lf 7453250294686092181516) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10000375941) (lf 1116978478555529244) (lf 7969732112650693017622) (lf 10000375941)) (node (lf 57727649128487) (lf 94563771711528) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027432139) (lf 8412724209487914467392) (lf 14027432139) (lf 14027432139)) (node (lf 2056419) (lf 1130531063107223622) (lf 2056419) (lf 2056419))) (node (node (lf 1695883) (lf 425995) (lf 7969849208440028119066) (lf 1695883)) (node (lf 3288703017) (lf 15435874344) (lf 3288703017) (lf 3288703017)) (node (lf 12691900407449987498056) (lf 126450951569498) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293443) (lf 792708304429383688) (lf 3293443) (lf 3293443))) (node (node (lf 14564139157) (lf 1138774) (lf 7969885242734605287460) (lf 14564139157)) (node (lf 12684992669) (lf 126455380754476) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 1130485979774369812) (lf 15504023779) (lf 15504023779)) (node (lf 3260715) (lf 5534689831825006821388) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293661) (lf 1116978477548339228) (lf 8191210149419573297200) (lf 53330676293661)) (node (lf 1630279) (lf 1008906378532274230) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 1130512369127571492) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 5682272796012252938260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134925950981) (lf 105562176487464) (lf 999900282413105174) (lf 40134925950981)) (node (lf 90068884532267569981440010) (lf 900819985864507432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 1008916274136957000) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 1130534362850115672) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940553) (lf 1116992772475125814) (lf 891803990382395424) (lf 14026940553)) (node (lf 12282388643) (lf 8412535047308448284716) (lf 12282388643) (lf 12282388643)) (node (lf 51133398212635) (lf 16643981418) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244301) (lf 828753600028393480) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 1117018060974129252) (lf 936845490656772134) (lf 85232590957989897410068490)) (node (lf 12886466718) (lf 109956934729780) (lf 12886466718) (lf 12886466718)) (node (lf 1892455) (lf 137998775877654) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 5682272791614206427148) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 10469457948) (lf 972886383511928902) (lf 11476983971)) (node (lf 1035941177349128326) (lf 12214681654) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 1130525563401519142) (lf 1941613) (lf 1941613)) (node (lf 3457387) (lf 8191048004439824875540) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 972878684514615316) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 112160655638556) (lf 999913479236993086) (lf 125905692565637)) (node (lf 14564270217) (lf 15033172026) (lf 14564270217) (lf 14564270217)) (node (lf 61030076833871) (lf 138002669371440) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 42334217674757) (lf 819749699509993516) (lf 855768595756744730) (lf 42334217674757)) (node (lf 130303739125925) (lf 12885426216) (lf 130303739125925) (lf 130303739125925)) (node (lf 941365585509941392) (lf 8412724216084984234060) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1121531562716496056) (lf 6124985639985762959368) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 29139004465157) (lf 12886007872) (lf 6272640672762163413028) (lf 29139004465157)) (node (lf 101717107957911) (lf 900814490588217388) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913148743045081579550) (lf 1130500272620437512) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162395) (lf 8781442887394336833544) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186389) (lf 819740897712603164) (lf 7969885243834116915238) (lf 103914386186389)) (node (lf 1153027620231119024) (lf 15301640244) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 135805189808295) (lf 138001058578458) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 972854491231813644) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 819740903148535836) (lf 7305604289999667413014) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 125354795368476) (lf 8191327257303536304202) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 8265060184905422045248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 138004280049768) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 100064618266676) (lf 8560036932408750424090) (lf 647185)) (node (lf 4228259887) (lf 123151745499176) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 15033172054) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754267504828) (lf 6051225685288554807304) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 12282159251) (lf 9328869462) (lf 7305703376888051138596) (lf 12282159251)) (node (lf 12953526455) (lf 94565114265644) (lf 12953526455) (lf 12953526455)) (node (lf 141302345490641) (lf 137998104789004) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260709) (lf 8781541966586139164680) (lf 3260709) (lf 3260709))) (node (node (lf 6375596055) (lf 774704904928591900) (lf 7969885246033140170794) (lf 6375596055)) (node (lf 15369576643) (lf 7527172402059630149686) (lf 15369576643) (lf 15369576643)) (node (lf 8121032805) (lf 138002265882656) (lf 8121032805) (lf 8121032805)) (node (lf 3178841) (lf 7305703363693911605260) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1220741) (lf 10470121500) (lf 7305658333195195957270) (lf 1220741)) (node (lf 57727112224777) (lf 94565113888808) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906513101) (lf 9150611986836148224064) (lf 15906513101) (lf 15906513101)) (node (lf 1859763) (lf 1130525565817438282) (lf 1859763) (lf 1859763))) (node (node (lf 927828394321723526) (lf 900819990092513334) (lf 8560181047596826542106) (lf 927828394321723526)) (node (lf 91880723694654925561987088) (lf 864785690750517292) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1549304248956297288) (lf 1026943867457142880) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3449251) (lf 6125057697579801018376) (lf 3449251) (lf 3449251))) (node (node (lf 118759605059732) (lf 7114276871) (lf 1044949473765949476) (lf 118759605059732)) (node (lf 35738356244527) (lf 900819985864507444) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 1130494775867523092) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 6124985642184786214924) (lf 3457325) (lf 3457325))) (node (node (lf 87046201075363972919820304) (lf 7527091322972686172188) (lf 8191246178216592326704) (lf 87046201075363972919820304)) (node (lf 56630151028807) (lf 1008906378532306998) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080093896) (lf 1130534359360454692) (lf 136355080093896) (lf 136355080093896)) (node (lf 3514795) (lf 6493929535256949604372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 112155286634507) (lf 8560145016600784257046) (lf 79791760605864921497911300)) (node (lf 94569476931722) (lf 1026920777309929512) (lf 94569476931722) (lf 94569476931722)) (node (lf 13893198023) (lf 123158724870216) (lf 13893198023) (lf 13893198023)) (node (lf 136356019617974) (lf 5460866824533992112136) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1543675923) (lf 109960491499578) (lf 891809487940616224) (lf 1543675923)) (node (lf 1387172460461703188) (lf 900814488306401324) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357961290) (lf 138000521404464) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 8560036922513145774088) (lf 3211535) (lf 3211535))) (node (node (lf 86871888846986) (lf 126453166194790) (lf 855785095410728998) (lf 86871888846986)) (node (lf 35738356162593) (lf 112155958018100) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808365607) (lf 1130500273559961622) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440955) (lf 6493929530858903093260) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 864776896402423836) (lf 972888582535184458) (lf 15235113123)) (node (lf 57729259986953) (lf 12885426234) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742765) (lf 138001058709546) (lf 7315742765) (lf 7315742765)) (node (lf 3375473) (lf 909808493555613716) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 6493992585651732906004) (lf 155653)) (node (lf 24741763391493) (lf 900805693421453340) (lf 130855843856494) (lf 24741763391493)) (node (lf 14027399367) (lf 1008918473160097850) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 138002669322282) (lf 7315693613) (lf 7315693613))) (node (node (lf 106507) (lf 125353654517800) (lf 8781541974282720559126) (lf 106507)) (node (lf 24741897609229) (lf 6040272936) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 13422641224) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988130267224) (lf 6124949611188743929864) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10134659219) (lf 125353654517818) (lf 118759604551712) (lf 10134659219)) (node (lf 34638307680279) (lf 1116987273641410604) (lf 34638307680279) (lf 34638307680279)) (node (lf 6241869901) (lf 138003608412254) (lf 6241869901) (lf 6241869901)) (node (lf 3178773) (lf 7969759126551875895304) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 136348770959466) (lf 999900283486847014) (lf 18143888236557)) (node (lf 106115691421881) (lf 123151745466420) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777123) (lf 138002669158422) (lf 131407277777123) (lf 131407277777123)) (node (lf 3277119) (lf 6272586616372495335436) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597573) (lf 3441021) (lf 8560199058696801173524) (lf 1597573)) (node (lf 1026915284114751620) (lf 1008892084881145884) (lf 8781695118660283990078) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 15435874362) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040902862) (lf 1130531061630828592) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000834017453136398098442) (lf 94567060389932) (lf 7305649328194964455450) (lf 81000834017453136398098442)) (node (lf 130304007577741) (lf 1035937872303685672) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 9150611993433217990732) (lf 6107619411) (lf 6107619411)) (node (lf 1007675) (lf 8781316786604770230280) (lf 1007675) (lf 1007675))) (node (node (lf 10537312403) (lf 109960491647048) (lf 936839992964333604) (lf 10537312403)) (node (lf 135802102669479) (lf 8412634126500250615852) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269275294) (lf 114358337101832) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375389) (lf 1044936277747367944) (lf 3375389) (lf 3375389))) (node (node (lf 846763051944411276) (lf 1026906483658653724) (lf 1044949473900167206) (lf 846763051944411276)) (node (lf 6644392003) (lf 918834384642457654) (lf 6644392003) (lf 6644392003)) (node (lf 9076870068535266164902) (lf 1130522264061280282) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408201) (lf 7969732107153134878732) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409392645) (lf 85771235835932) (lf 891795194289324054) (lf 1409392645)) (node (lf 1035927981061849222) (lf 136349911810076) (lf 8560289168072744091736) (lf 1035927981061849222)) (node (lf 113263389532298) (lf 1026926274868330560) (lf 113263389532298) (lf 113263389532298)) (node (lf 811091) (lf 1130522266477199422) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 9060401204) (lf 7969786158045244817434) (lf 647215)) (node (lf 4228243495) (lf 1026943867054456872) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 16643981398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 7010456377123196321800) (lf 3162371) (lf 3162371))) (node (node (lf 12416376981) (lf 126452897726550) (lf 8560081973902582349860) (lf 12416376981)) (node (lf 34638576115739) (lf 123156845821996) (lf 34638576115739) (lf 34638576115739)) (node (lf 140752589619408) (lf 138001058463756) (lf 140752589619408) (lf 140752589619408)) (node (lf 3260711) (lf 999913475613114376) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 864776894657495068) (lf 972878686393663536) (lf 12819095703)) (node (lf 1876169) (lf 918834385582129206) (lf 1876169) (lf 1876169)) (node (lf 57731139051561) (lf 1130494776941264932) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359067) (lf 8560181039900245147660) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 3489988619) (lf 7305703369191469744150) (lf 319495)) (node (lf 58827026571307) (lf 109955995041832) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 918844280918343752) (lf 1695823) (lf 1695823)) (node (lf 958517) (lf 138003206504536) (lf 958517) (lf 958517))) (node (node (lf 2214731785) (lf 1026920779659116598) (lf 792723697592205344) (lf 2214731785)) (node (lf 105564995944592) (lf 1008900880973856812) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777865) (lf 1035953265735155812) (lf 1777865) (lf 1777865)) (node (lf 3211529) (lf 7305649318299359805448) (lf 3211529) (lf 3211529))) (node (node (lf 32437539397651) (lf 1138778) (lf 7453250308979743342630) (lf 32437539397651)) (node (lf 96111964126363120197550110) (lf 475188) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13134604255219359170596) (lf 1130512368053829652) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3375413) (lf 7305577262904345001996) (lf 3375413) (lf 3375413))) (node (node (lf 2885984291) (lf 8486322014807327686684) (lf 999913478297468976) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 8412724203990356328502) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930564976683) (lf 1130507971215212582) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424613) (lf 8559964871516177481748) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548871) (lf 3375481) (lf 936839991890591764) (lf 548871)) (node (lf 55528088969221) (lf 109961632350236) (lf 1071984267011932264) (lf 55528088969221)) (node (lf 119311039013063) (lf 125351037157434) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906480301) (lf 1130534359763107882) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155211) (lf 9329000488) (lf 1044949472826425366) (lf 1155211)) (node (lf 11068532859376786292748) (lf 900825483422728232) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123709085573321) (lf 112157300277324) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956185305) (lf 7453115184498247565320) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10403111059) (lf 1138746) (lf 972886377069330464) (lf 10403111059)) (node (lf 65425170161687) (lf 8412580083304722071596) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241755165) (lf 1130485978969063432) (lf 6241755165) (lf 6241755165)) (node (lf 3293461) (lf 7010555456314998652936) (lf 3293461) (lf 3293461))) (node (node (lf 18143888187405) (lf 1138794) (lf 7453340380972290916390) (lf 18143888187405)) (node (lf 141300197744817) (lf 125351037190196) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 1130534358420930582) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408193) (lf 7453178237092054122508) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597575) (lf 3383707) (lf 1071971070456479764) (lf 1597575)) (node (lf 30239724216359) (lf 1116978477548650524) (lf 8191327255104513048646) (lf 30239724216359)) (node (lf 58829174317131) (lf 900825484362317888) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449976881) (lf 138001998348358) (lf 7449976881) (lf 7449976881))) (node (node (lf 6346382602072256233604) (lf 1026915279751708683) (lf 828753601236353050) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 1008918473160097832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728659) (lf 13691076684) (lf 1728659) (lf 1728659)) (node (lf 1711434936395595868) (lf 7305586267904576503816) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10537312389) (lf 1117002668079775816) (lf 7010528450110397169700) (lf 10537312389)) (node (lf 105015642742935) (lf 112161729380396) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018337) (lf 1130531058946473992) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178785) (lf 8191210127429340741640) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 774704901304713244) (lf 8781650069469870669862) (lf 2214846487)) (node (lf 1859779) (lf 1035927976698921014) (lf 1859779) (lf 1859779)) (node (lf 57731273498697) (lf 137999715434528) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244363) (lf 7453232280287582666764) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 1035913685262712860) (lf 6493992586751244533782) (lf 10000343173)) (node (lf 22542605918217) (lf 864785690750451752) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495254456089550922) (lf 1026926274868363328) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 2023651) (lf 1130514570432561222) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 126453166161972) (lf 114361558581274) (lf 1302673)) (node (lf 35737416622121) (lf 1117018059967332392) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769431) (lf 15033172058) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 8781343808202534502408) (lf 3227907) (lf 3227907))) (node (node (lf 14564139159) (lf 136348770959446) (lf 1044936279626416164) (lf 14564139159)) (node (lf 11585104749883086422042) (lf 125355869110316) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181492323) (lf 138002669076492) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 8560262102494514708488) (lf 3162411) (lf 3162411))) (node (node (lf 35736342749213) (lf 1008892084880834588) (lf 7305766433879904206896) (lf 35736342749213)) (node (lf 1679493) (lf 918834386655871030) (lf 1679493) (lf 1679493)) (node (lf 66527500509225) (lf 1130500274499485732) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539291) (lf 1044949472155336716) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1368199) (lf 100059182333963) (lf 8560081966206000955414) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 136347495333928) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 112163608428616) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 138004280246376) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 100064618692662) (lf 999889283538255904) (lf 11879456909)) (node (lf 3959857203) (lf 11543150636) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 15301689444) (lf 16711950553) (lf 16711950553)) (node (lf 3326217) (lf 8560027915313891016712) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 15033171979) (lf 8781415882289246978086) (lf 85231410240267290920763402)) (node (lf 106115691372703) (lf 1116998268757737524) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638241445) (lf 1130525562193559572) (lf 15638241445) (lf 15638241445)) (node (lf 3506485) (lf 8191020978444014092300) (lf 3506485) (lf 3506485))) (node (node (lf 11476967587) (lf 918820090991296540) (lf 114361961480254) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 125356540198966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 58830516477995) (lf 114360350367782) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408231) (lf 7305604288900155785236) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 936845489448812564) (lf 286739)) (node (lf 88255274378863047984037892) (lf 8412634117704157593628) (lf 8560181067388035842110) (lf 88255274378863047984037892)) (node (lf 14564335817) (lf 7114276922) (lf 14564335817) (lf 14564335817)) (node (lf 7449960527) (lf 1130512369932877872) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 1138728) (lf 738675003700281370) (lf 1155085)) (node (lf 130304007577771) (lf 1026926274868150312) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085524113) (lf 112157300310092) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153058410315186392) (lf 5534689829625983565832) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 7748434236364146507923) (lf 1035933476740448320) (lf 127557308317728) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 105564659515436) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690001999) (lf 1130493675550572552) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277079) (lf 7969786148149640167432) (lf 3277079) (lf 3277079))) (node (node (lf 10478164982626875817996) (lf 16644137080) (lf 8560145025396877279270) (lf 10478164982626875817996)) (node (lf 9445602264933595545776) (lf 15033172020) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127008828350631) (lf 765696606900404250) (lf 127008828350631) (lf 127008828350631)) (node (lf 3522881) (lf 891789696731185164) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 774704907143184412) (lf 6125012669280108625942) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 123155772080156) (lf 8781650087062056714310) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 109964048269376) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317522337840) (lf 16846028984) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 7527046286980775231620) (lf 1116987274916986924) (lf 936839992293244954) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 123151745466408) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14497235092) (lf 737366) (lf 14497235092) (lf 14497235092)) (node (lf 2105581) (lf 8191029983444245594120) (lf 2105581) (lf 2105581))) (node (node (lf 10256777031044682629126) (lf 1035940073541779532) (lf 8560054952304818077732) (lf 10256777031044682629126)) (node (lf 9076653869361651925142) (lf 11543429164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457315872) (lf 1130484879725854732) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293473) (lf 7969885227341442498568) (lf 3293473) (lf 3293473))) (node (node (lf 4228112411) (lf 774704903854850076) (lf 8560081977201117233194) (lf 4228112411)) (node (lf 14161633475) (lf 8412580088802280210486) (lf 14161633475) (lf 14161633475)) (node (lf 7047274537) (lf 16845832224) (lf 7047274537) (lf 7047274537)) (node (lf 3457357) (lf 7969759128750899150860) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 1116978478823964700) (lf 6494001593950499291158) (lf 11074117765)) (node (lf 57727112241161) (lf 1008900880973791272) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 1008911876761583680) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 1130534361642156102) (lf 2056403) (lf 2056403))) (node (node (lf 1302663) (lf 1138740) (lf 8191210137324945391642) (lf 1302663)) (node (lf 4362477613) (lf 868392) (lf 4362477613) (lf 4362477613)) (node (lf 1549291054346977352) (lf 15435874394) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3318163) (lf 891787497707929608) (lf 3318163) (lf 3318163))) (node (node (lf 14564139145) (lf 123154631229530) (lf 8560181053094384680996) (lf 14564139145)) (node (lf 105565801250972) (lf 1116987273641803820) (lf 105565801250972) (lf 105565801250972)) (node (lf 15369789635) (lf 1130488178797658132) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 5682263784414951669772) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293649) (lf 10469408796) (lf 8560145030894435418160) (lf 53330676293649)) (node (lf 47833655337027) (lf 1026920777310191670) (lf 47833655337027) (lf 47833655337027)) (node (lf 136904835899593) (lf 1130514568150859812) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408225) (lf 675621310113693716) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134926016521) (lf 109960223064104) (lf 7305766419586253045782) (lf 40134926016521)) (node (lf 94569476931722) (lf 918834384642424872) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448519) (lf 109958277054536) (lf 14027448519) (lf 14027448519)) (node (lf 16712130791) (lf 1130531064717836382) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 12214919222) (lf 114360349671456) (lf 14027202705)) (node (lf 12282388627) (lf 819749697295401004) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905947) (lf 137999045009434) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260685) (lf 7305658325498614562824) (lf 3260685) (lf 3260685))) (node (node (lf 87421711769747) (lf 1117018061242564708) (lf 7969786164642314584102) (lf 87421711769747)) (node (lf 105565935550622) (lf 1008916274136809524) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029942616135) (lf 1130493676490096662) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522871) (lf 675616912067182604) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 7379562406379015110684) (lf 999907981276201030) (lf 12013854883)) (node (lf 1646665) (lf 900825483422728250) (lf 1646665) (lf 1646665)) (node (lf 893035) (lf 1130531060959739942) (lf 893035) (lf 893035)) (node (lf 3162479) (lf 8559982885914686996500) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 936857584076898324) (lf 1106053)) (node (lf 94569074278532) (lf 85767947468828) (lf 1044949475510779966) (lf 94569074278532)) (node (lf 15638012041) (lf 125351439925306) (lf 15638012041) (lf 15638012041)) (node (lf 61030076833839) (lf 1130522265537675312) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 42334217805837) (lf 94567328596012) (lf 891797393312579610) (lf 42334217805837)) (node (lf 103915728511141) (lf 918844280247222312) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322190992) (lf 1008918473831350348) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058409375531192) (lf 7453151213295266594824) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10182836931262867980292) (lf 12885426187) (lf 6494001601647080685604) (lf 10182836931262867980292)) (node (lf 105015777091751) (lf 9150485875051465343020) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034212558) (lf 138001058430984) (lf 15034212558) (lf 15034212558)) (node (lf 3195163) (lf 891813890416492552) (lf 3195163) (lf 3195163))) (node (node (lf 103914386137229) (lf 900805692213231644) (lf 8191246172719034187814) (lf 103914386137229)) (node (lf 1153027620096901296) (lf 15435874356) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9076870068535266394310) (lf 1130507970409906202) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227975) (lf 6493992581253686394892) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 819740903416971292) (lf 7969687076654419230742) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1035913683316555804) (lf 8560289160376162697290) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 8412634137495366893632) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974899) (lf 138004682702958) (lf 974899) (lf 974899))) (node (node (lf 253963) (lf 100064886702132) (lf 6494019610548032061466) (lf 253963)) (node (lf 7449485359) (lf 126450683035688) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470535) (lf 125351439925334) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018081) (lf 6125012661583527231496) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282224791) (lf 123154362794070) (lf 7453277329477995986980) (lf 12282224791)) (node (lf 136902151184567) (lf 1116987273641672748) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345441489) (lf 1130493675819008012) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309861) (lf 936859782294880264) (lf 3309861) (lf 3309861))) (node (node (lf 6375858207) (lf 9150359765465805717532) (lf 8560289142783976652842) (lf 6375858207)) (node (lf 1679555) (lf 900819986804178998) (lf 1679555) (lf 1679555)) (node (lf 7047258185) (lf 16846028832) (lf 7047258185) (lf 7047258185)) (node (lf 3227993) (lf 7969786150348663422988) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1351813) (lf 94567060045864) (lf 936839992024809494) (lf 1351813)) (node (lf 57727649128457) (lf 1116987273641295912) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027432077) (lf 125357211287616) (lf 14027432077) (lf 14027432077)) (node (lf 1728691) (lf 1130531063375659082) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 918834388602028086) (lf 999913476821073946) (lf 1187857)) (node (lf 106114751766673) (lf 900814488306352172) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272265) (lf 125359358771296) (lf 15101272265) (lf 15101272265)) (node (lf 3482023) (lf 6272631650169745866760) (lf 3482023) (lf 3482023))) (node (node (lf 972878684649324680) (lf 9329000538) (lf 8191327236412815376420) (lf 972878684649324680)) (node (lf 35738356244511) (lf 918834384642424884) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876069) (lf 1130496974890811412) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 6272559594774731063308) (lf 3178801) (lf 3178801))) (node (node (lf 10625756967207516225552) (lf 819740899860201500) (lf 8560181059691454447664) (lf 10625756967207516225552)) (node (lf 56630687899719) (lf 1026920777310224438) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080077512) (lf 1130496976098770982) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539297) (lf 7305586274501646270484) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740205152082650513412) (lf 9060401192) (lf 7453376400973216923670) (lf 9740205152082650513412)) (node (lf 11476942986) (lf 100062672109608) (lf 11476942986) (lf 11476942986)) (node (lf 14966972619) (lf 1026930673317609544) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 5534653800828964536328) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 112159514787898) (lf 114361020842016) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 918828887084318764) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825608357357961242) (lf 138001460928574) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 8781397851398063046664) (lf 3244303) (lf 3244303))) (node (node (lf 85772310036618) (lf 1117019160754192486) (lf 891813892429758502) (lf 85772310036618)) (node (lf 1441187619047604256) (lf 112156226453556) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 65428391780391) (lf 138001058545686) (lf 65428391780391) (lf 65428391780391)) (node (lf 3473723) (lf 936831195260567564) (lf 3473723) (lf 3473723))) (node (node (lf 8338730055520019054755) (lf 8412580074508629049372) (lf 1044946176573243466) (lf 8338730055520019054755)) (node (lf 57730333745161) (lf 1008916274136809530) (lf 57730333745161) (lf 57730333745161)) (node (lf 893029) (lf 1130507971483648042) (lf 893029) (lf 893029)) (node (lf 3408241) (lf 114359141662740) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 936838892378947604) (lf 286725)) (node (lf 55528357437477) (lf 8265042150715703230492) (lf 999917876880851032) (lf 55528357437477)) (node (lf 14564270279) (lf 1026932871938015290) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 1130522265135022122) (lf 7315497005) (lf 7315497005))) (node (node (lf 221195) (lf 126452897726504) (lf 936859783234404374) (lf 221195)) (node (lf 26941055082509) (lf 7114014760) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 136352864600136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303956299961) (lf 6272523563778688778248) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10403094675) (lf 9329000506) (lf 114361960480800) (lf 10403094675)) (node (lf 30239992635415) (lf 11543199788) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869853) (lf 138004682154094) (lf 6241869853) (lf 6241869853)) (node (lf 3195157) (lf 8191120055436793167880) (lf 3195157) (lf 3195157))) (node (node (lf 51129505521691) (lf 868359) (lf 1044936279760633894) (lf 51129505521691)) (node (lf 106115691421873) (lf 125351037157428) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608643239) (lf 1130522263792844822) (lf 128108608643239) (lf 128108608643239)) (node (lf 3309887) (lf 6493947545257412608012) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1138823) (lf 3473789) (lf 972891878654148628) (lf 1138823)) (node (lf 125355869642884) (lf 1026906483659063324) (lf 972891882009591878) (lf 125355869642884)) (node (lf 8560262142083443769480) (lf 868410) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1958094) (lf 1071953476190060592) (lf 1958094) (lf 1958094))) (node (node (lf 95118293082253) (lf 94564040146951) (lf 7969732114849716273178) (lf 95118293082253)) (node (lf 103915460010125) (lf 1117002666804314152) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586627) (lf 125358016593996) (lf 6107586627) (lf 6107586627)) (node (lf 1007725) (lf 5682272789415183171592) (lf 1007725) (lf 1007725))) (node (node (lf 10537312389) (lf 1035937874786959432) (lf 7969741127546529169444) (lf 10537312389)) (node (lf 135802102669463) (lf 8486421102795223040044) (lf 135802102669463) (lf 135802102669463)) (node (lf 14966964382) (lf 138002669043720) (lf 14966964382) (lf 14966964382)) (node (lf 3440925) (lf 1071957875511640072) (lf 3440925) (lf 3440925))) (node (node (lf 103364630315148) (lf 85769020833820) (lf 8191327237512327004198) (lf 103364630315148)) (node (lf 1630403) (lf 100061598400566) (lf 1630403) (lf 1630403)) (node (lf 9076870067985174806694) (lf 1130525562596212762) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457353) (lf 8560027917512914272268) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483134469) (lf 1026906486007955484) (lf 114359275880470) (lf 2483134469)) (node (lf 126456052375686) (lf 94561490010152) (lf 8781695136252470034526) (lf 126456052375686)) (node (lf 112163810721930) (lf 105560230510656) (lf 112163810721930) (lf 112163810721930)) (node (lf 811059) (lf 1130525565012131902) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 9328869428) (lf 8560081968405024210970) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 123152416636968) (lf 7449468967) (lf 7449468967)) (node (lf 103367511405016791359471638) (lf 1026943867054456922) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3187075) (lf 7305604282303086018568) (lf 3187075) (lf 3187075))) (node (node (lf 14563860629) (lf 126450683002891) (lf 891813892295540772) (lf 14563860629)) (node (lf 34638576050203) (lf 8486529189186280128556) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 1130507969470382092) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 1044949471886901256) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 900805692213329948) (lf 999900284157935664) (lf 14966579351)) (node (lf 1646725) (lf 8265060179407863906358) (lf 1646725) (lf 1646725)) (node (lf 8121032777) (lf 1130496975964553252) (lf 8121032777) (lf 8121032777)) (node (lf 3391835) (lf 7969903243938975268876) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 9328558120) (lf 7453277321781414592534) (lf 581639)) (node (lf 58827831877675) (lf 112155286732840) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 918844281186779208) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 122059750285406) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 1026920779927552054) (lf 891802890870751264) (lf 3288473609)) (node (lf 12886352016) (lf 1026915279751774252) (lf 12886352016) (lf 12886352016)) (node (lf 2040025) (lf 9150621013826612281444) (lf 2040025) (lf 2040025)) (node (lf 3227913) (lf 7453223270889304653832) (lf 3227913) (lf 3227913))) (node (node (lf 50029725442067) (lf 1117015861950873696) (lf 936842192121839654) (lf 50029725442067)) (node (lf 11732417495893935505438) (lf 900825483422728244) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13134604257418382426148) (lf 1130514567077117972) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391797) (lf 7453151215494289850380) (lf 3391797) (lf 3391797))) (node (node (lf 2886000675) (lf 819740901202378780) (lf 1044949474571255856) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 1008906379203444790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801099) (lf 1130512369261789222) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457381) (lf 6125012668180596998164) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 8191102047635353419796) (lf 155659)) (node (lf 29140078338053) (lf 918820091662532636) (lf 936857586895470654) (lf 29140078338053)) (node (lf 128107132035271) (lf 704570) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307430383788) (lf 101166881923120) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1269899) (lf 136348502523944) (lf 8191327228716233981974) (lf 1269899)) (node (lf 97318390292645) (lf 105558888153128) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556937) (lf 13690912844) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956185273) (lf 936825697433911304) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013723795) (lf 105562176667712) (lf 1044943972181000224) (lf 12013723795)) (node (lf 65424633159703) (lf 8486367059599694495788) (lf 65424633159703) (lf 65424633159703)) (node (lf 12839366271999406604316) (lf 693629117660348424) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3162391) (lf 7305703361494888349704) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521685) (lf 16643981319) (lf 936853187238281254) (lf 51129505521685)) (node (lf 106115557171377) (lf 136347495645236) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805324288167) (lf 137999044313114) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440961) (lf 8191048000041778364428) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 9060401163) (lf 8191327227616722354196) (lf 1204363)) (node (lf 56628540153895) (lf 10469720092) (lf 8560262136579375169606) (lf 56628540153895)) (node (lf 50032947060803) (lf 8265042170506912530496) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449944113) (lf 138002266783818) (lf 7449944113) (lf 7449944113))) (node (node (lf 7526974222789667537028) (lf 1026915282369413164) (lf 7010510430214329516058) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 1026932871938015272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777875) (lf 136353133035596) (lf 1777875) (lf 1777875)) (node (lf 2105595) (lf 7453160220494521352200) (lf 2105595) (lf 2105595))) (node (node (lf 1237015) (lf 13422878792) (lf 7305676355290286866468) (lf 1237015)) (node (lf 135802505322663) (lf 94564040491052) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332555800609) (lf 1130534357481406472) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211553) (lf 8560145008904202862600) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 6715389547731715719196) (lf 7010555475006696325162) (lf 4228128799)) (node (lf 13624729795) (lf 100062672142390) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 137999849668640) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260747) (lf 936839991353720844) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074084997) (lf 1035913685531148316) (lf 7305649325995941199894) (lf 11074084997)) (node (lf 57727112241189) (lf 900814488306286632) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285601153036) (lf 105560230543424) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2023635) (lf 138002669551686) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 136348502523956) (lf 972878684917268506) (lf 1695889)) (node (lf 4362477615) (lf 15301640232) (lf 4362477615) (lf 4362477615)) (node (lf 66526426882121) (lf 125351439925338) (lf 66526426882121) (lf 66526426882121)) (node (lf 3252619) (lf 738665108095631368) (lf 3252619) (lf 3252619))) (node (node (lf 12416360585) (lf 1106006) (lf 936853187104063524) (lf 12416360585)) (node (lf 12953559213) (lf 1035922479409578028) (lf 12953559213) (lf 12953559213)) (node (lf 7181459523) (lf 1130525561656688652) (lf 7181459523) (lf 7181459523)) (node (lf 3195179) (lf 8560289124092278980616) (lf 3195179) (lf 3195179))) (node (node (lf 53328528793629) (lf 1026906483658752028) (lf 7453340386469849055280) (lf 53328528793629)) (node (lf 1876101) (lf 112162400469046) (lf 1876101) (lf 1876101)) (node (lf 136904835916005) (lf 138001058660388) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178845) (lf 8191327223218675843084) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1630343) (lf 9060171816) (lf 8781442895090918227990) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 426024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1026930672914841672) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 138004682899566) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 100064887128118) (lf 792724797103849504) (lf 14026940557)) (node (lf 3557187603) (lf 7379517379178834346028) (lf 3557187603) (lf 3557187603)) (node (lf 16711885001) (lf 136354743648356) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 6272640657369000624136) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 1035953267681312868) (lf 828759099599880230) (lf 85232590831888008332066826)) (node (lf 105565935550622) (lf 12885426228) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906676901) (lf 1130534358286712852) (lf 15906676901) (lf 15906676901)) (node (lf 3522869) (lf 8559955859918876213260) (lf 3522869) (lf 3522869))) (node (node (lf 12013838499) (lf 85767947239452) (lf 972881985465417790) (lf 12013838499)) (node (lf 1035937878814244998) (lf 1035927976967716918) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176133265261609034) (lf 138002669289510) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457383) (lf 936833394820726804) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 8560081965106489327636) (lf 548883)) (node (lf 88255274414891845003001860) (lf 8486421093999130017820) (lf 8781541996272953114686) (lf 88255274414891845003001860)) (node (lf 15638077641) (lf 737338) (lf 15638077641) (lf 15638077641)) (node (lf 7449960495) (lf 1130514568956166192) (lf 7449960495) (lf 7449960495))) (node (node (lf 42333143965709) (lf 94567328546860) (lf 747682203089240090) (lf 42333143965709)) (node (lf 103915460059301) (lf 105560230330408) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322191048) (lf 1117004865827717196) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315186360) (lf 5682263782215928414216) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1220629) (lf 105560230330375) (lf 999917870841004064) (lf 1220629)) (node (lf 105015777091763) (lf 7527172396562072010796) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909938767) (lf 1130494775062216712) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293463) (lf 8191147077034557440008) (lf 3293463) (lf 3293463))) (node (node (lf 10478164980977407000588) (lf 774704900767809564) (lf 8781505954281794551846) (lf 10478164980977407000588)) (node (lf 1153027620231151800) (lf 1035953265466703924) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 135805726941383) (lf 1130496975293464602) (lf 135805726941383) (lf 135805726941383)) (node (lf 3547567) (lf 909804095509102604) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 85770967089180) (lf 828747003898052630) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1026906484061798428) (lf 972891882278027338) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 918839882871832640) (lf 58829979607107) (lf 58829979607107)) (node (lf 202317388120112) (lf 138003206307928) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 253969) (lf 11543085067) (lf 7969741122048971030554) (lf 253969)) (node (lf 3288719403) (lf 125351037157416) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 1026943867054456918) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105533) (lf 8559964864919107715080) (lf 2105533) (lf 2105533))) (node (node (lf 10256777044239291965446) (lf 13690830859) (lf 828759099465662500) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 1008900880974168108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401323098144) (lf 1130485979237498892) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3178789) (lf 8191246156226359771144) (lf 3178789) (lf 3178789))) (node (node (lf 6375596059) (lf 8264916049926136627228) (lf 114361558712362) (lf 6375596059)) (node (lf 13758963907) (lf 864791191127326774) (lf 13758963907) (lf 13758963907)) (node (lf 66527500754985) (lf 138001460477984) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359063) (lf 8191120057635816423436) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155205) (lf 10470088732) (lf 828753600967917590) (lf 1155205)) (node (lf 26940786647049) (lf 1026915279751708712) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906480331) (lf 123158187999296) (lf 15906480331) (lf 15906480331)) (node (lf 2056371) (lf 138002669584458) (lf 2056371) (lf 2056371))) (node (node (lf 1695879) (lf 100064886734902) (lf 936857584479551514) (lf 1695879)) (node (lf 35737416572945) (lf 16643981352) (lf 35737416572945) (lf 35737416572945)) (node (lf 1549304248956297302) (lf 868442) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3350935) (lf 114358336356360) (lf 3350935) (lf 3350935))) (node (node (lf 101165137297544) (lf 125353654517850) (lf 972891879727890468) (lf 101165137297544)) (node (lf 1564735) (lf 11543593004) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 137998641659924) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 666609712812425228) (lf 3391789) (lf 3391789))) (node (node (lf 10625612834976808796176) (lf 819740897981153308) (lf 936857585955946544) (lf 10625612834976808796176)) (node (lf 56629748359235) (lf 100062672371766) (lf 56629748359235) (lf 56629748359235)) (node (lf 136355080093924) (lf 138002669273124) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440993) (lf 6051207677487115059220) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740061023700435124228) (lf 109960491499560) (lf 7969849206241004863510) (lf 9740061023700435124228)) (node (lf 94569476931722) (lf 100061329932328) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966989007) (lf 13422510152) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 1130534363252768862) (lf 16712130743) (lf 16712130743))) (node (node (lf 936845489248239752) (lf 12214951990) (lf 972868784883023904) (lf 936845489248239752)) (node (lf 100067571941522) (lf 100067101294636) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232909840411) (lf 137999850315814) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 936839991085285384) (lf 3293453) (lf 3293453))) (node (node (lf 711654513434574986) (lf 15301927012) (lf 8560081975002093977638) (lf 711654513434574986)) (node (lf 12819284126) (lf 1026930672914726964) (lf 12819284126) (lf 12819284126)) (node (lf 61029942616103) (lf 1130494776001740822) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359035) (lf 6051207673089068548108) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 7527136358968959959068) (lf 1044943977549987910) (lf 15235080355)) (node (lf 57730333745223) (lf 105559156588602) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742821) (lf 1130534359494672422) (lf 7315742821) (lf 7315742821)) (node (lf 3211631) (lf 765693303332274196) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 8191246162823429537812) (lf 1138821)) (node (lf 125355869642914) (lf 1026906483659030556) (lf 8191327250706466537534) (lf 125355869642914)) (node (lf 128107668971721) (lf 1117018059967332410) (lf 128107668971721) (lf 128107668971721)) (node (lf 13503516619794991923246) (lf 999895882152001584) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 80999653353768227677749252) (lf 864785695515344940) (lf 6125057707475405668378) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 109956934729768) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 9150593979034708475980) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056315) (lf 936830095480487944) (lf 2056315) (lf 2056315))) (node (node (lf 1243008891726479364) (lf 12886040640) (lf 828753601907441700) (lf 1243008891726479364)) (node (lf 105015777091735) (lf 109962706092076) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269275294) (lf 1130507969201946632) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244315) (lf 114361558433800) (lf 3244315) (lf 3244315))) (node (node (lf 86321998758028) (lf 918820090991149084) (lf 8560181054193896308774) (lf 86321998758028)) (node (lf 1597507) (lf 868404) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 1130512368456482842) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 828752500785184780) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 85771235573788) (lf 8191048005539336503318) (lf 872488965)) (node (lf 127005875298467) (lf 126454307012636) (lf 999917878491463768) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 918839884214009920) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007715) (lf 1130512370872401982) (lf 1007715) (lf 1007715))) (node (node (lf 385035) (lf 9328607284) (lf 828755800259641370) (lf 385035)) (node (lf 3154468903) (lf 7114276904) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 15301640278) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018049) (lf 6272586614173472079880) (lf 17249018049) (lf 17249018049))) (node (node (lf 100615985488019) (lf 123154631229526) (lf 936845490522554404) (lf 100615985488019)) (node (lf 16711622839) (lf 11543461932) (lf 16711622839) (lf 16711622839)) (node (lf 123709958062288) (lf 1130494775330652172) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162407) (lf 7969903241739952013320) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 94568469331996) (lf 891813893100847152) (lf 10671579287)) (node (lf 1876163) (lf 8265042165009354391606) (lf 1876163) (lf 1876163)) (node (lf 7047258153) (lf 138003205521440) (lf 7047258153) (lf 7047258153)) (node (lf 3277145) (lf 8560081960708442816524) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1105927) (lf 94567328481320) (lf 7969741119849947774998) (lf 1105927)) (node (lf 10920940892388331929636) (lf 11543085096) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130306155323533) (lf 126456722931776) (lf 130306155323533) (lf 130306155323533)) (node (lf 1126035161941164210) (lf 1130534361910591562) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1140957193) (lf 918834388870463542) (lf 8191327230915257237530) (lf 1140957193)) (node (lf 105564995944592) (lf 918828887084269612) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711950553) (lf 126458870415456) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 6493992579054663139336) (lf 3547567) (lf 3547567))) (node (node (lf 118759605059720) (lf 136348770959450) (lf 8560262117887677497380) (lf 118759605059720)) (node (lf 35738356211759) (lf 1008906378532012084) (lf 35738356211759) (lf 35738356211759)) (node (lf 59930162520101) (lf 1130500273425743892) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244337) (lf 6493920523659648335884) (lf 3244337) (lf 3244337))) (node (node (lf 10625756967207516209168) (lf 819740900128636956) (lf 8781541988576371720240) (lf 10625756967207516209168)) (node (lf 98530627489893313900199942) (lf 1035927976699183158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030211084363) (lf 792724802137096230) (lf 61030211084363) (lf 61030211084363)) (node (lf 3162467) (lf 936831195797438484) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9740205152083120300038) (lf 9328836648) (lf 936857584211116054) (lf 9740205152083120300038)) (node (lf 1417261) (lf 12214255656) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 9150611991234194735176) (lf 16040714443) (lf 16040714443)) (node (lf 13872496543863466164312) (lf 5682227753418909384712) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812127763) (lf 9328836666) (lf 972874282441244704) (lf 1812127763)) (node (lf 1387172460461588500) (lf 94564040261676) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825608357357895706) (lf 138001997799494) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260687) (lf 6494019600652427411464) (lf 3260687) (lf 3260687))) (node (node (lf 86871821664394) (lf 15436144742) (lf 909828290939273254) (lf 86871821664394)) (node (lf 175926223028272) (lf 1008918473160097844) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 1130507970141470742) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506491) (lf 7969669056758351577100) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 864776897476165660) (lf 118761215950936) (lf 1351717)) (node (lf 1477237858288345158) (lf 1035937872303685690) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 893005) (lf 1130512369530224682) (lf 893005) (lf 893005)) (node (lf 3441009) (lf 999880487445200916) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 6494001592850987663380) (lf 548869)) (node (lf 29139809902597) (lf 900805694495195164) (lf 1044953873154637912) (lf 29139809902597)) (node (lf 15638012103) (lf 112157300195386) (lf 15638012103) (lf 15638012103)) (node (lf 15906676941) (lf 1130525563669954602) (lf 15906676941) (lf 15906676941))) (node (node (lf 352267) (lf 126450682626059) (lf 972891878788366358) (lf 352267)) (node (lf 59926672416805) (lf 136347495383080) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858317001) (lf 112156226535500) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905775456473) (lf 6493884492663606050824) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013707411) (lf 1105978) (lf 1044939574134423584) (lf 12013707411)) (node (lf 34638307581975) (lf 864785692227010604) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321741) (lf 1130480481410842632) (lf 6510321741) (lf 6510321741)) (node (lf 3227925) (lf 8560054936911655288840) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 1106026) (lf 1071957877524906022) (lf 15944730714125)) (node (lf 106115691389105) (lf 704564) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726957799) (lf 1130525562327777302) (lf 135805726957799) (lf 135805726957799)) (node (lf 3350935) (lf 7010456379322219577356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3506557) (lf 999913476418420756) (lf 1204359)) (node (lf 1368103) (lf 1035913683048022044) (lf 999913479773864006) (lf 1368103)) (node (lf 1663051) (lf 16643981370) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 1130534360165761072) (lf 16040902862) (lf 16040902862))) (node (node (lf 95118293049477) (lf 94567328858156) (lf 6272640667264605274138) (lf 95118293049477)) (node (lf 130303739076749) (lf 13422362664) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586579) (lf 126457528238156) (lf 6107586579) (lf 6107586579)) (node (lf 1007709) (lf 6051207670890045292552) (lf 1007709) (lf 1007709))) (node (node (lf 1286293) (lf 109960491778120) (lf 8560036937906308562980) (lf 1286293)) (node (lf 105015642841239) (lf 918828889097732140) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 1130522262853320712) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 7305766411889671651336) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 1116978477548240924) (lf 8560262118987189125158) (lf 1302559)) (node (lf 1663171) (lf 1008906378532044854) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 1130531060154433562) (lf 1908841) (lf 1908841)) (node (lf 3162443) (lf 6494001588452941152268) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 1026906483658555403) (lf 972859988789952534) (lf 2483200005)) (node (lf 1035927981061849222) (lf 819749693805658152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113263322349706) (lf 12885606464) (lf 113263322349706) (lf 113263322349706)) (node (lf 111830139851395718072385586) (lf 1130531062570352702) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187979) (lf 125353386082356) (lf 855785094605422618) (lf 1187979)) (node (lf 7449600047) (lf 15033172008) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 123152416637018) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 7969687068957837836296) (lf 3195139) (lf 3195139))) (node (node (lf 12416376969) (lf 9329000534) (lf 114361558663204) (lf 12416376969)) (node (lf 11585104751532957909034) (lf 1026915280154820652) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181475939) (lf 1130512367516958732) (lf 7181475939) (lf 7181475939)) (node (lf 3408169) (lf 1071971069651173384) (lf 3408169) (lf 3408169))) (node (node (lf 14966841503) (lf 918820090991247388) (lf 1044936280431722544) (lf 14966841503)) (node (lf 15369576581) (lf 8412634131997808754742) (lf 15369576581) (lf 15369576581)) (node (lf 8121032745) (lf 792723702222815268) (lf 8121032745) (lf 8121032745)) (node (lf 3473755) (lf 8191264172823892541452) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122439) (lf 100059182333959) (lf 936845489583030294) (lf 1122439)) (node (lf 58827831894059) (lf 123151745187880) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 8265060189303468556360) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 138003609157726) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 1035927978913873974) (lf 909817289648668704) (lf 3288604689)) (node (lf 1466419) (lf 94565113954348) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 126459138850916) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260681) (lf 936838891573641224) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 1117015862219309152) (lf 8191120071929467584550) (lf 50031738724379)) (node (lf 11732417495893667069982) (lf 105558888153140) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13134604257418583777316) (lf 114359142408212) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3424565) (lf 936830095748923404) (lf 3424565) (lf 3424565))) (node (node (lf 6644097059) (lf 100066027552796) (lf 8191327243009885143088) (lf 6644097059)) (node (lf 127007486189767) (lf 123157516910646) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076801067) (lf 1130514568285077542) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539301) (lf 6272586620770541846548) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 8560036929110215540756) (lf 286731)) (node (lf 55528894341157) (lf 918820091930968092) (lf 7969885257028256448574) (lf 55528894341157)) (node (lf 114912455614601) (lf 123151745499194) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 138001058758704) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 136348770959400) (lf 8560262110191096102934) (lf 1400971)) (node (lf 103915728511147) (lf 105559156588584) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724066449) (lf 1008918473160212556) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956054201) (lf 8190984947447971807240) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161207443) (lf 105562445135936) (lf 114362765885472) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 864785693569187884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 1130488177992351752) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 7453277314084833198088) (lf 3211543) (lf 3211543))) (node (node (lf 51129505521677) (lf 16644104312) (lf 7969849215037097885734) (lf 51129505521677)) (node (lf 141300197695665) (lf 737332) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608413863) (lf 1130493676758532122) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473729) (lf 765688905285763084) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 85770966990876) (lf 693636808134836246) (lf 1335435)) (node (lf 30239724199971) (lf 8412724189696705167388) (lf 8781623065464292442182) (lf 30239724199971)) (node (lf 58829040083011) (lf 8412616123096857378880) (lf 58829040083011) (lf 58829040083011)) (node (lf 202317522370664) (lf 13960151157) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 7527046280383705464964) (lf 1035922481624170540) (lf 7305658335394219212826) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 112157300195368) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728661) (lf 125351037190230) (lf 1728661) (lf 1728661)) (node (lf 2056429) (lf 936831194992132104) (lf 2056429) (lf 2056429))) (node (node (lf 47832447049751) (lf 112159514902604) (lf 7453250307880231714852) (lf 47832447049751)) (node (lf 135802505322647) (lf 1026915279752052780) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401457348696) (lf 666609718516678668) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244321) (lf 7453376393276635529224) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 7527046286976412385308) (lf 7305703380186586021930) (lf 6375612447)) (node (lf 14161600707) (lf 12214288438) (lf 14161600707) (lf 14161600707)) (node (lf 8121032807) (lf 138000118136864) (lf 8121032807) (lf 8121032807)) (node (lf 3391821) (lf 8560036924712169029644) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122437) (lf 85769020735495) (lf 936838892513165334) (lf 1122437)) (node (lf 26940786663433) (lf 918828887084204072) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495254456089550860) (lf 12885639232) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 2023603) (lf 1130525565549002822) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 1105972) (lf 7305766421785276301338) (lf 1302667)) (node (lf 35737416605737) (lf 1117019159478976552) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769417) (lf 15301640282) (lf 66526963769417) (lf 66526963769417)) (node (lf 3285391) (lf 747672307484590088) (lf 3285391) (lf 3285391))) (node (node (lf 14563844233) (lf 704523) (lf 936857585150640164) (lf 14563844233)) (node (lf 12953559197) (lf 9150620983040286703660) (lf 12953559197) (lf 12953559197)) (node (lf 106993846205060452603936802) (lf 1130534357749841932) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3244331) (lf 8781650052977196253192) (lf 3244331) (lf 3244331))) (node (node (lf 53328528777233) (lf 85769020932124) (lf 936853187909369904) (lf 53328528777233)) (node (lf 1026932878649868420) (lf 100061598629942) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 128108608659657) (lf 1130507971080994852) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277151) (lf 8560262104693537964044) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122313) (lf 9328607272) (lf 114361558548502) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 864791188308672552) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 13422477384) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 1130525566756962392) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 1116992772206690358) (lf 101166210138144) (lf 11879456905)) (node (lf 3959873587) (lf 8264961094718503436332) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189211) (lf 15435907174) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195149) (lf 6494001586253917896712) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 125353654567012) (lf 7305703377987562766374) (lf 85232590957989897477251082)) (node (lf 12886466742) (lf 918844280247222324) (lf 12886466742) (lf 12886466742)) (node (lf 1062977070778040484) (lf 1130488178931875862) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359031) (lf 8781316788803793485836) (lf 3359031) (lf 3359031))) (node (node (lf 15235063971) (lf 85769020981276) (lf 114362498351174) (lf 15235063971)) (node (lf 1035941177416278150) (lf 126456051843126) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 109412288176133265261609002) (lf 1130522264866586662) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391851) (lf 7969687075554907602964) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 114361558532116) (lf 548899)) (node (lf 125905692565667) (lf 918820093004709916) (lf 972891881472720958) (lf 125905692565667)) (node (lf 14027399305) (lf 1026943867054456890) (lf 14027399305) (lf 14027399305)) (node (lf 7449927759) (lf 114361021456432) (lf 7449927759) (lf 7449927759))) (node (node (lf 42333143932933) (lf 819749699241558060) (lf 765696601867157530) (lf 42333143932933)) (node (lf 95119232770189) (lf 1116998268757737512) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265082710607389065360) (lf 13690945612) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058410315055288) (lf 666607513789169672) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 29139004465171) (lf 105560230330379) (lf 1044953867785797664) (lf 29139004465171)) (node (lf 101717107957927) (lf 8486403088396713525292) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913153249393756454942) (lf 1130496974085505032) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326231) (lf 8560081958509419560968) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 85765396955164) (lf 936857585284857894) (lf 86322065875085)) (node (lf 1153027620231151792) (lf 1117018059967332404) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407143297191) (lf 1130500273828397082) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 114358604791820) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 85771235524636) (lf 7010456384819777716246) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 9150611967044938924060) (lf 1044949476316086346) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 918839883140268096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 138003608961118) (lf 1007735) (lf 1007735))) (node (node (lf 385041) (lf 11543863340) (lf 8191102050933888303130) (lf 385041)) (node (lf 3288719399) (lf 704552) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 123152416637014) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941693) (lf 693629111553441800) (lf 1941693) (lf 1941693))) (node (node (lf 84023517546408279781031942) (lf 9060434006) (lf 7010555471708161441828) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 1035922479141044268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025179345) (lf 1130488178260787212) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195173) (lf 8560181037701221892104) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 8412490002516081475612) (lf 1044936280029069354) (lf 4228112407)) (node (lf 1646787) (lf 105565330604086) (lf 1646787) (lf 1646787)) (node (lf 57731273269289) (lf 138001997414432) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490135) (lf 8560054939110678544396) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 10469212171) (lf 7010510428015306260502) (lf 11074183301)) (node (lf 57727649128485) (lf 1035922479140667432) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980237) (lf 1026926275271098432) (lf 13758980237) (lf 13758980237)) (node (lf 1859795) (lf 1130522267282505802) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 864791188308672523) (lf 7969885237237047148570) (lf 1695903)) (node (lf 4362477609) (lf 819749693805723692) (lf 4362477609) (lf 4362477609)) (node (lf 1549304248486510664) (lf 16643981402) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3416479) (lf 1044909887320227848) (lf 3416479) (lf 3416479))) (node (node (lf 118757323341960) (lf 126453166162010) (lf 999913477492162596) (lf 118757323341960)) (node (lf 35738356244535) (lf 136350985551916) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 1130493676355878932) (lf 15504007363) (lf 15504007363)) (node (lf 3440941) (lf 6051198665889813790732) (lf 3440941) (lf 3440941))) (node (node (lf 10625756950164884652048) (lf 7379517370382741323804) (lf 7969885249331675054128) (lf 10625756950164884652048)) (node (lf 47834058006599) (lf 12214517814) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541542600) (lf 1130525563267301412) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490145) (lf 6124994653782087483412) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205138888510980100) (lf 112159246352424) (lf 8191210135125922136086) (lf 9740205138888510980100)) (node (lf 11544125578) (lf 1008906378532012072) (lf 11544125578) (lf 11544125578)) (node (lf 16040730831) (lf 1008916274808094792) (lf 16040730831) (lf 16040730831)) (node (lf 16577781943) (lf 1130534363923857512) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 105557411708935) (lf 1044926379994693664) (lf 1204243)) (node (lf 1387172460461703204) (lf 864785690750566444) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 50033349713947) (lf 138000118751274) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 7969741112153366380552) (lf 3162383) (lf 3162383))) (node (node (lf 711654513434574986) (lf 15301959780) (lf 8781442903887011250214) (lf 711654513434574986)) (node (lf 1581121) (lf 13422362676) (lf 1581121) (lf 1581121)) (node (lf 57731273252903) (lf 1130496975025029142) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 6272568601973985820684) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 864776896133988380) (lf 114362766786634) (lf 12013887651)) (node (lf 48933166964745) (lf 105560230330426) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742797) (lf 1130500274902138922) (lf 7315742797) (lf 7315742797)) (node (lf 3285391) (lf 855765297221861396) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 936859783100186644) (lf 1204357)) (node (lf 1026915284114751620) (lf 85769021210652) (lf 8560262132181328658494) (lf 1026915284114751620)) (node (lf 119311039013001) (lf 15301640250) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040902862) (lf 1130525564072607792) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000833945388945089052676) (lf 900814492802809900) (lf 6272631660065350516762) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 1008916274136809512) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229187940496) (lf 123158993305676) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007723) (lf 8191020976244990836744) (lf 1007723) (lf 1007723))) (node (node (lf 10537312403) (lf 918844284475113544) (lf 7010510435711887654948) (lf 10537312403)) (node (lf 135802505339063) (lf 918828888023990316) (lf 135802505339063) (lf 135802505339063)) (node (lf 15034212510) (lf 1130512367248523272) (lf 15034212510) (lf 15034212510)) (node (lf 3277083) (lf 972878683709308936) (lf 3277083) (lf 3277083))) (node (node (lf 103364630364308) (lf 85767678656540) (lf 972891879862108198) (lf 103364630364308)) (node (lf 5033746499) (lf 16643981364) (lf 5033746499) (lf 5033746499)) (node (lf 8781695141208057757862) (lf 1130514567479771162) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293511) (lf 7453223273088327909388) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 900805696709787676) (lf 8559982887014198624278) (lf 1409359877)) (node (lf 100066766635142) (lf 1116978477548781596) (lf 1044953874765250648) (lf 100066766635142)) (node (lf 927853687049044106) (lf 112163071557696) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007699) (lf 1130514569895690302) (lf 1007699) (lf 1007699))) (node (node (lf 385055) (lf 109960223064116) (lf 7010555466210603302938) (lf 385055)) (node (lf 4228243499) (lf 136347495645224) (lf 4228243499) (lf 4228243499)) (node (lf 65427317907527) (lf 15435874390) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248821441) (lf 6493947543058389352456) (lf 17248821441) (lf 17248821441))) (node (node (lf 819742003734659206) (lf 125353386082390) (lf 7969786163542802956324) (lf 819742003734659206)) (node (lf 16711688377) (lf 8412724198492798189612) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668568) (lf 1130496974353940492) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211559) (lf 8191264170624869285896) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 819740897712701468) (lf 909828291610361904) (lf 12819095707)) (node (lf 1679561) (lf 900819988146356278) (lf 1679561) (lf 1679561)) (node (lf 66527500738633) (lf 138003608223776) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293529) (lf 114361558466572) (lf 3293529) (lf 3293529)))) (node (node (node (lf 73735) (lf 3489988615) (lf 8560036930209727168534) (lf 73735)) (node (lf 10920940892388331929608) (lf 100059182432296) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15906480269) (lf 12885770304) (lf 15906480269) (lf 15906480269)) (node (lf 991349) (lf 118761215402072) (lf 991349) (lf 991349))) (node (node (lf 2214731789) (lf 100064618528822) (lf 8560262112390119358490) (lf 2214731789)) (node (lf 12886352044) (lf 94563771777068) (lf 12886352044) (lf 12886352044)) (node (lf 1843417) (lf 15033253984) (lf 1843417) (lf 1843417)) (node (lf 3383707) (lf 828752500516749320) (lf 3383707) (lf 3383707))) (node (node (lf 118759605043336) (lf 1106010) (lf 828755801064947750) (lf 118759605043336)) (node (lf 35738356211743) (lf 1026920777309929524) (lf 35738356211743) (lf 35738356211743)) (node (lf 13134604257418583777378) (lf 138001058529300) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3260721) (lf 828743704692031500) (lf 3260721) (lf 3260721))) (node (node (lf 1335331) (lf 8264961085922410414108) (lf 936859784979234864) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 100062672404534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084331) (lf 1130500274633703462) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375461) (lf 7969669061156398088212) (lf 3375461) (lf 3375461)))) (node (node (node (lf 900799099506311300) (lf 9328869416) (lf 7969885235038023893014) (lf 900799099506311300)) (node (lf 26941055131685) (lf 112155286781992) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 125357748158536) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 630578716770140168) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3422740499) (lf 9328869434) (lf 1044931877552914464) (lf 3422740499)) (node (lf 1499191) (lf 1026915279751823404) (lf 1499191) (lf 1499191)) (node (lf 104576584816600607743361050) (lf 138002266234954) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 7010528434717234380808) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 15435874315) (lf 114361558679590) (lf 1286173)) (node (lf 175926223028256) (lf 112157300195380) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214782563847118798918) (lf 1130512368188047382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 6051225687487578062860) (lf 3522875) (lf 3522875))) (node (node (lf 29139809902627) (lf 105563585773596) (lf 122059750834270) (lf 29139809902627)) (node (lf 12101532535098123534344) (lf 13422362682) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 892973) (lf 1130514568553513002) (lf 892973) (lf 892973)) (node (lf 3457393) (lf 1044916484389994516) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p41291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc06f92d70106035c0e381c3088e39d46c58e5d167603f427a9304a633206c38d53179a9e16dc98a8dc101be4b5c041827d051a09ec6ec8033006e01149778da90306027437686c50e324c5c1b880d7038e070c2238e751b16397407e84f502d94c5e2db92e1262b1ac43579313855e0acc987c08f261d4c362db86b10d5e031c065837105b64c34157931185664c3e0f5827aa61b03b4736530b88a639b2984c47b0a494c1e40c8796a60b05b4062871b2607206c37c400b82da1c6c38f86c90d9e1be43d680c5001610da2dbc5b71c754c0638f87f70f594bd607e806125e94bfe07392fa91671ac435688b2a5fb0dc406c837708c64bee0ea92f9818a4b1c39552f3811a05e25a7cb4f0306022c6a752f18caa1924034806b066a2c922dbc5b71c4e0e1c1b880cb05b94bae36286e100e916de96e8e0b0b6e09fc6ec82811a9e014c04582b51b824b5c9788d2d25e605fc05580cb149a05e417f831d063636a46c58df501fa079497552f380be039c96b82b5010e4bcc0e381c3037e39d46c58da916764bde07e80c525eb1bdc37c86fb0d8a1b24366872b0e361c440eb816d0a2204ca979c2b5010e0dd41b8831b06ee37d40f292eca5e3014c04586b101d2086c0558033029a067c977c1bf16614bb612780e725ae018c0ea872b0e5e1b1436686f70e7a1b94062823500fa15c41ec8e530a3e39b2975c063049e04c411992e98e261fdc3a152e7826201d4972c70d25bf206437052c590361c122dbd2df1c760e1c71392c514ba16dc10e8dd9049237d418d8374a5bf0dc4962d2df114e032c0e381c3037e39d46c592c51cba4a9472984c116594b8e4158804a5bf071c0e181bf1cea362c6d484f51cba4a9496f8e52a5c30e1c71d52df89822cca96ec08f04ed4b6e2298442a5b31b4c3a247ef90421fba112c745018a1b4c37f421d843a008411252d7834e06a40d58da91b164b4e04692d2a5ab07941194b178a4a39d22dbc5b7164a2c5a969c10b02f94b4616c80c50eb64b1e40c86f6a58b36a46e08b4f0d6213d44d981a1033e0144057845b1cd92d3e0bf8181030635b46a78b4d80a202aa59dc46b08ce2ca672992a51cb92c960698374962f16dc1b78375038e06fc58b8d2d14ba38ec1c38e27049e09546fa8b1b8db2376258bce3b1b8236a473a86b10d5a054c0a68e710a7e35b40cf852b030226d2526c0cb06e91ffe03586d983d208fa2dbc5b70d5a192436c86df867a1a5236cc5b70dbe1a4471d45b78b6e1b645ab46db8db61ffa36cc6d90cd22cca459c0ef115f0e6c1b846d98b4e1b7c263867d101e1b643fe8b550be618ba2dbc6df0b6e22cc73b86510c9216bc457859b080a2932457cb17115e2d3459b83c107724b1c59248b38b8a39da2dbc6511cee19244598b1b14b616dc5a792c90b3922ce4598b3b16a60f041dc8b288dbf4b1436f52cf80da0e941f652cd804600dc10d52cb809e49ca36fc6df16ad207640e86aa96532ca4963c4450862397236fd2c70dbd2cc6046817c8dbf4b2473886510c92362c36f8e770b3a2cc425b84b91cea394c0e38b5188fe1492598cb310b6a294236fcd8b1ce234142d38b5525962c742e78b510a96199c33f880b0dbe1fa42bf84b916654b2e73884cd16654b2618d8e3aa58f0c7471d52c58d5a1924961c33d0d2d1dce06b83708ee3133c2e287d48dbb1b743b946d786921dd43bb86df0dae1d8c405877105ee19fc126830ea51f4a3c3ba52c183e607d432e52bf89c24af62e886928323059c0c852aba5561dd295dc80d0ecb20843b252b3901e1b643c6837c8a631aac29892b3103d4ae633a86bd06761a5a95bc1ed00711e2636f8788a56b0dfc18887890edf20ac3b752b390421f4a958c1d106fd4abe093819ea51f20ac3b147c985f21f0e355928f0ecd1a0632f86808e471f0c41587228efb1f243ec877ca55b20ac3e152ab9056202a3dac82b0f691c9639292a990221d9a953c4dd0d761a4a3eac67d093f14bc40788110fa9125624a80cd093d29362e285c7149909d604781eb04e94a960488479075a111a950d2a11e814a8e35d869aa5433d141fa8f30a53f1cf494ec8190eb54a6e1a686b8a53301b41f452978f3a4a563fb8712a527034406a8038a5231aac3f1928f9022208a0f6c1ed03de1972946c06d08f20fa2945c06d0d2619cc1f8528989060362943c6bd0d354a163398698a507019c210807ea50311d424e527f8bb6175c33986970d5a197293ec06701de01fa93dc06724f3106c03f52778a721ae293acd2109ea34a221fc091074e10fa28fc47300da100c1d283ea8a37147c06b851aa4e7019c078841700fd49c623a8520a4df019c239840f07d510fe2288471087d49b6239840f07d149ae355837d103e20843c5526986a21ae2933c34f0d71499628186a1086217dc27c86ab0f86498e415881c84e707c413952618cbe19fc2b0925f901a1f8641087e0a4bb194c92dc60b0d7149663508503086213fa616c5971859495e245849301b1495635d833d24a713ac34b4177822205da928c65f0b96133c341524f8cbe19ac340524d895212ac01c46158c261854062524b8bfe0b4c31a52498d460bbc1ab8346985b07c41234c2b8a021a8428884a309f12ef65de84cb099a30b25decc2b099e31025ddcbbd1776133c5e84bbd899613345de5247845a097233ec65f0cf9) (ReplayFast.packedGroup 6 0xbfc96a53799b22367c2be92a51b39498e32386ab24c62012971ce4d16a2399a3efc5610c8e4b8c3ef53778c2233529bac0ed26e7014c05553718e7e4dbe40d874ca66f4cdc3a0536d80c64d4a9b5c1a90306031404f93698dee206437653678116012405553658d624d8e0a0819ea5b71ac4024804b03451cf623892da8e0311a42368e4a8dab1e8406286d50e011b4e39e87450d8a1b4c370879f26554d86366935f8df603129aec0c50dee1bec36286cd0dc21e6c995d32b00f14d6e404879aa6b30a5c13b535780c601946f2535583be09ea9a9c1e504694b6e04592daa6a31ac435686550c920cd41cd836ea69f384c9a6c39f269713041f25349966200cc13d534788d211b49a2ce15254a384a9a1c5e9073e13d421e4e0f810e0a0407080088d934a94727400b80164c5496e85b70d92383c6fc53418e2204c2997c0f701fa4bbc6ca4e0f8b6e002c36486b10d5a021c707839b06de0dc417f832b034e071c0df932ea67703f4367532d80ea000c0985325809a4a0a707c5b700161b2470752c9812211c406c46c9a62a4b7403586b106360dd411f80cf01ae069c0e381bf006e077c0f481a1088e4b243648db11b2e35046e58df71c3e38540c184f5050626ca364c061114a4c9499686c904fe0a0469d532d857636e46a48d9f1cb2039c0c1846f25ed4c9635881a11a7e37146ca8daf1bfe381c142818309ea26ca964c1c3019e4b749928d76801701ac00581e9259216dc35886ad265a069c0e381c3037e0e6c1b782ff26754cfe99c80c48d9f1b3c062533d90121c4299dc08b264e2294707932f857635ec6d98d9900c203f40738131265e4ce6388933790121bea367c6cf0df94cb635886ad115d1d863698760a657001c1ef400985760b64968875b0012018403286c51aee35fc3a592a504da4ca62f48d80914b02140438d948417014c10d400b8d621ab4005932c823f2064386400b80161ac4357808b264e0aac03585b70196069c0e381c3037e229404382c1266e4ca411f831b2656012403f80af0156067c08f83b50071081e1048aea8407080c105820715c94cde6e58d731b1e36ac6eb80e708de4bdc045817f030202ac0288d56a65316dc0459327001622941608087037e070c0e381a701961ac435782ab265236c46cb8d791c3e11bc99a8d19009202bc70c84531c2a17a427a8abca5ef018497b533580c20104071933380ea4b1e06292c70dc14ca62db808b264e002c45281e3037e070c0e381a701ae1ac435782ab00d609fc9649328a663130409b532f9af638dc030846f01894ca60458d7b1c66018436492db1c594c0603592c9863608fa452c06b047e0c6c6fc400b8d621abc0459327055616dc0108033006e4bbc452932f0196035c0d381c7015e02ac223819f089205fc00581c32591002e01992ef03be1ac435793270556021c160932900c2002c9988d971c3e385407e846f09ea17a421d930102d91c7e3fb871ea663095413f86c91c5a053469046c98582021c23485e9167209b43a686c90df203140738d8d09ea36fa005cdcb1b1e36ac6eb8dd301fa039c005532f8d621ab4996c37106ea0c6c1cd532b9c1e095468d53298d621abc99382ab264a0dd418d832b1af54c9601992ef006e035c0e381c3088e35e46b98d6f1b02361c13f85e909ea2ce2964d2c91aed229635886af01164c9c15585b7114a0c6c52e8ad31bf24c161328a88914b00cc977803700421ac4357808b264e0aac1b78a4d06ea0ddc05780ab01ae069c0e381c3089205fc22393051af235dc6b88d871ae635bc6c082bb010e039c23784f504fe2294968530580c24b2498282c1010e38546e98db91cb209fc073846f25a14c162f48ad2a59336bc6fb8d951c0e37fc07382bb010a03f4005c46f09ea002a2dbc6b10d5e16dc982808b25924b5c99282ab264f07c413d5325a5ae4c3471d532386ee0752986c38725c30c6c1b752d7a5923764982930d1bea4b5c125824d1a5a39dc0339279809249e296bd2e125ae370298fc2ff06ee4a7a970d2c91bb237d40f08063260a022c98685b7263e389c1488e0b010e0af499192e106ea0dc417f838704661d0440492f10df6036423180c4a5c316dc98282911c160af40438063038e39d459d80c50df61b343a092d505fe4b82991d3051b82038c6968e6d009249ca970d2e106dd1b3e367871302614c7e9648dd91bea0784982808b0b6e09f435886af05920aac13d803325de36a4042931f262e039c6e0531fa60a022c13d8029261a118c59d80d9038e39d298bc2b700c6031496886fb06ee1b341b7874105fe08ca964d3050b6e09f414b829d1c16389c04382b5262e069c0e381c3037e39d46c58da91b822cec03080e7018a1bec3668741259237d498f92d125aa4c861bb82ff06dd4c7e073824f1a5a38ec98f92f4a5bf4b7c39e531f829a37040c08d6ca59301ac0f492c9047d4c760d88130a53f0b6494f8232a637206439e5317a60a16dc14e86b10d5a0dd41b8833907354c1698280cf26354c166a78dc101be020c35893171c164c1498d80d3038e070c0df8e751b1636a40d0818301fa018459d92d725ea031415e8df5047e0bfc098870f0d921c6c0b5826714814c6e2db931b26294c162db9315260a4c6e9708370a60b353c2db8dc100664bbc6d48183262e382c35886af056207a46fa82bd00c6)) (q (ReplayFast.packedGroup 6 0xa74170540d81964b4c6a8808d003e05cca048a41031634d414e80aaa7f74b4c0ec808d0d5a1ac494e93e306aa0e5c4c3817916620694019801f01d608fc6ba822d19de4feca04cd73173a092c104824d1a1633ac6c485cf00fd076635686b1253a4f8c1aa8397072a261c183830b03b22cc4019823f0d6202340bc81a519aa194434e86af19ea0cfc5ce93fb19e2370c100820916aa33ac054856f1956169c28185fd276319fc4c2c6ab101a208440f41d9860e02344c386b103b20694520817b006608fc6ac818b1a7907660e080d701960c1c969808d0d5a1ac494e93e306aa0e5c4c381d902f600cc00f823f015602b414e8dc3173a08241e48cea83b30c1c4c289890d624a749f186ad06aa0e540d6817f281235649d88df101f2054c68a80e303aa0764397933d0265502618382ef0d5a1ac494e93e306aa0e5c1648395130e194435782450db22e74331940916aa080417b8769067e33c4400874904ba169c2e0856f19d5502633189870db20c1c17782c90152502467582090b7a0bdc12e8769281720043a454098ca21abc2b785cf0b1e12646608e6709823932a03c5150dae30944c38ad30d622fc41b08cd5131626246c692d31ae20c1c6d68245264e1b6411f85711b5e36ac019803703be2e74100817b02fa2d5413681a501ae02a43a684470c4a32ac40d8db91b8210a43fac7f50c394be600f804919e706940bd451599e60234082812702f507661b08cd50a22145497c81d8a7631ab429f8d751b5a37c46f784b70a5632da679c6d706aa4a749f194051a1e500c6b78115130e366419f8bf119e6309436b8ad305de0c2c1838b9d19e2364417c86d90eda363c3ca82592761501635886ad029a0e52a01c6b10d5a050c1ca540189be12ca9ffc6251b151b5e36b8c24a7ef1ac406593f705b94ff61c3836e8daf1b5c5f853fb811a05f40bc86b10066007c08293f704354fe629584b70a1e14fc65b53f7853a06929fac0091bbd1f1641087c4a7e717342b746d785de2b4c34e93f319e2197c33586d717394fce1778b9d0cc62b4c34e83490eea20ac3b193f31c524f4c6cc53f38ca21abc3298b9d05ee0be40fe8209022a33ac2b7869109654fc616b837ca7df0ce4199480f9022203a9f6c6ff01894fae6cd92d31af94fa69698d98a7cf198c17582f8a7cb111c71f53db84f637ea94ec37727b630923a5c74b253a0b629f1d3db17ed4f8603192d504664d546ca53df9b22366c32a86491ade0cdc18393db17594f761c38d98a7b72fc41ab8c5e8f130df43c487748c3f4d4c2b8861ea7b30bac17b53d79c7e11a472453d5811a09da9e9c1bf06e94b4e0de92d2a70f02349c353d1811a00f401f8d451ac24e1e082819702f538e623b862485ab0b5452e48af9b2a17a46cf42d585920b5400593871bc2092412782511b9a346c71c88af1167032c45948afa64a38ca16ad38705921ac435682d5115d49d693a8d0ea79f120c31242d5a70e4b7416486b10d5a035c0d381bf0386071c31488a507364d442cb836f05fe2c4c7158e3714ba11ac16582d51af6366426080fd27294f3623b80d8a6630ad415b8ddaa65f01847038dfd265e06e4998539788d6119c9cb53cb83860c741ba53c584aa370a977c10525dd4e1e1649387278a00229e4c1e904352d3606580cf16994f1e9e393c91a66060469b53c98316060c6a953c79aaa36340c38d38a76f054c9db528f8cc64a3a9e2d3bf2787035c31253c188c618929dfc37506720dc29decdb903563602947c2eb251d4e169c28d6f035235c29ddc1a71b5e06a40d58d9525a635da9dcc1530ca64ede0a684b2a76b04c407e80f91aa54ece13680c526061d329cfc8190e954e1e52e8b05049209449cf8af506de0bbc19f8b5715d6197c3359386a763205c33f539f86720b5c5895383a73e4e0c69f53af88a600f403a53ad9bfe4a946fe531783ca4c5c9828ad2a757023c13b827b04fa077c98b53a98886114c22493a7807a027a9d2c8090e814e8e0988d76a74309241278d12a73f0a141408dc4a7371cbc9c0c8090dc91b36031824f270100262db82bb00164e6421186c50012070c969831d1b220dbc6d683770352051c0a18d151ab2017c0c092fa8013002c36284231aea00240d58dac8d8b020404280871b22376c0df93488847039c6d640098012002c6ba80610b6e4e6415d80c50dee1bec36286cd0e561c442118ddb1b5a4e34030813102660bfc1b7837703b6149c28d8df1098214446f28cd5254a383e2f48de688474e34030808f04ee09ec98a8021005207ac6e1825504ae34546f980e900fe108c2088def1bca12e40994009801635d42db9399057600246ed808f04ee09ec98a8021005200cc0f58dad25de370c0d58d91010a4cd468a862d01d201fc6f684211be500260058d75271a01842db93990576021c1308dad01ce06ac06286f70d8a1cac9cd82ff06de29341bb8e0f001234f413e827f0116370c02980ab273b05fc0ea539b80c2021c0d586cf273311a423693979bce4a946f2539580c2031499c8136a71b03dc07e938ca72713042928df0a51f0bdc9478348a72320ac3ba538f8aea15f4728538da5de3642229c091254a110c6a384531c994e2e07380e51a214e26331938785ee4aec33f5385835606c46c6538384fe34ea9c0c03f00e94dfe6f3857d1c954df640d86eea6f7) (q (ReplayFast.packedGroup 6 0x519c161947128f237146eb944d04f634ec0ef808328b551e60e094371c0e50dc0d380d701960b84312829d1c1634fc2378083018a0d9c37e87f70f0551de6d794371b5551d606580e301ba36aca078d38a8e30b0c05e81610e9207040d380d700be517c3fb878306cd4d2e0d380cf00be4d2aa33c0bd02c21d240e081bf034e035c067805f1b6a373c07194371bf6517c3fb87130e624d2e09881d501ee519a05ec1610e9207040df81a701ae033c02f9471060e02f46da8e45049e092c115822d01c638446e794371bf6021c3128e4908de17a40628e3f0df64a9422388091c7a0e743cd934aa8e305843a481bf25a6017c35886ad1ae235f407182c328e20e5c9fb824f06f2246ca39d2d31ae206fc6be83790382361ca3481a725a209f49ea8d7704ca2fe2a38d2d3264634d401e81c11b0e51a40df8d7d058635c407181a700be51b406286f910361b1c37b88190e561b8437681610e92032c0678075045251bc0bd817f03aa02741bb827d05b951be9698d7101ae033c01a80f7020a111c00c8d511b0210bc0c5809ea6474b4c0e08d8728d206fc6be82c31ae2038c0d3805f28da031437b88190e561b849c38d51007e01d41258d7326462622a36c087010635dca35d44d1a6951a6233846b1b024a946bf40bd837e033c02f830727a236d407180750dc21b8c40c881b0dee1c343779463017a0adc15e8e111bf64f54a26827b04fa3514019809d28cf05fc0bd5463837e36d407181c11c8a069c02f94631ac203e409984c11c7a4a9471f808928cb119c0625463837e36d407181c11c8a069c06b80cf00be4e1c0828d4502f6020c0bf80c508ce11ac9d48e3ea7ef38441838d78a64705fc96981a71ae635c499193f6a8c3069c06586b10d5e0ac46d5932305b9517e15e81e5010e1bf43a180c5047615c430c8629167639d2a2ec0fd0362021c1a2830702d650b499e871ca61f4a745fb53038032031498186c68ea71f443a94dcb9b964c3c6fb545b86ce1e043c288090fa21d0437f823b018a15c423786271675515ea2b8da8a86f07aca1b5459888e374aa2bc3451c1551562238e14a8a707ac15747a18f0e1e82a28c0eb289a376c15f8de3289f0e1c172544d81160a4413b544b88c64e64a24c6251be94da69b480c4a88f07ac10d54458df20312a21c0e31b59510607d80f91b224b4c6ba53b5a76a04c404680f702f550fe0d392f3270950f66fb83451c2150ee0479326a87305fc0c189891a8550de047828d04f150d69cd81d4a60307a498053c980ae4f22a19c34502d550c602f80dd2861355e01e803f1aae34cc4c48d5ca863027403b942fa7021bc2a16c0fd026150ae1a2826aa8531404251851109f550862888cdaa83b06fc1b84cf38c4a389a3c4c08704d505e604686b105ba032c07581790eeb2cc408281a48ecf0234358801f00ae014c679474983b24dcc03792ef067a0ce49698ad3184a317c5ce8cf10cc60bac3a4876705f20bdc08a825504b2055c1c084c70f261a0c3ca88168ecf1d2434e8ad303b24dcc03792ef184a0ce462f8b9d067a33c4175866325a61ac4357876d0ec61d9c3ca882b1022205c3ba878d06960e0413082c904b60b3c3418b55098e0abc9c381568e931a7456981d926e601bc9778c250672317c5ce833d19e21e2496986550c92507419b822705d6198c1bc942105ee1da4400874904ba172c2e08c83078633aaa10c69d15a607649b9806f25de309419c8b9d067a33c496982eb0d621abc0fe825904022d54a10882b0eea0d2c130942785565096158942381d60b92a10c6630ec6202c17c8683283f045426381568f130bac947834904aa1e22a0ec1bf277d4bbe96986550c9205549778332a83718946e0541988b6399a3bbc8210eed505e38688190e060472a08c05f01c606ac0ea813127f74cf439753ef81960b929b9d3731aa64fbca088d0ea7df2b4c0ec93731aa64fbc6c68d9704b6093c6cc8da71b220ce40a88143063635bc6cd93fb06f23112a08c14d1b31122e356851b0a4a122c2a153f98d5a4fe29f7d41127ba50440ec86550c924fbca0893732806354aa0ac06d08e6504e1d283e8a8230b940798da0a81b363ca03c0eb053a0b729fdc06b1b461ab425b84b91b4a367428d847f0b1e150c9efc40d07dd4dce6cc81d91b1a4dcc0d69385063a366a9b9d3731b2e1ac408a819f1b32076419c8a41278e26246c780eb01160bfca038d9b27be0c846b7932705ba01849da8d95114a09f438982bf03c61fdc9fd53df83b2366419c8ad31b224f7c1259409828e343aa03d3731b2e1ac408a819f1b32076419c8a41278e26246c780eb05fe0c6c18e8d911ade0b7403181e1276a09f414887131b2a22943fb82bd27f71d441365373822a194c2598d8d03b2366419c8ad302a6343c1278d910636366c1bc8c5e9313022c075829d26e51456407878c83b314540ec8cd50ca612cc26f8cdf0a3633042888da48daf149c28d41d995a61b5c6128515280e07645f847f58ea600643e886d083b34b4c046898706c226240ec93fb01ae07046c394091aea091499386d9047e15c46bb8d73006e077c5ce8201088e09b46c0874d08ce189440d87f51b15502696981d927f6032c04686ad0d624a749f18355072e261c1168cef281a05ec0d294111ae6502412580491a15504635686b1253a4f8c1aa8397281f) (ReplayFast.packedGroup 6 0x396ca2181d528221cc4a2087f71ab21bcc9c3809d1a7903fe06b943b06ba098c3cb80fe84c7021c04180891a7e37fc39e8e0281ff50ec12388d7037e069c02f82631bf636bc07186ef018a1bec07f880900064d02377d43b01ae0b1c3128e0a81ff235ca1d8daf01c606fc6fd835d048e069c06580cf00be1bdc37d881910121bb4395871102624d2c07b837706f205ec6fb817f05ba03fc13e809c84c71bbc12388d7037e069c02f826300064f4409882bf267d098e377835d048e235c0df81a701ae034c067805f04c605ec019803501ee111c09887130fee1bf43ce80c5057e0b041208e3f1c9215c42cb934d1c791bbe06e876684c701bc1319475037e098ca30817f06ba091c0b08749034e017c06286fd01fe1fdc3778783050209941b48e10a8c30afc15a8e1084c705fc1ae81bf034e035c02f82630ece03fc06282bf058250c63128e4881ff091c46b81bf25a6069c02f86550c921bdc37d86fd103220243fb86e10e561c4403a8077026203e407f943128ce075c5f08333067a2e3c66b866305f24aec92854319a724e1c6aa476782c21d2406b80e31b7634e439e947f1b71098e0bf943b02c21d240d3805f01260374377827d04c60a0c06286f710321caca3081e90ece086a377c0dd06ba091c46b81bf034e035c069805f013a50c437886ef07e6202440d87110df204d406284c1057e0b0471e8e490b2e0fba1aed43b048e235c0e081bf034e032c067805f1c8a36fc70380e3010e0afc1ae80c50dee1bec40c88090dda1cac388934b02620ddc1bc80f7000603e470f817b1ad60b740bf938704fa02746a6435d8382035ca318e59254a393c23686251ce9091e46b80bd038206fc0d380d7019e0bfc1238df11c8a36fca1d8e07010e0afc58d8dd706ba4cd4a319481a8de3962a31c0d708ca11a47278e751ce7165c314435d848e070417f80bd1be22c6c6eb943b1c0e05843a480d701a6033c12c823f1ce600dc9aa84471cea17a472c4247817a06fc0d380d7019e017c12394431bc636b49cb8e5b2656376c9ea827b04fa00cc01b81eb02f6111c6e1817f1bce02241ae881b0dde027469e944d1bbe0de415c825525a10d7637c872d018a0d740ea532b817a05843a480d728e6379c2f494489cb700f401f8d3d270e3562123c0d7048e1e5e23786251675091ea1d88d7037e017c12387970f361e7440c88090fee1bb437086fb0e264cac0208e5b1b6a37eca3180e3058201d4724825926aa391a72dd32b0082091c3cd88090df61e5c40c86e12876069c02f94811b5e038c03a82591cb638240449355018a520e1638e0aa9034cac123879b10121bec0b08749034e035c02f8087057e03140718e5b28ff17a4a0d532b848e1e6c40486fb05fe06fc0d3805f163651b46e78dab010e0afc07180c4848f0bfc069824726561b64a3cc0d7019e51bc6e9546da8762c6c6e2532b848e396ea1d82ff11ae06fc0d380d701a6033c02f823f048a00cc01b817b088e05fc6dc8e3f1bfe038c04382bf018a4cd437b82591032396c395858f03aa392c1ab84c11819091ea1d82ff11ae05843a481bf034e034c02f8089048e17a46fd8daf058e2c6c6e2933504b2091470485710b1e4d346fe4b1b81a61b62123c2ff11ae034c02f932b28da091c2b8934d1636165c36c8dd096370bfc0698b1a848f035c06982470c5207a46ec546d811250ec46b81bf034e035ca3c8629011250ec02f8571269a165c71e8db728da37f2a3cce491b82382ca36c2bf26694cae069805f047e09140f48571269a39447298dd90b1e096473b4e518b2e4d546e882591ca1235e05e81610e9207040df92d3034e017c6ba8d711afa361ca1d80e328d235dc04382bf018a1bdc37d881910121b843cd946d05fe51cc6c085e91b16235c995547381ae033ca37c3a7088d4cae06b805f0c52165c9aa85711afe36241fc932aa8db4b4c0e08d8728d206fc6be80bd1aea50ec6bb82bf1ae2038c0d3805f010e031437e87f70f0651b46bc837906cd51b696981c11b0e51a40df8d7d017a35d4a1d8d77057e35c407181a700be021c06286fd0fee1e0ca2fc1a701960d9ca2dc37705c94d5606b93238b1618a246bd2d3017a35d4a1d8d7702c21d2406b80d3019e1b6411f82451ae600dc12c84471b1236042c585e91b1502f60b08749038206fc96981a7019e017c32a8649044e0cdc05e945b1ae235f46c380e3058651a446b946d2646031469a86f70df21bec01e88191036202437686c70e824d541258d73286e35dc0f2946f02f605fc04e8265175d4d5606792d504664d546bb48d7a5a606fca2d8d7d058635c407180bd0caa1924113833702c21d2402f86b10d5a0e5c6bc824f06f2235ca39545b80de516ca2f947581c64e2c6d8545fa8b602f496981bf0caa1924113833702c21d240e081a701ae017ca3c824f0496387c6d88dcb28ea517aa3cc0bd034e51e416192e6a8fb033c96a823326aa36ba973c05f265a1f443a2823300260014973532d80be1ba438a932ca8f711bc59d545ba8b602f496981bf0caa1924113833714f94cde99b8238a8f302f496981bf0caa192411383370382017c9e88db51c8a038c03a86e728eb1fdca338be0a8e336e49528db6a8cf1cc438981a7019e017c098813501ee14440bd817f03ad516e06582e5049651d405e81c1034e035c067805f06ee)))) (q (q (ReplayFast.packedGroup 6 0x93c6cb8e1f030214ac6ae81511c351bce0d380e303aa05fc0ed875d0d5a0d6417f836f0d620d741cd81c7017a032c067805f1b4603f40c181330de635346eb8053283202b26d1cda50a561bcc6d1813301f205446a9475d86ba038c05e81a7019e017c1258d430dc21b9440c88090e1a1cbc3ae81db03aa4bd46cb82b705b209f413f82771b294bd60bf81c7034e03f40c0818302661bcc70f8d4d1ad60adc16c8bdf84fa2d32379c51115810d761ac82ff038e038c05e81a701ae034c02f93fd1b3238dc04280fd06ba373402081e11a861b8440c86c30e1a0064099839d098212dc7158e351c66102c1f4435d817a366404280e3034e035c067805f286e50e46fc81d525ea0af439880c50fee119c23586f3275238b21acc0bd034e235c1ac8d971b320e1c1ae4359834e235c071805f010a03f4a1694110e1a1c4c0bf818310321fdc1ae86e10dfa1d0c6a18359070e2f7a6a1c05f0496010403a4bdf9a8626246e6436181fe038c05e81a700be0d849ed88d717be366c70880fd285a5044386817f030620649d38d450dc201dc4c480411b9d2f7e9ed81a706c2038c16192e70496235c09686550c920cdc07f80bd01ae19445ef87491b2e363ca1b8d950c4a36a445785e9254a4de42d28bee97bf069c07182c325ce092c06b805f0d621ab404280fd285a504438987110fee20241ae86fd0f020e5c06283630c4a0d140b386ef0c262f7a9edc361025a02f40e480ff01c6069c02f8d911bc603f4a16940f28221c4469e817f030220246ac8781169a51046ed82bf0ecf0d141b14361825a02f40e480ff01c6017c3b38d911bc6503c69e836102fe06046ac8b4d28824f6c05e8d911bc6376c1a286b10d5a0e5c5fc544184fa017ca2682971bbe370c15c825500820b6403a9413a7021d721b0d40f1a7a02f46c880ff01c6069c06781d50f2e1cc41b083450fee376c3af827b04ee51340f5827d1bbe370c12a82d8a81f02f46c8808501fe038c0d380cf030607543cb8731068a1fdc6ed86f304ee09f401e809ca7b702140d380d7289a26246ed8dc3057e0d140f18797030235645a6827d04d618943a68df510364e64a22479781fa02149a5816a8ecf02f407181a701ae034c02f86b10d5a0c1c6cd93d1010a03f43cb817f03421d9c0ea83970e5e1cc4a2688090fee37ec36586e50e221bf415e8133018a4f6c03b801907e60f5c1ce83e91c794f6e0658041281e373a3cbc30727b503fe1bb80ff05fe0dbc3cb83070ece4f6e72093a7017a04b40e4940d0a36149c9ed540d8196033c01d803d280e35129edc0bd1b36038c0d3805f00ee1b94404872f281a075a9e8c0cf03be07949ed53a787e6390405e8d9b01fa021409681c901c6069c06b80cb00be4f44099870d10321bb4395940d03ae149c24b844908b64e9c6a2540d8196033c0c081831ac23514028940788b602b29e8c0d701a6501c28d4767817a0bfc1b783071b3603f409681c901c6069c06b80d300be05fc9e881d70e5e202437287110ece04cc1f9851b1c82501e29b8e430972504c71e53d1817a0bfc1b7812d0dae07223b3c6b1017a06840bf82ff06de0c1c6cd812d0392143c071805f00ee01f4020824f0ece4fda9a5c71b10361cb49a0c6d703ad1e5e1bb80ff05fe0dbc05e86b11bc60d5c6f092af017a364406580cf0d5a27c40c0818303a2356469e8c1900a20544056845b0a8503fe1bb80e3017a069c065805f01fe0d746c88085285a1c3438988190fee1bb437086fd289603149a08dc3008201d412a8ddf1bc20b74a28827d0f2e34f29a0c0e30196033c02f934100ea00ec01e8d3d131202ac6ef829726614d0605e8d91010a0ddc07180cb0596377c4c482dd1a7a09f4995c03d0f2d0d7605e81a70196235c1ae82e51b2d0d760d388d706ba038c02f8085285a1c3438988190fee1b8437e874327de35041ac803d049601d246bc0e3049e0adc973479783060272377ce0b286e37621aec0e3034e032c02f835d010a50b4386871310321fdc37086fd0e861bbc127824b05ca0d660d380d71b96079415e80c504764d1c2b886291c4d03fe1bb80bd0d62068407f835d010a1ac405e81a100be069c1ae942d0e1a206437087130fee1d0c377824b049e1c44404871d01fa05fc1ac816d02d613d43b38dcb1c3e09840e3943c8ecf5134a038dd71b8a071ca2e8dce8ddf038c0d380d700be4b9c03a82b7057a0b1400280411b9608dca2685710c52382a1aec0e3017a069c1ae92e7056e0af46cb944d1b290d7605e824f04961bba1acc17f01c602f40d3805f06b21fdc3898731285a04d40eb8d9f0a4e4a9428d8d9d098236921acc0e30dce0d741ac46efa81a365a1aec7430d6202f40d080d7019e091c02080051ba61bbc127835c8ddf038c0d380d700be4b9c11b82c3058a15c471f862925ad0d6635880bd0342017c03a824f04960d646e9835da80e38521acc0d7019e091e22b844281ff1ac405e81a102fe038c09681a700be364404280fd285a1c4c38887f710121bf438e816b02da03fc6f3873d1bd903fe04281a70caa192427a8df1038e0cdc6f1929d06b210cc06240bd834e035c06786550c924b4c0df81c1017a235c12380ff066e510c6f18df11b5a396c9958ddb27aa09ec13e8033006e05ec223817f1bce02241ae837917c2377ca33944d0fee34f4379809c86bb) (q (ReplayFast.packedGroup 6 0x33c02f827b289a50dc01b81df1a6e363c041803d0496031411286f70ae215f440c8d9d06f71b841bd436188de18640d3805f010a031437b88190dc218541b08dad1a8651da1b0c46f0c32069c02f8085018a1854a3986fd0fee1f3c37b88190dc21bb405e80cf0eba33ec1b084f51bfe09dca26827d265635221b0c619034e035c06585170a4e14ac6d18dfd1c0a0d847014da3817a1ac4a269437034228b40c18d431a7533ee3588de71bb613d4a2681a11a7a060c516475d88de18640d3805f010a031430a94730dfa1fdc3e786f910361ea400481c30ca2192434e83d10b4a1d7467a8de31bce13d41cf843d182a146428b8cd30a9617741a184bf097614a4931475d88de069c02f8085018a1bec40487410dee206437680cf0afa1d6c13d8277289a50dc0ef827d046a092c9958d3a8eb737fc27a8cd28c2b11bc30c81a700be021406286fd0fee1e0c00481c301ae033ca3781a70eb6185471f475b8d3a0d1460a8369184a13d427984ef0bce177c6f38cff0ea30c24180926287470e8c6da46f58bd2304a30cc00903860c3405e80e301ca03746c68db51b7e37046d88d391b76513439e8daf074736e41a285e909ea304a004c30d001202f40d380cf00be35bc6ba8d87010a0e8ca3486191aee09ec01b81eb1ae6092c9e18d8b058a1bd411280e501ba51ac6bc46f581ae034c2b8857d07e235fa112c2250469186600480d727fe00241868d87017a35bca398d810c2b13d41aec5e919a90c3600480bd0caa19240e381c5066e35f46b78d75061a093c1258d791ae650dc6bb834506ba08b45d7435d801207146ba830d049e35e49e180bd1ade071c6be824b1ae650dc6bb8345074602141618d7101c6069c02f861506ba308a30acd8b0ca219241388c210e9a169440d92a50df2360423480c486bb19443248d8b0b4a17a49528d80861b00240e28d75038e35f46b886550c920cdc06b830d253a0d649ff83a3017a35bc04282c301c6069c06b805f06ba1d143e886ff0dd20314219846d275e36021aec2c304660d5c544430d801207146ba83a3017a35bc04281c71afa0b0c6b880e30caa192419b81a701ae017c1ae82350ae218543148d791b1615f46bf92a51b0211a406286f70df2206440d86ed0e9a0c346bb83450bd209c230ac3a3017a35bc0428d7d034e1ac435682c9072e4f8c9e18d8b0c321b421d1c0cf03be079413d8d7686bb017c00481c5038e35f405e8d6f1ae2038c04286550c920cdc0d380d70d621ab43a287d10dfe0d741cb93e30c2a4ffa1aec1c5001202f46b78d75038e35f416181a70e8a1f443a088090f021bd41868d77068a0d92186c0bd038a35bc0428d7101c6033c13b944d04fa4cac69a4009834e017c32a8649025a00241ae830d07460d541618307066e1d6c3ae8cfb01ba1d44a3e8d390e8251344048daf0f021d9a67dc1a7060e0b0c3ad875d010a035c02f947d0e8a1f4437f80c528361d7e234846d28e11d46183875b0eba0d5435886ad072e1d423aec2c3017a069c06793e10e8220243c083668eb702f46c6824b049e0c1c6d894770e430d145d743a380120e8c6da46f38bd237ea368c2c500be039406286fb10121d0411a861118bd0e8e00483a11b7e0d7405e8d8d07461d7c05e8d8d010a069c06b8db3070e36c4072941b1b6211bc9d593171b5d0e8e065824f1b66513c6d8430d801202f43ad83a1061a36321d0c1c71b690c361bb835d0012032c186824f0de50c36004875b1b7e0ddc1ae80d70ebe368c1868e4086f70fac1f98078861b1d74186830527a203f402f83a1046a1d143e8879f074638fc23384f506f50e8e06b80cf254a111c71e839d098211ac1f243a181ae034c2b886291c9215d42be8e4727be38f21bdccfb010a069c02f869d0dfe1b4439080c502da03940bf940d06f600643c583a10746201e41088070c8d1d769e881a700be4bb43ae8232a5db035c6d1c2c528611d7e1ae800901ae0dbc17f875f058a506a3afc05f034e51f43aec7450fa21c54a16475b86ee0d7400480bd1b1a1d4604283070586069c065805f285a1c4c3fb87430ea251f4127824b1b6251dc16e81e5068a1c3613e826a8de70b946d846c590121c44a164361881612721aec0091b590d665f080ff86ae3052004c0ff06c20d64004835d05fe4ff46f0435d801203fc1b08359038e37c49cb938d0d8a02f46c880e3034e035c02f942d28221c4c0c187f71a7a1bf4a2680c51bb60b04a24400986c203fc1ac812d01ae377c9a8862500110d660e380e3017a069c06b80cf00be0d641ae875d0de61cbc39888090fee1b2c37287110e821bf43af870d00ea093c11582291b2e387c04280fd018a0064233839d28a91c3607181a701ae017c0008003007a04cc386824f0456387c06284c108ce114c70a470d81c6035c069805f00fa0fcc3868dcb1c3e0af49a984c10ae20fbc709470d807a0014000803b01c6069c06b805f056e4ea4062823502fe185c31292ec8de70d741ac80e3034e017c0ea817f0de61c3438988190fee1b843ad86fd0e86368c03a803b0002001401e92f52753069c06b80cb019e0adc16c80c5046a09f430b80ab0c4a353a97ac0cb019e3504a038e189b47038c05e81a700be093c1158d97010a031470c93471c72389a379c1a701c607540ed86ad06b20bfc1b786b106ba0e6c0e380bd0de6) (ReplayFast.packedGroup 6 0x17c06286f910361d340b386c50df6202437e87f70f060d8c9ff850502ca05fc3889443289212f46dd8d01820202f4004943b114a4e5c0d3805f27864f6c06286fb10121c4437b88190e561a74a1681db05fe4a747368e031a02177c2f38302a75f146c9d7544b830251046a85449817a0024a1d88a5034e5104a21cd771a6a35cc5a6870d83c61c32a20c05f02654ffe0c18daf1b56078c141826aa75f4f0c9cb80bd001250ec45281a700be4f6c062810102ce05940bf86f910361d34363835501ae034c06786af03924ebc0c081831ad2040c02c93ff0776111c01c846103be2d3400c827d073e09ac6ff53ff81ae032c0678443015a352427a8d4ca75f0024a1d93c306aa035c0678dc11b5e36fca3783a286c70024a1d93db034e032c06981e906c5040605e8009287622949cb81a700be4f0c9ed80c50dfa1fdc3e786fb10121c4437c881b0f521c6c37b88190e561a749d794192882382c67b8dff073e36bc9f293ff27c2381c27a843d0a2e30540b685190bca17742948343020212fc93153ff801250ec0bf81811ab601449ff5441a7864ebca0c80bd001250ec4529397034e017c9ed80c50df2206c3a68345288609ac13e9440a8874f0c9d79419068a02f4004943b114a4e5c0d3805f27b6031437e87f70f061b1406580d303be50ec9ed8363847e0bfca2d8362a8831b14a18c0cb05c1506e1bb82dca8330024a1d80bd281f1d24a06c8af1b51501e2f4843ca7ff032c0679406a7c302f4004943b1b2a069c02f93e0a7cb0024a1d8daf017a36540d3805f0d6234fc0d0818327be381c9f0c1c51aee50b43cb835703a94f7e27a8a2ca7b70afca4153af81ae033c2288442a7530bfc11f5397a7860f44004943b017a069c236846b0e0236a470585b71cea39b439e8e49038a353c1a28dc11b16060c3cb538d874236fa679d30d1c6d2c6e9868d7a8d8b002405e81a701ae017c3628d97163638440e181c7001635e470f862926aa39cc07e85711c46384c1fc846b098204cc94b83e296371b1406b8b1b268e33ca9aec5e918494d4615f8345002a005c0b8843504e12c6e05e8009287622943628df7057e069c02f80c50dfa1fdc3c186fb10121c4405e86c51b2e0024a1d8df7068a069c06b80d3019e017c35886af1b624d4470f81c51af203f4098879705fe05fc0c081831aba350458d82ab16994d46a1d8df7057e0d1460a836909ea0bfc70a8447006e08fa362c0d70c4a1b1299dc25b07f24cae02f935c9c770d145fc46c58d8a370405e80090d8a002ca1d86191b6a035c0678e3b1b5e17a43af932b28de367a995c3450d8a02f4004943b114a069c02f80c50dfa1fdc3c1836905fe50ec35886af163636ac155827f16090c0e185830324c538ee9b98daf068a309262fd2a51cb11e0626093948da30024a1d8dfb017a229406b80cf00be01040f1801904da0e742f493e48d8b0024a1d80d7019e1ac435686af0c4a002c1cb861925ea1b141bc82d71c9237ec714862d1c8e1b4401b81e9088e0aac71f85e914b11b4600480bd1b3650ec45281a701a6017c120823f0b1e0bfc1908e3d1afa11b499d46c58012035c312800b0d5a1ac41cb92f52876186405e86af0da2317c6d48e0b0eba0aac0f48009287602f4a2b8da9034e034c02f823f1c760bfc19083631b161b143c04c5f817a0024a1d88a5034e035c06980cf00be317c9688255265608fca3693e3006e07a42f49458a65702f4004943b114a069c02f8c5f018a1bf43fb878305fe0d9a368c0bd001250ec45281a700be366c7248c5f018a1b449684c5f8c26317a97ac2d105a62a62368c2550df6373c3688809163635f438882ff28591c063808e5308ca3972976ce45038a35f259dc6f701892bde39e8e3e8ebb0de41a28af68da3373c714832116351866a3082b91bf5002606b862500110c364528d9503ca0892004c00903860c341b0c361058a0b1c6f143619bea0b0c724430d8c3200240e1830d017a069c067805f06c237d46d48dc11c9239d459d8085018a1bdc40c86e10da2382c13d81eb1a863762368c0bd1b5202140d3805f1676031437c881b0e9a1c6c06b80cb019e0d140f2826b04fa2d3c0b5816f000613d472e844308924dac30acd4f0e7a39b21b0c6190012070c18680bd06c237c47228da50c2a381c1a286d108d211b4364c6c91cb11b4630a8e0703ca02f46d28085034e035c067805f018a1be440d874d04e217a4a404615817a369404281a701ae034c067805f04f600dc0ef81eb088e375c72c824b008211a411280c50ae215f437b8e4f10320dea1b0c6190012070c35886ad06c20e5c30a875d28e61b446d68de31bce33ec6ef4da386f2313a368cda30da2093c1258dca9b471ab435881c3072e033c0ef81e127a209ec6e58daf1bfe33ee1bc84f5189d1b4623781a700be021406286fb10121d0435686b103860e5c11282330afa0bfc6d18cfb0da236e427a83589b4715c406b80d3019e38f46fd827b006e0fc267dc6d106f233ec1ac46d1810a11bc62786d119f713d470a475d8d5a1ac400481c3072e11bc05e81a7019e36446cd8d8d1b2e3654127837904f6246c0ef86d08c2b1ab4358800903860d841cb846f017a069c04386151b22366c6c68d9703ca093c1bc86d086c311bc30c80bd01ae033c1b087491b221d74a3788ae8ebb02f40d380d701a6))) (q (ReplayFast.packedGroup 6 0x71c08080bd001250ec45281a71b6e4d2c2144d5fa87637f473985e2969b2d3415f82c11c7a39cc7244b4da87637ec6fe8e7327b526261378b1b038a071c08080bd001250ec45281a701ae017c06286f910361c6c3a68429254a39cc3af898902d6004c07e82712652362a4c4cb1b04de1d7c37b88190e56071c0d38345268236d23afc6fb10121c4437b88190e56071c004943b1bf64f846d744299afe37f471e80fd286509be13793c308521b963af8dc088530024a1d81010bc6030c0b2816702fe1b1405e88a501ae034c02f8181030610a423484531aca35247258989169a374c13e804103c609ac3a788090d961b9400c8077073a0fcc1f444298306059c5948d4f086610a47368d0588b6301a2f5c8090d95178e9d684691c1509be58d81c5038e0024a1d8d5f04de10e69ed945c84df2c6c0e381c51abe059c0bf81010d8a02f4004943b114a069c06580cf00be031437b86f90df6206440d88090dc21cac38d874d0f521c446e2870d254a178c6e083a11b724d442f4843904de112404d827d016234e22f1c1650a0a059c0bf81c5038e040436280bd001250ec45281a700be1a740c081831ca25104a1684a305fe146c29381db0bc617ac2ef85e70bd238fc67f83028bd702f4004943b114a017c138929d000a4e9c03b45e385fe1a746828e4916524a742f585e3060539466a88d351312510a386c17f1b6e06040c18d631a8e26245a6870d1ba1371605e8009287622940d3805f018a1bec40487110dee206439581010d8a034c6fd8dfd275a36bc6bb93e5131250b46e282ff266a0964122858f1c11357e0bf81010d8a02f4004943b114a069c06b86291ce636dc6bf8dfd1c7a060c15f8d471312394499a8dd09637040405e8009287622940d3805f06c635ac58d81c9268616dc16080c50dee1bec40c88090e561c446af92f71b0e4c846df52f79abe0024a1d810106c602f458d81c9268616dc1608d6b114a069c27a93af254a36e497b8d80a75f040405e8009287622940d38db725ee35fa6afc0bd001250ec45281011ad6069c02f8363163607249a185b70582031437c881b0e9a05fc0b393af1abe393a9d7c16702fe02f4004943b114a1b140808d6b034e017c1b18b1b03924d0c2db82c1018a1be440d874d09ea4ffc9528db90302060c6b28d4913124ebc5a653ff89ea035c6db8e4b272f060c22953438d8a002405e81c9261a040406b8e731c552c6e00481011ad650ec1b180bd114a069c02f81c30da20d1415f80c516361be440d871b0e9a05ac009826b04fa02f4004943b114a069c02f80c50dfa1fdc3c186c50196506c1b24d6b81ae1894a3d8e4f28c6317a58dc17f001250ec080836303861b4415f8345017a22940d3805f018a1be437e881b0fee1d343c193c31636393c73a8d5f9b7e4a940c081831cb235ac6a685e9169a09f41374b1b8da20afc1a284f516520d9458d8db7254a0e8a58dc6ad0302074460c853f029605146af46d19c7a391495284f51c7d0d8e9d684f51c0d0406080836282c717a471f410182c630540b193430202069c3688b1b038e0e843cb8d7c96374d0c9cb93c3017a0024a1d88a5034e017c58d945b01892c6ea2a86d1a6864f0c0b286d1038e516c9ff416382c64d0c0809397278602f4004943b114a069c02f945916360314a3381c928a216da58dd34302021b1405e8009287622940d386f910361c6c0b680fd163635f2a2cc163268604049cb93c3017a0024a1d88a5034e017ca2c80c528b6519e0e3945d9bf60b04724545b801250ec05e80d7019e07242db82c11c0e13d4a378dfea8b304040d386f710321caca2a93410741515637d88090e221bdc40c872b26861b1400480bd034e017c0e4930d1b665154990c1d5264250b2a2ad34301ae033c6c384f528de36029a1c101272e4f0c05e8009287622940d3805f025a070c9768dfb1c920b0406286f910361ea4a3993431c7d058e0b381630da2071c9e186d10b6e070c004943b27fe5146160944b9aee381ca24c4c119654ffe36881c30d8a00249869397017a50ec45281a700be031437d88090e2235eca2084c11c6d1b460bf8101272e4f0c36280bd001250ec45281a700be37ec7248db5058206040c180c51ac2351437c8989169a206c6e7827d0d8e1d34368410182020d8a9d7c27d017a0024a1d88a504d609bc0f18dd90bd251e21b1d3c301ae033ca37941882030404004943b1c060d8c05e8009287622949cb81a700be4f0c9ed80c50df2206c3a6871b0d8a032c1a2816b002609ac6abc27d05c112f6224844286c702f4004943b114a4e5c0d3805f27864f6c06286f910361d3438d80cb019e05fc25e8363278e34041a28171002609ac13e8055015534066d781811ab50d8e25e817f020202f4004943b114a4e5c0d3805f27864f6c06286fd0fee1e0c37c881b0e9a1c6c36280cb019e34041a2836302e24ffc009805904d609f40558d4a9a0304040048bdfa876380a25ec17f017a0024a1d88a5272e069c02f93c327b6031437e87f70f061be440d874d0d8a0b240b3836327fe12f400280411aae371469d8bdf04d512f608086ad275e149c2a081c5097a36ec2828165017a0024a1d88a5272e069c02f93c327b6031437d88090e220604a258d510946340225ec1010d5a4ebc2a081c50a4e0024a1d80bd114a4f0c9ed9397034e) (q (ReplayFast.packedGroup 6 0x4fd46f049079c7a379498b8e128feb0fa4a3d8085036a13cc2ef8cff0582017c06286fb10121d043af92a500121c3430a8e4c8e1b024438646158582002402f8ded1c8207942be837505fe08ea2efc3e90c921d7c95286510b4a13cc0da8085068a1fd42ef80dd0c29177e6fa82bf0c924a9432885a528f6017c06286fd0fee1e0c2ef470d88e203cc38684468bbf308c1b4822d151113ce00484f30bbe50ec1b18dfb06ea0dc417f832b06ee35dc6d780fd098250440b38c0c8bbf241c1f484f319fe1d7c00485df1a0a0d8415d82c506e2377c1c38de09a0b024413d8037088a1124223847104ee09f4a3d81b5010a017c06286f710321bb43a884571a9533fe2db8e48920f13cc3af92a507d251ec0da808500be382c6ed8dfb058a177c9b0871100120dd417f932f1aee4f2c6fc45e7969a1cf470c44f38ebe177c279843f17bd177e048800901b6039406e820b04f600a406c84711c3251346a544f387d20d541b086490ebe4a9432885a5012251ec0da808500be031437b88190dda13cc2ef827704f600dc223844508e2179c0b387f5984a18446114751807a02822f3c44904fa017c06286f710321bb432486510b4a028c6a580a91482184451e45df87d251ec04281b506aa0d8402f80c50dee206437686490ebe4a9432885a501220d8c6ed857d1846059c701820b08e200f425e809e89e702440428e0b04ee09ec13e803703d611146ec8449261601040508d4e89df13d46f38345184a179c2ef8cff09de13cc0da869d0dfa1fdc3c1875106d1079e06286fb10121d04112823903ce0c2431592628ebf1d7c1f484f51cba13bc279947b036a0214004805f25d637fc16092f70fea38fc1ba82ff2686031437c86fb0dfa206c40487f70e9a1c443a087831a0a4c823facdff068a242c48380d901e61fd297bc3e909ea39749758dff058251ec0da808500be4bdc062934381c636e297bc3e909ea39749758dff058206d4004805f0df620243888741268638fc1ba837105fe4bdc6828de6a6871bf43fb87831cba0b040da834506ca0ddc9a08e1506f236e29a0c0cd05c94ca672e86510c924ca2975c3e909ea3974a3d81b5010a4d04975837aa683039406e8e15289a352298bc24f262d4ca62d2937f18454c8616080091bce4c8471f837506e20bfc97b53219bce07941608cff036a021434e834504d609c41b485f90bce1d421bdc05f011e4c9c13d8de7005200dc0ef81eb058a374c062824b00821bdc11288190ae20dec9bf52f780be4b541278e2d070e3852975c0d107d213d472e947b036a021402f932704f6379c0f582c51ba60314125804125d61bda3a7d3810e9d37160728465267535ae1c38e369a0b0caca168796969f15c43104b4d81ca03746a040bd817a031257bc24f0449178e047827b0052178a3face151bfe0d5435886ad0d5e03b46dc83971a920abc3aec2810eb9178e35886af011e09dc13d80d903d6178a3afc4f51ca91c3601580d88d8b09fc16a43e987d238e473345e381da0aca214c09101b10fa671c84f51caa0406048847d28dd02f637d938100f1002606b80bd020203740048d371b421cf43129418874739d42608d8a82c739146be8e491c823514260873d02c632c2137ce451c82351427a8af68417381c69f8e0309ea1cf46ff40098202039407180091b62082c9868db28417040407180dd1a7236ec39e8db9001250ec6d793c31b8217a46da820b068a304c2168d048417040407180dd1a7236ec39e8db9001250ec6d793c31b8217a40728db1016e02f44528db507460d146df81c51ae203f41378dab03d20a74105426f80be01040f187f504e1040600480bd01ae04041378d9d254a39cca0c426f84de040405e8009287622940d380d700be0fa40e381c5169a4f0c3628429254a178c386871b10361be45a780c48e1b05b40b780fd068a35f22f1c0d7001204040e38b4d017a50ec45281a700be178c3af80c48d8b4f0c1f481c704de040406b817f1ad61b1438692a5169f357c9eb470d9b6e4e5c38046c582fe35ac9e180d7001204041f481c7169a071413786c5017a50ec45281a70196017c06286f70df2206440d86e10e361d343d48b4f0e1a4a946e280fd02e20d146da8e3f274e501c00380769b8b35f46c09351280d1c3671e83450e1935ae9e180d7001204041f481c7169a0714a1d85e31b890fa6004943b07d24f0c06b8101169a16dc16086c5261a37e21f4d3c300121b140808d6b04de02f4a1d88a5034e017c06292f7261a16dc9949321254a02f4004943b114a069c02f80c50df2206c3d486f710321b8413783e9280e38b21f4c0d701a6017c1ce800707d20fcc03b5329820238aa990c009287637e297bc6fd0fee1f3c37c881b0f521d3438d88a5034e035c06581c925ee05bc0b680151c0a0d1471e8e49254a501c71f4e058dfa1fdc3e786f910361ea46fe93ad1b5e381c21b84490a2e149c2958e031c0a102c24b52f7834e032c067817f16362d3c6af8e3d1b6a4a940c081831c7e35846a285e900a210ec22480ac9abf0d1460a4b4f9b8239245a7834504fa05c4009826a963736bc6808e070a2e0744a018c4e93130d149ae47979b0e13d46c046e59cea13d4594426f820200240d380d71636071c0e2826f169a26246af8429254a39cc9eb83451ca21e5c3724e519b1611a46c04429838a) (ReplayFast.packedGroup 6 0x2ca46af92a507a201b40d980850012510ca0d837b2759510e7338e07286703cc9fa541b80da0594004896301b2058435880f301d64bdc6dd81a12807060c9ef4b298366021402f80c50df2206c3d4874d0e36059473686ef165203cc1a281e526a210dc47f816f04d6112404d817f04fa02c46a74e6382ca194432485a526ee4e5c7314d0183660594042805f1a020d8406286f710321b84a018dd108e637b460a83451c0650dc6a18dd4a80706cc042805f018a1bf43fb87cf02ca194432483d10b4a500c6f88ded1bea506628c8cd3096a0f6c2b98def18ea10746f9540382ca4e5c0d9808500be0314731c1651abe1bba680c1b302ca0214004805f08fa11dc2408e551cce37b4726839f0586031437c86fb1036202438d879b169e4d341ef8d8307ee340473153ff90361ea29fac08f01b1110e0488442a6ef19443248e530b4a4ddc66953e58c22334a6e8c1651bca30541a28dfd286e37441258ac0a7c3378c9cb8cfea797376ca268d3ca75f33fc9d3c5a5272f15f466953619a8a51346fd4d0181aa19543248d01027e052c1984d0183660344042803301ee040c13d817102da0d1468053598c4a33fa0f3c0c5267204ca0b2c1e700120594292534b818a1bdc37d881910121b843cd8077000e0f729a1c16103524e146da832b06e94c86048844682cb079c6b5816503ce120c67f847f08ea19443248e41264238640058ded0b4a15f4997c24f15a14c86004816503ce11d47208371070e38ca6dbcdb928223602123c2bb058a377a0b2c1e700120594071824716a236da986c307261717a45d64d6b88ea11fc726424782ca038c06e8d39011603946d8930b068a036c0048d6b262e091c986531780d603626b5c1e708f635aa986c3d10ca2192431285a51b7237046d685e906110fa672a8e6d0bd20fa2985cdaf289a34e297bcd4b289a380a738ce0b289a353a6b5c16501ba03940f384750c56395470c8d4b289a262470143e987a2194432483e91bd905960f38009261205926acc09128dd351e1bc8bf6920f149423f84831ca505960f380090a4a0594483898903ce11d472a4cfd819a0b82483c1e700121cd6292862b88ea120c736416583ce0594004930882cb079c004862b1ad6079c0b28579a87639c21b2c0090a49059648382c70366079c0048e7102ca0d942bc8b511c9515e60f381b3010a1cd427b84f10af11cd60048b511bc915e6163805f018a023c004827704f609f40ef81eb16a21bec40487410dee206439a82c700be1a7467e8e131ba2093c0208213042208d411985fb05d215e21b2c2c7010a06cc02f80c50df620243a086f710321b841e883651bce4dfc70a824f046a001403a4365810a017c062839f06ca377c69dc08f0df2206c36386f710321b84042805f04f6077c0f58dc30082095400c807901f60fdc6ac84b11bdd0d96047805f001215f4292847504f638640ef8af682cb023c042805f018a079c0049437289a09dc13d827d03be05945a88e4b0df2206c36386f710321bb4042805f1ba2351c020836482cb021402f80c50df2206c36386f710321bb469d804125d6379c69e839f02c94bae02f857d0496089269dc6f910361b1c37b88190dda021402f8dd31a760e7c01e816582ca0272738c0091c06392623a8524920f079c3158009120e35ae5a88700920f382c04793271bea0d541b081b3010a002402f80c50dee206437086ef1c4e093c4838b511ca5241e004890707ee39c47368d0388ea33ce29b8520920f023c02f8079007a01046a793591bb11bbe37b88190dc2382c04793271bea350c37747f5860e4b9a3afc2b90586377a315c00906d115ee71c8e5486d3120c292426f9cea15ec160846d010a017c0f283690afa18ac11241e784de18540f3462b849e387a30ac43f1ccd079e13781e701c636fa2efc573184113ce6f88e750ca2192472783e98b4a0c262be8c2083cf0fa41378e751cb211a40f38e450612381c2f484f30af737c4679800a89e709bc1b48e1f049e2b4a1b4c0091ad60dc2184c0850012017c04793271be209ec1ba82c503be07ac17f8dd7049608cc3a287d10dfe0314180c1a91b7d079e1f4826f1cea079ca1d89891c0d079e1f4826f1cea11a404281b300be0b1c06286f910361d346f881e71c0e17a41a281e504e1079e1378df107d239d423480850366017c16380c50dfa1fdc3c184f109ee340c34e84f31c3e093c31581e706d2309418483010bca498a0f3c62b010a06cc163834303ce15e62bd857924c513ce04786f910361b1c37b88190dda09bc042805f289a09dc13d8d4d04fa077c01e83658ea20274216816582ca0062137c3e900121d7c27985df06ca1fd407180dd04de185400547f589e60fa43af85df06ca33fc160809128f606d4042805f018a1bdc40c86ed0fea002c7088e41120e09ba25ec28109791fd61f484f30ebe177c1b280090e1a39049868e3286cb06d4042834500d60244004836501b6038c06c84711b750d9615f826128f6017c06286fd0fee1e0c3fa8365087e386416b8a88920f0a0423884bd897a1d423fad47b00be031437e87f70f060da41b282ff06ee01ac35886af05ca03ac36c82b105bd177e3af80090bbe179e07180e50bce18563868dba8bbf13cc1f485df19fe0b043af92a528f606d4042805f018a1bec40487410fea241c21f86149a0b))))) (q (q (q (ReplayFast.packedGroup 6 0x3fca1d8619018a1be440d874d0e360dec2298e4108ee18a473985710b1638f499d8e4688a70594042834511fe05c40b7801301f605fc135827d050209fc71c8d691a9637543128057019a02aa1bdd43b1c0611dc3148e730ae2162c6fe933b1c1103fe30f835d010a017c1bd8361018a1bdc37c86fb1032206c40486e10e361d343a080ff0bc6114c7208e3d1bc6093c9a985710a3d114e0b2826128ba0d8430f8085068a304c0b8801304d60a042298c111c1e37d2608c61f010a05941a281710006017c12780748bc703fc1378009182237946ed8ded08e6178a608c35d02ca2cde1278ac081ff187c042805f06f60d8406286fb10121d041ae80ff166e0d146f18cff049e15f49a94b3782ca305207fc64906f619441e885a502ca4f840b2837b166e192432883d10b4a187c042805f06c2031437e87f70f9e0d7407f8df51bb630441b294191be130462388d3b073e379a07fc16504de0dec59b86490ca20f442d2800901fe178c9cb8e0a81ff05941bd8b370c9219441e885a50c3e021402f8361018a1be440d87a906ba034423a8471182209ec07f82769823382c30a857d0eb52cde324865107a216946f693971cd90dee1bd861f836606a46da437b966e0dec137946106ba0594042805f018a1be440d871b0e9a187c6f1834511fe05c40b7801302fe09ac13e828104fe34f49ba8dc28c3f1bec404874108ee017c127861e86f70d740b28ded06f6390259bce3906ba37b47018e410586023c13d8277036603fe0ef827d01fd0d7613781650012386499894691c4e2cdc709934508e6178c1ae8df6966f002c6ef8e270d62194432486af07a215f42d28cd118222aec1258dcb04c217a41328e15166e1cf4157533184de38649d38e1308e6059400493310bc637da9d3c26f28d20594a33943b274d51a61378e391c310dee127837a9a0b093c68240ff810a017c06286fb10121d040b2824f25a203fc119546787a2192432885a51bbe4e5c71353a7a87a30529a1ce1f098235e2998cd5f1c21091e1b0824725ad2a0e068827b04ee077c13e929e8deb4cc415e8dde86f70d14541426f82ca00241bd806b287609bc23193a70c4a1bd467f846928ce4d0a37ad47b02ca002437a944396a234029d3c46307a211949a1870d0c4a1c029a1cd591ca909be1bd800904de06cc9a1426f86f650ec0358165010a0584004805f0d6209bc9d3837106ea0ddc17f832b288618942db946b0582031437d88090e2251a4079870d01b2022c4ad81a10bd2210c6dc81831a9151ae0048e031b5e35dc07980fd01b2504404581831a7d510e042805f0dde514416080c50df62024388946908e6510aa34c05f285a360a9d3c26f06f650ec03581650012517431293a71abe51a29d3ce4119fe03cc38693a6a8d3380ca33c0f3165151763778d5f28ab39042398e3ca8a315e473684731ca51bbe70184731bf915e623b84811c9909be1bd943b02ca00242bc86ef0c4a16dca2a94490a4a09ba377c57906f600241ba832b05fe50ec0b2808500be1bbc2db9455289209bc23a847b1c0639541609450a8ab15e41bd800906ea0caca1d8165010a017c6c18d770e1a0b046c09451818a4eb49ff86f88ddf021423b945b1c06360c60a80fd098232c413393948af30deca1d8165010a002402f85790c4a10e406286f910361ea4a2e9451010a017c1bd943b0af2189421c86ee8af30deca1d808500be5154a2d8439018a1be440d87a928b60deca1d8165010a15e430a847508f618ac9d68e54a8b7120c23b8e66a8ab0deca1d8165010a002402f94550872031437c881b0f52516ca2ecdfb1c8233fc38693ad1c7d516e042805f0ddf03140b28d5f0dfa1fdc3e786f910361ea41bd943b02ca0214004869d0dde380c67b85190e1a305466a8517097e12ec6ff83430bca17741cf843728b3141c931545588ee39046af8e028deb393c7038e75254a0d1437a8e58a8a31be440d87a906f650ec00485250c2b05940428e751c0e18549d68e58a88750b46bf5439a7f6076a9d6c39f280d09be1378e069c5713040994579a87615e47034957836606d4722437b80120dec4ab84630c4a16dca3d846d08d24b8c386870116a239624abc37b00120dc41c392f102ca4eb44ab8ded01e61c3431280d91bce16dc047895b0bd2376a4abc37b02ca4eb431285b700120dc41c392f112ae38ac71992a501e638b406c808f12b617a46fc4957a75a0dec0048371070e4bc40b286510c920f4431285b70b4a15f4719895701e603629d6d3ad03520c04a0dc4751b754eb61bd800906e20e1c9d68e2b08e638ca9d7c00906e20e1c6d953ada75a0dec2db800906e20e1c6f0800906f60dd417f8371070e0ddc042805f058a15f406293370dee092c40c8db31b9a1caca1c81d4a75b00241bd8371070e11dc7195337a66e0312180c1b50601317e15e92d486f70dec72080f302ca002462f862519fe398c71e806d254a4e9e71f80d90de7023c379895a9cc733fc6f18d6b8ca219241e893a698bf0dec7208de302ca1944324847308ee4ebc71e437b82ca00241bd84630a4a317a680c701087e393262fd3c128f639d4236846918be4dda1bdc37b06ca0594328864908ea11fc241862b1ad64e9c6f6437b82ca0024680837b1bda03cc4af8b2992c603621bdc1b3010a017c680862506c203140b28e6307a2) (q (ReplayFast.packedGroup 6 0x206437084bd1bda35a43668e188e1b03fc23b8da0886b03fc3a48009086a1c346cd8cff011a05f401a88af0bd238fc22384711c8122be379870d886a00243868d05287618544574d058e1a03fc0048d051a6e024495284471b3a00d40be4d379a0a10d41b0870d0012185469b4db7811a00240be80f725a603fc3a4805f011211a42f48ddb1aee0c1c09887130fee1bf406280e31b5d34ee07f8165011a00240be80f725a6017c7058e7517be021ca3d87130fee1bf469d80c49a6f03fc3a4800900be36746d48d911b3e33440448469286e51345a88d8f1a6e05940f0824b01ba18441124d058e1a356421a870d001218546824da5811a00240be80f725a603fc0b28d8b074637d418393951a77038c6e04d058c9219441e885a501fe00246d08da91b223344079857d011e25f406c46158d621852668c0ff281d1c3621a80ff0e920024315816519a250ec9ed870d28a21bbc2f48d051c9611cc72a470d81aa10d4a1d88af25a60344004817d006603dc979817f0c56118c11f82ff1a761c3425e8e671b06380c2608087272934ee06680ff0e920b941bb8d011a7617a46db4d3b9b1650446e04d019aee50446d748af81fe1d240048da11b521c344574cd181fe18ac0b280d1086a1d24004836119a2514467b92d302fa00cc07b827b0dde17a46808d05a54a1c347264d01982212f42398e4a99ef36842398d9c8c57034407f8749001211d4315847b1b4239540be85e9006609ec7014cd18c9210d432883d10b4a03fc0048cd10e1a39b46d08ded1cce15f49698d83098232fa668c0ff02ca10d41b080d10e92002432a864919a24b4c0be8337006603dc13d8c1101c6200c6e085e91b71200e324865107a21694541880299a3118c06880ff0e9236a46c88d9f115e0224a1b944d04f6363c69b81df01ba4baa608c46301fe1d2402f8453010e031437d88090e222f7c2f48de7165236025efc05f1b162ca46fa445388c6034402f84531bb635dc0448307018a4ce49d14b4d836e362c6c08b378bd235da594c30702612a0e705857d1bb5200e6ed8d770af30c1c5f744359c72390431284351c7203fc2bc8da128b64b4ca248d828af303fc24181650902118c06a80d11c7212f4004805f0af2367404382bf25a605f40628d7f01ee1bec40487110262200c1838de48e8b0b0c6ed44359c7210d47204615811a4bcc0be8027020a1d1406c44359c7212f421a8624897b038c6dd443581fe120c0b2848108c6035406884bd057e021c71c800900be031437d88090e2210d44018da128b64b4c0be86151b05200e07f800900be3674969817d1afe00cc07b8781a75204c230ac0f71c5510d625e8087057e03fc241816508c6017c06286f910361b1c240847d01a238e421a86151ca910d604380ff0e92002402f8d9d1bca392c0be81e5086a03dc0828019007e358a25ece3917be12f23a2c0eb03491bfe98386e08de703fc0048d9b1bf6187e0469348897b189430f80ff01a211f42418481097a15e422981650586185230fc0dd25ed1856044846301fe017c06286fb10121e6c6d0945b169e4b4c9a68d828af303fc0048d9d269237f225ec0ff001236449a48dda88a703fc0048d9f269237fa0b2c1b70376361c9698da481ff03fc07180e51b62059407f80e3275d059607f816501c636d21a1cde319fe194432485a51c7a15f4668426f90061e543c9838082cb114c0b280ff01ca037413784bd0af22d346fb808b264e377ca338e13158203fc072816500e6094c1a18c748af303fc06e80e326c215e4a1d8dae8af303fc06e93cb04de39c4004816501b615e46b5937700da2ca22bcc16501fe039406e826f097a194432484730b4a4e5c6e844bd9c3239046af92f684df38e41374343881a388a137c0ff01ba039470c8e4108a64bda07fc16504de03fc25e83430b6e002c1ae8b37273112f60b284bd1abe15e22f1c37917e915e607f834327ae33fc952846d1a0114662928e44897f0d6462744bd81fe09bc0b28009068651ec1ae84bb08da11a4a2186c889771ac43568cff1c16023c9938df5072e37041278379151d0d769a38e2686874f0407fc26f02ca0d7407f834300163414560437b80be093c541434381fe00241ba835d06860ad41bd8e3905fe02146f6832b0c4a360c2bc945b01fa06c43c0437b86ba0d0c15a800901fe0dd417f808500be093c96a87450fa21bfc06281b528b618921a1c35d01fe38e4004837505fe0dc41bb805f1c06023c99392dd04f637b413e81df049e0adc94f40ff86ba09bc0b2808500be187c07f943b0c32031437c881b0e361d343d4837b068612ec6af8e4119fe38f49528e3f0de617a4a03843b002a005c224816d04da05fc13e82811a8a03b405844bb86860dec30f808500be0d7413780ff2876186406286f910361ea437b88190dda059425d8e4119fe4eb471f80910e7a11c425e8d4489770d0c229c1651abd0d0e1bd835d01fe50ec0b28e0b1c0637e41a1945d1bfa114c3168e0888a701ac206858f07dd0d0e1a180ff287637ec137816500121ac4356845306b20e5c6274453a8760c84292944a868703fca1d8cf71c0637ec1bd8e0b0c3e021402f835d04de186406286fd0fee1f3c37c881b0f52059434e847508e218546ff8519073e10dc25f84bb182a335428b85f706861794a2c437b8c3e021402f835d04de) (ReplayFast.packedGroup 6 0x2440048263061a05f401a844708c611f412383a2861b0d6413192a5007603fc02f86510c9236446ce8d97049e0adc08085b70b4a11b42be830d110e4eaa1acc03b06b214660048375063650ec25e800900760dd403792ee897b03fc66884bb9c7236821aec08d001205f407b803325e605fc01d837506560bfc1b88377287601ac02f86151a020334231808725fa03141ae8d70886b0dd418d80ff1b310d6601d86550c920d6421a92d30e1a114ea0e93d3070e0cd221ac0e301fe36321acc03b00121954324835906e20dd41bb82ff086a023496992f302fa0cd40bf803301ee0e1c13d86f51a0110d601d800906e203fc6c882b727ba365a1acc359007603fc3a484350c2616da21ad3c106b30d641d1c08d001205f407b803325e605fc969803b00be0dc41ba827b06ee0bfc6808087018a1bdc37d881910121cac38881d5026235c21acc26300760d5407f8d971b3e36441ac846308d24d621acc24f01fe367c044803b0012017c06293ab0df63654404874126f60dd2131c03b01fe002432a864906e20dd41c393e9066900ee07f800900be10d401d8d9b27d60234969817d0e1a00cc01a80f704c638fc95284471c7a118c23e847108f61bcc13d84391c8a021c0dc84bb0189098e07f803b27d6366c046800902fa03dc0138033086a1c343a4808904c6378ca1d8dfb0c3217a467f835906ca06e49e78e4486cb017c1ae80c486b3118c2328e731c79098e07f803b27d6098c0d58db484c710d401d8e1101fe366c046800902fa04146b0870d0d9a1b8440c86f7056e022402f80c508c6119c28c403b886a03fc004803b06ca50ec30c83a3254a024407f800904c636740be8035088e11c472642638122002402f845306b205f4386803501ee111c231847108f612ec13180c48977017c37d88090e22360c7158e6688a74b4c1ac4365807603fc004836507474c240b24365886a1d7c01d92a5084e03fc1b293451b3a379407292d3049e35421b2c03b0122002432a864906b24b4c0be8337006a111c238847b1b0637b4733830709822f5a1accd5901fe11c46d0403b81fe1d24229803b287633449698b4d08a600eca1d8cd1011a00240be80f7006610d438692d327b6017c1ac8d811bfe021c1b280c508c651ec2928e5886cb01ac1aec05f0df62024388878086b3114c01d943b19a20234004817d020a03dc01a8033086a1c3496980ff0e92200c9ed83a300be02241ac80c508c6119c2348b1686b303fc3a4943b00d6017c37d88090e220d642f493a927450d6637b88190dc201ac02f8d6d1ca600fc03a807704b60fcc73b858f07d900ee1d18453086a03fc004836100764b4c1ac81b702ca2d446bf4359886a114c1d1836100761c3496983591a6e4d121acc45306c210d41d1803b011a4b4c386800902fa00cc07b8c110caa192419b80ff0e920d94130835906ba11a421984ba86b34f5413e8089011a00240be80f725e605fc38692d300be031437b86fb1032202437686e10e222f7c25e83591cb6027469e8075052e4f121acc08900be031437d88090e821bdc40c86ed04fa03fc3a4824f25a218441ac8225047210c400281e1060e02846b982971a6912f602f8d791652377a1b2cdb706ca34ea01dc0ff001236a46688d971b3e36746c8808908d200ec5a881648077093c07280ff0e92017c06286f710321b8401d8d6f060e184499b403b849e039407f803b02061b346a9403b80da023c07f805f1a8601d46c7803b03d60e9401c43a388a610d407f8749097a50ec66892d30e1a2d349ed83a3001218ac29248af86f207521d1ccd1011a00240be80f725a60f4438080ff0e92017c4578089018a1bec4048711128a2bdc2f483a302652bde02f8e2b1c0d251659b8d8a915f017c6ff8d811cb2021c26081e6900738546fb85e91c4d12f607f84bd02ca18ac68244bd886a114c1b08d5b011a00240be80f700664b4c3868c110a4a114c1b084351ab60234969870d001205f401980f718220f44380805f128a031437d88090e2222bc229843506c2356c9698945011a00240be80f70caa192419b870d07a21c0425e880327aa09f457b49458c920f4432885a5011239746c08e5926fe13044a24af7849e0f4432486510b4a017c6d292d10afa308c1ab9336900738549fb8d79268602249ca44bd9ab60234969870d001205f401980f718220f44380805f097a200c69d8e15010e07949bf8af6982309ec6084d5b87a2192432885a501fe36a46c8857d01fe4cbc6cb4d518fea35fa69bcde71b02093c3fa4d0581fe002429281648e1b038c0728db0897b0e7c23280890ebe0234004817d01ee4b4c02f80c50dee1be437d88191036202437086c70e221d0425e870d115f35d49c981328e1b0234004817d020a03dc969805f03ca006401f8d5d1aa2093c18392d4897b0234004817d020a37dc6ad86cd1bb5114e312843501fe002402f80d101aa118c23b8483090212f40b2870d25a605f401980f7020a09ec30c84531c26392c6bf8d630112031437b86fb1032202437087110d9a04c49d48de488a710d406880090e1a05f4019827b0c3203fc241816508ee035422982410ae2162c4574619a8c218646fb48af9cd6380c72a8e19010e3712229c0d1001210d4386817d006609ec08280f725a603fc241816508ee12f4231805f0ebe114c04380c50dee))) (q (ReplayFast.packedGroup 6 0x13d4733403b801200ec047827b0052059468780ef01b20d741e88cf686bb059428c8da91b22366c32a86510c9216946ce857d06ba0cdc2bc8d6e86bb05940048d0f028e36620b2c03b011e09ec014800902ca347407780d906ba0f44a2a435d807609840b29361286e373c0228de300c614649eb8e3f010a0d84047827b03be38f41cf835d1afa03f40d880190d8e206c37c80c501be36d21aec00906ba34720b2c5190076023c13d80290042513432a864902ca121412380ef06ba036419b86f51caa10d635784611b0639b421a86c90e8b18445f8473d81de00a4010870d882201fa37ac0ef07ce01fa242c0f308e603621aec03b011e0d7413d41658a3200ec047827b005219543248165066e12143778e550d5e513423086490ca2169473686f50e1313bc6f646f58d921bcc6f646c98d922f72379c57d1c991b265f684311791121601d808f04f600a428c86c901de0364242802124e51b2612386ef0bd50596324803b011e09ec01980290caa1b243778165048d1bbe07986d188ea0362364c5190076023c13d835d0bd7192432885a5001234546968d1f24ea4e5a28cce391b4238e47208e390076023c13d824706ba39549e786490caa0cdc71c8d831cce13d45f08435860e37b21d1c5eb0de10d7601980290caa19240b2c147066204fa07fd369014100ee3288649007603fc27981b312ae38fc6f18dfb19fe2d442f485a51c7a0d0c2be8169184103fe07f8d9b279e059207fd3cf12ad00ee004803b01fe13cc1ae84350a32347471f8cff01de17a41d185250c57002468e83d100da1b44720840f00fe012c02492db278e28a21d1c47f0745146632a8649066e0d1428c8de71b020c1c5d74519868a0f4432a8649066e146431586c9182625142f483071be91b261e885190a4a179a315c47f0c2b357c2f3c4f50f2e0c1c6f84519868a2e945d684f50bd2241c73a443586ba03fc2798649001219442d284351a3a38fc6f18e3d19fe019c077857d0bd20d0c61084f502ce39147148a3b25b601fc0a9848a886b192407f86510b4a0d74279865500760cdc1a284351bce360472e937f060e2eaa21ac35d01fe13cc32a864900760cdc28c852508ea10d2184c3071afe362c4a28308886b0d1421a8c13174a17a42778df4886b0d141b1843509de26246fa44ef860e360a21ac0cd01aa192432885a50d5e2eb45d585e9086237d47298ba30aee118493c8e7686c7002468a8d0b261a34b21aec0ff09e61954324803b066e37ec6ed8d77060e04041e88b5106190d66024807e861b0d8c5f041018ca219246fe85a515062fba07fce391b4200ec07f8e391c82189471c835881ff38e432a8649066e00243578d171bf637fc6ed8d7700ce03bc18380ff0902036404588ed11c2118421888dc81ff35dc9e78dfd1c0e130427a8bce8077040401d84f3086a179c5a883d106ba03fc2778e3f1b6a1b4467f85e91c82103c9b2830d1452060c6a244ef96a20f4427988a50c2a26246f38db90d92018ca3d8d5f1caa13bc20780c5061a037c6a4461596a20f443728d5e8bcf192432885a506ba1ac42f38e3f1bc638f467f8e630afa17a4610816726c628ea2f3c3452652149428cc34526ba098c73a44f3a81a4dca21ac10100760d7421a8447828e38b221ac64900761944080835d07462d442d284750a1e10d46f18e3d19fe15f42f483431842059c9b28a3a886b0d141f492e287470e8c1e884731caa10d472289891ce910d627a945c87470e8c71f834526510e8e1d18e451cea0d142f484f2874713d46af83430bd233fa1bdc421009e01fa1aec0090ca2192468a8d1d1a4234b41a285e9182649d45a885a50612347a01dc03b0c490d6672a945b04c70d1427a8c14848f002469241019bfe040470584691bb6018c0048d1701de365407f88a50d6219443248daf048e098c06280df1a7e380c0458049061a1084207859d271e1d6c7038521091a4d8c056430d809203bc034807e84c7149437e87f70f9e1be440d871b1c1611a40048d1701de376c70384f5163605b46b580151c09091e32886491c061bbc23a84731506381c2d2875a820338e470140ff81fe0afc15e8de281ff1d146fd403b9c72380c01d9340816b13d471b403b8d5a120c00486b1072a5024004803b028e347201dc009068a051c93a8c148013002401d8247016a0dc41ba837705fe0cac07f8101270a0d6423d8614820303fc05a83a3007503fe01d8519016b00ec004830d012202d40be8035088e11ec1b8837506ee0bfc1ac40b5861a02441318247016a02fc01d80ff001236446cb81011b2a0dc41ba827b06ee0bfc01b837b088d040613180ff1b2e3644127830d254a109c01d87490ca2192408085b70b4a4de49828a57262a1cf46d0430d80120c34046817d006609ec18692d300760d7421a85b6897b1fdc3844435848e03fc3a493bb0bd24ef21aec03b00120dc41ba837705fe0da41acc08d001205f407b92f302fe4b4c1238359282206e46df43599ae206bc6c3430d84c6091c05a80bf007603fc004805f1b22365c12784bd011e4b7413d827d06e20dd40ef931e848f00ec1ac830d048e0d741d1c10100150d7601d8359061a091c004837506560bfc1b88377287602441d192f302fa0d7430a817f01ee11f468082c10b6d0e8e004835900760c3421a8246861b00242f3424786b2) (q (ReplayFast.packedGroup 6 0x5ba21ac803287a3092080c101011e09ec0f5827704fa00ec3af81b3010a10d46f38e151ba636e4031824906f2039c9e092d0886b00ec08093c30d5e1ac4047827704f607ac15981df005209f43af81b3010a00249e084350906036407484471a3110d63af81b3010a10d422380e901b211dc24093571bda02140d9875f061a1bec40487410d5a1ac41cb86550c92146419b84bf09ea179c6eb82490465146604281b30ebe0c3437d88090e822d3c11a8249028e3732223c0091a2a34449c593a100c60de496844358012346407483a181b211dc70c4101a7860402135c40f00fd082e1058df109ea09aa080c03b02020dee6ff83451c2a1ac435683971b720de45fc4101820211dc01d875f0366021435886ad072e0dec6ed8ddf1b5a0d141bc80e711ee2fdc5fa843309ea03146f886f70a422064293872b03b50dee08084770a4a082a1b1c6fd0189082e03186ad0d6200ec1cb875f036602140b781c904160d141b0826b09ea36fc1bc80e717ee10cc06286fd0fee1e0c3b385e7028e38da135c6ad0d620e5c32a864904d50d8632a86491c3e0d6627a826b82d609ac25f420b81261ab435883971bee36bc1058da284d7051c19b41c98d621abc15781a103920d14135835909ea36fc3ae8d4c86b32fd457e8379050234e2135cdb11a82387c0c184f513d907266fb8d3f1b5e381c0c1837909ea27e20b7c0091a2e34646889275068a178a080c1011bb60d1401d8ddf0d621ab41cb8dad06f22fd427a83691be105ae35886550c921ab41988393097d040601d82470ebe04041b480e900c606cc0428e03068a079418686f910361c6c3a6826b04fa4d9c0e4817f02de05ac07e8796861b38646dd8e6701ce51920e4c0e90d6205969b1936682031ab4358803b072e1abc23081a106d21ac435782af0d5a150470183451cce13d44f68c01181e2fd457e809b03a234e201dc03b019e04049e184f304f600840048d0f24e63682080c03b019e002432886490202059468e8519039237ec13d80370e7a16749378e408393059428c93d719fe0d8401d8de327a238fc0048d1d0202069c06580d30bd20c340e483a106c6103c1ac8063001234740428d4501be031437c881b0e9a01fc136804d0506373a1b1c1651c810c3606581c50c550596080803b019e002432a86510c9214640b28d211bce0c3419b8d81060e1c846ff827b006e1cf42ce926f1ca90c360b28009088e34820b2c51906c2040401d80cf0d62195432886490bbe0cdc0b29437289a09ec0d08037061a1b9404280091a2a342c6968d111a26341c031830708d201140c180df13ca4dac21889dc861b00ec067816504f600dc32485190202035c0698651048e1cf42ce840907d5059601d830d0caa19242ef83370a32040406580d306c6059420783590caa192419b83630d6206841bd8345086a17a494e89ef17ee50149e344359bea37046a78d8b060e060c4ea437b9bb634fc6bb8daf060e060c4f3416586c6032c069816500921c341bd834526ba1944324859d1bea362c73b8307175616c42048ba0861b195432485df066e146408083d10076033c328830d289a09ec01b84350c2a1b9639e859d24dd18560048d151a1649d41838be0886b194432482470e7a167421a430d861a0d1430a86f4861b376c6bb83070619177e28c810107a200ec06781c50bbe1b2420793650de60084024827b0dc91bce06580d300fd1b9637983451abe13d43728dbf1a9a17a40c189ee8deb2eb45d285e90dc91bce69f8daf2806381a364c0090d6249d46948d111abe345ca2681a10bd7500c68345df8076032c35886ad048e051c2bcc39505c914669e1803a8747054c2a1851a86f7032c06980090d5a345c024835d8a3601fc1a1c4e90a85059635784611c060d143848bad174a10c45d14101810a00ec0d380d726ae18943808361020238fc6f18cff1c7a4f441cf857d02ca35f407e83430bd237ec9b094371b9e011400c86c710361be43cc80c5269a037c9c643438c92378c06b862519fe38f42be80091a3a19442d286b1068630840b38a3b1c520c260a6819e82cb378c06b862519fe38f42be86490ca21694358812d25da36d427a83430bd237ec9b0944d0306068451341018076040406b86251cba4dfc32486510b4a1ac49948cd3068a059c6ff8a3d289a0682080c1650076035c31283610c9219442d2870126ae02140d380cb01a6033c358865506ba0cdc28c810104c250dca26827704f6068413e81df06120dec6f28d751b5a4f2c6e1839f01fa060c02280df00320e8c04e437b80120c1c6858d7f1ae235cc69a837b0afa037c6c4824d04490c2600485790612379468a857306f637ca184c57906120dec9c7457997562f740b389e28613002468f8d071a2215f40c189e28203192432885a506c604041bd83091bca376c6f983450bd2177a28cc6490ca2169400486b11a5a37d46c58e5306f60c1c73b857717562f74a2b8167289a06844f1435d8c9200ec06b86250d62195435681c50bd6051c1988395016a12fa0b2ce550076035c31286490ca2169432a8165066e0d74049944d1cda0404184898927950c261838309068a35da080c10109df0d1498543638012345c1a2836286bb192432885a51cda37b4357846109de1bcc36441658076035c31286b10caa192435681c50bd6051c1988395097e) (ReplayFast.packedGroup 6 0xde406286f70df62064404872b0e22058c6848105273a05ea0b1c0f902610406080943b00d600ec96986b10caa192435686af02c60e5419981790db250920b1c10100d600ec0b086510c920d9c0ec823f048a008401980371662032c0b1807f061249b471c84210b350c2601d810100d60d9c11f803316620704969816103b2058c0a980d70d5a15041848db91b02395c72c837b8a5612dc65c4309a87618941844163820250ec0048d211a2e058c2f48d2c86cf0d9c077836084d709ac7034367848e03cc1b0c33905c90d761bb836682d7002468d41018076040471f80091a3a0234358816b289a09ec019817b034a0534714416b82c24b4c32a8649066e07646fd85e902d633fa14bc297097d0c36025808d0d624be2184ce030bd239b214bc4311af60c245e6410180764b4c32a8649066e040407786b10d5a0a5c2bc4309860e378214bd3b90201098e03080631ae904060b081d925a6002468a8d211a22342c03182c3011206b418381631a5a11a42f48d1727aa50dca26827d1a26341c06f804501fe10c45f0403b820200eca1d816f897613ca0b1c0091c723492080c03b287601ac00486b10d5e04040b18d1d1c7e38446fd816b19fe17a40b780f104c601fc025804d00924b6c1559383278e26e2131ccff1c22002468e8421052d05be72081638d5a1ac40808397007650ec0b18e151b7237fc1bc8e3a82c700ec08086ad0d620e5c0b192cb02dd07260f4822082df00ec08086ad0d620e5c0b1943b02de013c0e482630607032c066852484c750ec35686b1072e0724035835c8393380c13183451c3e36fc1bc837a82df38e401d827702021ab4358839702c606cca1d8619114a189406684830392380c1818049061a1be437d881b10121c6c3a6879b26a2188413b830300d615c40b783f300fd05be18483df1c99058ea1d80091a3205bc9e78446820300ec00483e906c234740808361001234741d1816286c30fa401d800906c23484080816306c200241d18d2086c30fa40b1803b08720e8c080c0ef28761ac435686af05ca0b841ca810106c20ac21d1c0ef0d621ab417283a3072910e6a1d80091a5a262468b43e9a79e058a1accdbb01be352a184c4651c99058e01d943b114a00244ab83091a3a38fc6fd8db51c8a03bc23384f502d633fc21c85e912b218ac71e93ad0f52206c37c80c501be058c0a48e43096a32ca184c00906123484077857b1caa0b9401d943b1bfe36e40048d210d621ab4357839506c204046a481a10562374c0c1828313790c2601d83590d9203bc17280ef28761ac435686af072a0404184836105620b821b0c0ef00d61944324804900fe0ce4210840f0b3609121acc03b1c7250ec184ce6704c6380a181c0651c9909de2408e72820301ac19c86d8807700ec0808d970012343c6d08e3909e636a404782770c5a369a080c101007638fc0428db5035205ac9eb83031c5238446da80e71bc6018c15b80c50df2206c3a68cff001234740338e4101e21084184807f1bf6007413b4309856e002468e86b103ca17a4136827d050235141849366860733fc70882978c5a391a13bc0f100ce1ac43578421264a01fc0108049056609e2105c067009a01fa0b5ce391c810406080803b0ebe1ac432a86490d5a0e5c105816b1bce38546dc806306f2039c1ac8e59038a0cdc28c8d8082d7082c06786ad0d6200ec1cb81010caa19240b5850f038a0cdc1b08277086a0a5c1818dad1b6235c46d58307049229f2181c27d0caa192419b84bf09e213dc3af81b3010a1a741f4837901ce4f8c21984ef0bca17742ef8cf51aea0c0c5db45df80c64b441248bb7060e35ca277cdf51bb2018c12492d087d319543248337097e13dc6ef8cf927ee2edc94e9265175e12fc0b389e701522f321b0c6550c920cdc35686b1072e1d7c1b083e91b5a36bc6e08d71060e13ba1f4c4bf036602141bc80e727c610cc4a28061018a1bf43fb878307d217a46ed8519860e2eda1f4c1b31bea382c183876686c3200ca1e930e82d71ab4358803b072e00240b583611a310dee5fa8bf709ea09ae2f48e7484171ab4358803b072e04043af81b3010a082c6f38e151b72018c1bc80e706f60d6472c83e90a4a118c13543e99b721ac46a481a10a310d666dc81b3010a51ec0628c4f17f21bdc0b388190e560752105c03b0416177c0b5843506b2506c29243598ebe0d6429284751bd90d6607383790366021439a84690a4a09ae031808f08ea09dc13e829725a209246ea416b8d5a1ac401d8397020205ac2f1835904d60fa46f843598d5a1ac41cb86550c920d646df426b81d2012435686b1072e17ac35686b1072e0fa41bc80670c2a09ac2f346158ca219242d28e4f0afa31722f5ccfb1ce9178e0048d1124ea368a0b5c6ad0d620e5c0d085e30bd61ac40d085e31b7e13d49ef816b029a4f1a2f5c37907d214646a645e78d5a1ac41cb83e91ccd178e0048d110bd634a22efc6ad0d620e5c0048d1907d2387c29284751c3110d604786b10d5e4c4413b43e98caa19241ac420b8d5a1ac401d8397020210d4105844700ce177c04580e901b211d423f8e03068a0fa22efc20b1c9200ec08086ad0d620e5c21a81a10bbe082c292834508fe0fa61f48e4c8bbf36bc69f83790a33060c4ff4447801234b468b8d110bd20d146a3420b80761ab435883970416)))) (q (q (ReplayFast.packedGroup 6 0x2ba222c06b185908fe035823e88830244220442781221112121c06b048509060358240848b01ac122427b811e09ea139c08f04e509e6047827887d701b41f5413f80d204fa056c08b015902ae04580aa8163022c058407f80ce01fa0bbc08d02ed05d6046817482f702340bd43ed80da0fb21f7c06d07dd02d621380b489df0eb494644bf809a49f225dc0f12649122e0048d2888a7002469344478012348221cc0091a3d10ce0048d188847002468b44198012344a207c0091a150fc60048d0887d3002468343b58012343a1d1c0091a550e863a5826c87331b8c40d870502390e46a1a807486f709f410d436788b612621acc769066720043ac430d81ca1b32184c60b05550c06180818303023d92180cf95030e3fe214bc2b901ce0de416c426b869a496a0bec1b302f24fec0ea41798366018c183942c82df01b41f841658fa21e120a7c3990d6a0e4205ac03b0caa192405a92d308a502d635880b5289a06840a7829726e5053e01d8165149a2c941ba80d7016a4b7431280cf04f6008404481a70386071ca1b944d04fa053c0bc85b702de4f920a7c009029e342a0b7c03b02ca0dd40e393fd02dd05e632886490b3a1c342d240b582f24dcc01d816527fa335401d8375038e02d20bcc16500764ff41ba80d71bf217a431292d682cb00ec35886550c9205e49788335038605f40778165011e513413d81a10042050403f93c70292122c516816f816a36620b2c17d0c9219540bc833502ca05bc135429799aa30940b38a4084d71ac40d08141278e29020b2c0ef0076192432a833525e21ac40b280ef0116012435886550ca20a740a0807f03f6067c09c8039076a02b20b7c03b0c9219540bc833503864bc435886510d5e06840b78b51279e16942db84f30bd2376c6d78d3f1bfa060c2be884d144e1bbc2188461142905be0b7817d0c9219540bc8335052e1ac40d0826b09ea210c0a093c684d70344312826a852f00ec14b8daf0bd24b5c71c8dba852f00ec180817d0c9219540bc833503864bc414b803b0c9219540bc833503864bc40be80ef01b21ac40d080891bf217a496b8e3909020d649ab8141278e27b413392fc852f03bc180808909ea37c47038d4d00c60af40c180df25f905f60b5817980760e1c9f78370829f00246878d1124ea344c68380fd008a060c06f809d02da1bb4080c8190e3100ee0bc803b1c5903160138366807700ec080817902d6058432a864925a60ccc0ec86ad0d620e4c0be8e29052e0314a1d8618818b00ec080817902d605f4186806702c2195432492d30666076435686b10726023435784bf08660a5ca1d837b166205ec06581c1047e01fc0f482ab015e06940a78309018a36ca1bdc06706cf00cc11f417d80760c34033817925a605f4065807f06ce4e1c20c815886cf1abc939846082fb00ec186806702f24b4c04686b125e605f408281a502b203a420c807e84c7020c0708285008a02720bcc1790076002468e830d24e639020bcc17900d61ab43588101072e00ec969800904c6348470a8db91b020534073837902a6395c1b381c11cb214fc25b852b18810d9e72b92d31b02359407c80091a4201841868db9277a1ac4979817f034a0754074872f00fe20243888133096e122c72c4263820205e4a1d861900d61ab435883970076098c186814d02a60c2403081b706ce032c0e0807f074203146aa8dbd1b7e03e425b8422818b1ab429f81b72876098c1bd80e706f203121d0c46728c503160308089011a03140bd817f25f50dee70d837b1c3d0316030808900d600cc07b823f04820bfc2b881310e261fdc37e879d018a0e8c073840f269e387a1b3c03b02021ab43588397287618641318309036e0184186806b011a4bcc0be81a501ee03a403f83a106ce0fa4211c1330e261fdc37e927307450fa66de84b7091636fa1d0c06b08c603621b3c03b25e605fc08086ad0d620e5ca1d861904c60c240db806101120d9c073837925f50d9e035803b061a1ac497981a501d201fc04681012876386c1b3880327f2122c70f436780d60e82184c089020250ec30c86ad0d620e5c01d92d31ae235e41bc83670612119472882771afd0d9ea1d8065122a35fc13b894484c7022496980091a324e2c6858d1100c206dc1bc82631a1203e41b381c11a52119c06286f70df62064404872b0e22076c098813305fe144425f436780124b4c685806101124bcc0bf81d50e621fdc37e80c508c6119c2928d2884c7002468b8d190d621abc9c38d07055e0a045894179801205e49dc8d1c82f300243298179276e34820bcc03b25a6195432483370d5a1ac40808397097e1d7c0b081d904c60224219817902a60c240db83670196036c1f480c486cf00ec08092d30caa192419b86ad0d620e5c25f816103b210cc0bc814d02a60c34033807f06ce1084349834086cf4b4c131875f01120c240db83a30df6202438883e90382108c0bf836701f235a2211c1b725a6098c046817b276a03dc18381331bde12dc6f843e9a5a6098c04692f302fa05fc07b8366874702240628e1901ce36ea1b3c1b70dee1bec40c88090e561c4409883071bbe36b421188ae86134b4c6b88d79035a039c1bc80c50dee206439581db03aa3614295817f1b0e07049794179897e05840ec843301121d7c9698263011a002468a8d192716342c6888307036e) (q (ReplayFast.packedGroup 6 0x62c7c04d498bce1b6c31747bb8d46023c046834b1b261eea6a3c5e70d96157a6a2c8a9099e227a6a0c08b011e02347c1909703163f9a69fcd3d055d34962a38d249a7b031c172495788ca255a541c01d005e08822f7ca830bdd34ee35185ea9a7317cc2ff88b09a4b16e42b04d21811602346908d248dbb19ac36e4d219a423fdc0c38f909a4b349484c4d278dfa349a36ec3110d021b7440b4d37893a118269ac2eb0f9134b6045808d034134ae06382e09a531b6c2f34d27902e19fa692cfe903163e1a690c18103063d8268fc1f10481347697281309a37015405741f783ee07e432e4d1983d2090268bcb3706a202b268ac5230196126a689c0f30935344603181e10b6d20961d288249a1f03f40f34d0b8112119c3884d0984b64612683c2c303764d7a682c52b1e8534060758291015d33fe0df817499f712041f74ba38bf62e8a67cc56719ef497c33f4cf58c62334636d881291bb23741ee46c78d8e1baa62fd081210615d482c46158df21852620c0f901fa3d4a616c5dd0dc5079e03081e69843016c2b582209823016c01c4bf988da15cc1ef4bf7819a0904010807e97eb06f4085813e97db06ac99f813497bf06fc1b64bdd85462f3e07580ae97934aa43c64bad815206925d5cba514d616f45cb4ba58b8e16e45344809873620242a14ba38a8a15823efc5450fbd2e8635e86b896a304140ba4b4f8df606525a6c5e716771b6c31a4b3781da02ba594c6450abd2c963bc92a927cd2c6e2dc867e8fa71f4c2974b17902a1a0257ec80d0d0111362fe844c8aa715542a980388a2b14541bf4af7824e12ca145c2d305152a0e37985e694af186431b86809477261433e47c78db21f1a513c2eb069528564c286808f3f018c3cf935b25b227be9af800f0469278e04484690e21277600f821a880b0e94202929893ab0154056498980ae08824acc989036225624c4c989206e06e48694989836e06cc0dd903c92b306d40d9907692af0e7c1fc894587be1bfc03c413780c213043a09297026d241e021806101be23dc0b1811f0dd923de0c5809c91bb1bfc03b411b808e046a46bc0cd0c4922960778887809e49ea3c2c1b7060e04c22cad37d26de1e122c8c0f305c10ec62c885950cb90ebe1d883af0cb921361c38826908711cc1f5482b88164a62414c1e11a864b7c119411b8402046a413c0f305c9209620383ea9047060c0ea482180d2070c06c481f871a1ae240dc1c3070e0c741b648198a02178a408c0f3093120260e386ee900b071c9444803820604fa400c1c300d24f323fbc03d03060e423f9c4830c4d1fc623f816e8fdb0e943f4c47f25311f96080816c868f0bac1a347e381e24a0a3eec24f0fb300f403a47d788e64a623e8c2f70f9f1d943c5837c8f9b07b411047c182664ba411d47bd88e6125a153c0cb06e10a9615382a50d711eee9c8881c87130e2435c47b7874a4a623d9c037079d1ebe26081368f531c1c9af47a7874a05ba3d2c02904351e6e13e80ae8f3305fc08e4797861a1e5601f83988f27177c3b142ad89020362154c2ad0d6e0aa23c3c5fb0bd51e1604e800504d91d6e3ad86f08f0715ac10e478181da116c057477f873201d21d0c08704fe078c1d0476d8de21c1e383811c87571864382837e87530eac1d4865c8ecf014c153845f015d1d7e03a92e50af11d76187876f0ec51d6e9c080748eb3185437c852e86cb01ac1b243a1856a0e8207fc08301fd089603182248eab018c99b475181123712369c0650da51d360d593348e97021ca15474981124eb23a0c46726991cf62d392a082c706ac0b1448580da121239dc1ab28811cde0d588d68e6b020c3a847318d464a3a394c00924e91c9e02b821a80f3017c03c407580be01d203dc05f00f501de02f807680fb017c03e45ef8d3e17ba2f6c69f0bd913f635084fc89f31a8427c45638cc2158a2b2c6610ac908ce03182328143020c050426d810e09b20b6c08502d905c6042817087c301941f043df80ca0f7a04ec08301390f7603283dc87cb01941f243e380ca0f8a11bc063046d08ee031823a846b018c11a423980c608e209bc061026d04ce0308132826b018409a413180c204c221bc089086d10ee044843a813f020c04f40a38106028a17dc66305f50be633182f885fb198c17e42f78cc60bda138c08704e110f6044843c8cff197c33f43478d460d1a27fc6a109fd13ee35084fa86971a8c1a543498d460d22341c65f0d05159e33085668abf19842af45618cc21582390c8110fc517ae41085ea8e3720843d7471990421d5200cc80900311c4e40487ba8e0f2024383454f9032153a388c819167516de40c85b68e1b20643f9470990321e9a382c7950f251c063ca877e8dfb1e543b646fb8f2a1ca237cc7d90fad1bde3ec87b68deb1f6439346f390021fc2372c8010fd91b6640087b28d9b20043d246cb90021f922efc82b0bbd1b2641587e88d8f1e1c3e046c38fa21cea355c7f70f9d19263fb87bc8c8f1fdc39845dd90361772315c81b0e6d186641486aa8c2b209c35545eb903e1aaa2f3c8250d55178e41186aa8bbf2014323454f8fba153a286c7cd0a19006636580188bbb1b1c00c45b78d8600621c8c0e300be0e422bdc06318bd15e607e80612639150633193d88a331a84a1444f78ce64afa279c05b24f513c6036926c8167022c05940af8116) (ReplayFast.packedGroup 6 0x360e6c191a9233615cc8d54d839b0648c42ba92329b0715dc2be92449b030354036806b0ce635fe31285a29afb092478b4bad86a22eb26bbcecf04a23b426bac0c905c935ce129825b21d9359603580671aca35cc89182531dcd35ce0358067049a096477a4d6580d6019c7a291a3049645626aec24f049644d26adc06d00d635562a885a09aa7093c8de4d51803600a41104d4b81aa032424e4d45856e0892369c6d3046935060d881b3256934e60f08d25858a08d2690d29307d52d3e24083ea965343fc12790f692f70334313497981f6061c0b64951a58208fa0b8c4f502e1251e02c8038924b0af411d48f1821e04fa476c0e900fd06660cc8b5091d301a403381568e4701ac120802f01b1064e391819291cb1afc94d48cb89520f3a45dc5470abd0bee2dc88bb0d96158431c86450cfe4aec17d48bb8ed2204c17d863b0cfd223e3fd86348db3179c36c844e90cb4aa43908b2905f10f1e308854b0bd90ee61dc83c7007120ee02a80b28d0f224c492883b0d0e23a443288e5111e2e8c10488ba911f249441d868710ca23942fd88e911da1af43f087fb112a0d3418080cf06ea0e4c164863090cb225435e834d1ae2240241bc663106d1a1e4c08301112a20ec1a6808b011e08b443286090d0e0ac42b588b090cb08b4180883b10ca1a1e06886230602242c492883b005e08fc6a680cf0062023c0b78375111e1a1c478898b119618448b548f1a0ae46548c4918f0c2212e44a348cb811a0d148c08951206612e4857488f811e02348b490b9068a464a432c6bd11621a5c27085d6907724944858895069a0c04068808b011e25e42ea86090c460abc15882c903fa00bc11f883b12f623c44478983045a18448c3483b907619fc40688130eca502c2a088bb1196491c4324979924a0c044bc888901a2222c3118611241525e6492830101a202440478b4f236e47ec31189790bd2482a5a7c92506020344311802f047e2d3c476920a98571c843fe48ed8c2223b25a7c22d230924be4bd85b3111d249649789250b8e16bc4444925925e224c2d383010b9216cc4bd892509da4a1a497c92f0ce62cec4c9492f925e2cee2dc85c70b8a220c1e18874925f0c042d388b1111e16f42e48973078624aa46ac67311631af434a48a98bc64aa417b48a78d7a228627286969133022c046819c912b242c45b8d5910b20c044b181671aea023c04690bc90ff151433092628fef06a43fb4833805e08fa418c48d0a851eee2188c2a860335c46a6833f13261eec180883111320bbc00e802f011a08fc42e88d51ab220cc45083830436225443f8115029a0be43b188a72722059c1a48d531aa242a412a8eba9143217433586a3114222a435f892f114e14146b748a181a2031c048808b0a4e142459d85f11162228423083bf09392cee293866b0cbe17ac40686810cfe35142e083c311592c6e17c86fd102e1a0246ac38f071a24bc46a48b18bee22c2497c5f10d712356418838d070e00bc11f889905de1a8c696883310fe045445385050cbe178c95482f9112920c647a88d505922d3c6ac866b0d46197c69085f10c1620c44978d6f0bd6220c4068b1a925f142c282892e906319ac42488310b722cea690c34d01160074047802f04420ac25a7c8d5071e0d34480c6090d7123f62f98d6e90ff3504690834510fd23561a688bd8116023c15782a90c122a0a44dc6cb0ed10c0619f899311aa19ac180880d1ada21ba180c7bb113622f46a6833f132623546ac883d069a19ac045808f005e02343f0823f10de171c6b6881328161b6c18081fd11fa0abc164838704ba348443f83071aba06040c38f7291fb17c430489051a4a240a180cd59107a0d34048808b011e0aa415882c9070e17c46a0887f120a0c042e385e90c6122f619f899311aa1eec44d8d59107a0d343358d7111fe1a84282886f117a240435f8b4f0d7122f608a88fd101a1d9445e8d2b85d20be23ddc33f13261eec69588d491fb493c26588fc9a5721bc33588bd04020ba446282f6969f17c46b74953969e186243fc08b011a352c690483b8cd6199c47448378f8615023ddc33f132635643dd88370d4609f469c883b02ce254c43f88e10a1235ea41dc83b106219ac2e382d1167735b459d8812906f09f400e802f1aaa34ac41b821b1ab5355613e80c70116023c0468f831aaa427c14282e1217520de045808d050609fc7c247bb867e264c6ac87bb107620c441b866b04021504462c6fd102e35b23ddcd73071a353419f89930f7635dc13e801d005e086c1c68383047e0534470887f1aca23123ddc27d003a00bc10d850502ce356c351827d1a721eec45d8d7b10c91eee13e8d3905d6080444582650f7535ee3358d6f8cbe35ba6bcc5470ac135de6a08d7584ca262a6b9c6bf04fa033c06382e106ea0e5a6a0c08f1a8235cc0c181871fe935ce6a0808b011e3d6c0c08f8e9ae3033c0488375007535be4c28d6c9a5709f46954d6d8b8e19fa6b5c1270339359604782011ab6358c1a2911f1dc2093c89b4d63a256412418391189ac316f42b04d5f886213e26aecfd11ea2060c7e94d5b8116023c0468f7f213e0a048504d59869e34b26aac01d005e086a6a9d09d060e40c26a8c3071d4a092c8184d4b9a960c1c7e8902f03163dc26a7c5bd111d3536067802d027d160e2c1865c9a97022c04690951fca))) (q (ReplayFast.packedGroup 6 0x8562d38dd500d201b43ad907f1b5e228c88581ab01c601ac8cc8305005237141fe91510f46010412581e11a861f843b286e30dce18ac32381db06ee209c8eb8737042a34ac14382108eb73754034806702ba228c1fd89431b5e375429c800907e60324036806900361d6c886908101c606ac432886d0d7221c468b81271f8622746d69212913b01a403690810356038c035919d05860c1c3fa88db0e6e20e412591db0136454c14d889690e301a4036908100d646746d6921305861fd41258de322a521b606a80c91bb52196034806d210201ac8ce82ff0e6e476c06483609053092c414475b81920fcc06a84990892250c6d78dd5114614e40148dc508b2116c6c788650eb51de616988708eb70fcc6d78d910052371445183fb07921de239ac75b0e691de62ed833d0ef12196164824f1b391de6164886110e2220443482d30bf6227443282a90ef221b413092489b230cfc6d84d8f80121ae4069806d00d601a46c78383071a06648e5916f20c643e47dc913921820c1c071803d04961d7a6c7c06d00d635d48b790f91f7244e4071803d1a861b8c9be8735013e09f46c5c17f06a514e603686bf1b22363c6f985391b1537ce0368d7523a9363e35f83f71b1e14e46ba91e09b1f363c91e4d9187e60354064806b00d2017401480e51be60fe41fb8df5049e364491e908d2486371424c915b222a112422d8041035637b47e64d918d7e034c03485392222421c39b82ff1b2137d68d28539233d37ce036806b1be6466c29c8dd29be7093c4484df180ce3c726f7c1751d8937b615b81e1050a37b20cdc0c90036066a6f6c0ff01420f6437893a50469379e1b68f269bcb0e344134d45849235126f1c029079226226efc1ab03b5227644e82d710b5228e6d789431baa372c4514d8985020a1476d490d85063bf2451c3f301aa0324036806700523d2479a8d8907ea3d0c7a68dc50a7e1acc35a86bf104e243424c8f1508b60b4c15988a29bb7116424c46c58d8a108a6ecc0c905c1111e06a806b00ce00ac99080b5816a111a6eac4df128736bc258894292cb092c8a3494387e6035406989650a46250a4b2c0d501a6019c4b285231e91259618288df1baa25926ebc30724193756266893a9ba701b403591969ba348941fd92289b5f01b46d7901b00ce01b46d7901d00d236cc6e7c53702ad36ce1f98d4a9b5f0fcc6d98daf1b97035406985249b5f01ac034805d204e40347f08ffd1b9a372c6d78ff09b9b035406484989b9703f40d580e30892114422d90211ed611946dcc1831b7136ce033806902ae137c0338d851d3d0c161f980d50192019c29383051b66370e24e8e9c9b7b1e749ad929526be00340994db38a4e237c6d9830507e6035406480671b7a127478e4dbd82a20c1403380d501920fcc24e8f409afb151c2fa85608b4715442b745339afa3be224fc0c90bb61824170439187b208d2182c49f060a05446de43058b46169c24f83f30052370c1fb8dcb0d06205437c85330a5e14246e28390842b078415b804101c61cdc03a83050dc21b8c17c931b0c56085411a8d938a8a157a6c6c2c30fe90e4606a80c900d601a424e9087233e45540d5804104960e441bb8d8d00d6467c03490870e6e0bfc6c94dcb9b860fdc2d1849f07e6237c06a80c900d600a424e919f1b8a4554125888c9b8b15ac4c44dc391be36cc1f980d5019201b46e245a3893e36f41f980d5019201b42d18dc307f612c46e2c49d2449370e46f8db300da054491645a387ee0fe424f83f301aa0324258849d247d127e1f980d50192127c2d183f91b83127481448778eca0bf22d1c3f301aa032403688768b3f168c325859e893f0fcc06a80c900da127c43bc49d2035127e1f983f71a96127c46f85da893f01ac80585a711be0f242b590050496223443b86830a0e127a6dec3f301aa03246de849d202d36f625883f301aa03246de88df1b6536fe6df83fb07ee47d26dfd1f107f2481a6dec49d23f9066e0cd80aa9b7715ac6a84db9810600f404f86f10dda4e0499e871100ea08ac098476d83161db20c3cdb92136061c7c94db9831606047c44db785420b726dac30705862fb26d9c4cf099225226d8c3c90bb5343e0d88d0e9b5f034c0138b309b5b034c6d5c38306e536a64068da78eca0bda6d2cda51cfe061c75b4da58316060473e4da3841e180c2b34da18ad20f3a3b6c76d013d251600b8005128922c633a833b11611f4617487d09b3f0b5c1c04d9d80da01ac0338ef31b37448412a916e9b3301ac0338ef5224609548b847938f260bda4b6c8e3045a25b26cbc24904963c4a5d1cba31b2b226c17b4d9381a601a48438d91860e0dcc90b4d8d85ca478246fcd8511be0cfc2728d8d00d64694034908d247a25346c488df01a60cf46c88869060e0dcc90e4d91849e363e41391e69b1b13944a68d8900d23634844894301aa03241df849a9b1b237c19f806b00da253425c919b244e13946c488df01a60cf46c68869060e0dcc9084d8d80d601b48cd824f1b17209c8ec4d8980da01a40338f491d6612e479a4d8785ae243246fc4e51b0a237a4a1c06900da0354064849d247a422491383f70972248246fc06900da01ac90291ff23e641c48c184b91b0e19cc33a894311be08b443d4d87a40a01b48f9806920e212e434b86bd121a209c43d82d72389361606a80d30a45) (q (ReplayFast.packedGroup 6 0x5fc0c08dee8dff193425945ab81be1db2287c3f301aa032424e875a88bb14ec35c83f181aa032422e8498860b143c06a80d300d2019c0158027081e4c8459884c10e5224da143c3070e6d028614280a08333204c34140ff850e06641f980d5019221c407f84b107e20c141fc90290a73137c24b430580ce0fcc25880d5019201a47498ea109823a7424b84dd06090fc614383f30056006c07f84b1079e21c40cc80d50192019c2b584df092e3a7403580691fba402c80284c10a7103fe14384b108920664438846b105a0fcc14380d3019201ac033805d07e2250c07f81b909821bfc43d83f92052403c436845108b6408c7b68fff011216ac42d8ff3202a0e3c1718bad25e521ee0dc846b01aa01ac033805d1d3a3a6449d8ea108a2116c2bb8e9b1cf23a5c3a080df26b64d7c16286251d451bfe0cc8871050e20b44a180ff0982131c2d386910dfe100436688130d06252237fc287105a1a440cc8871128603fc26081b908d60fcc0358d050dfe21ec22d84572016404c6ce901e90f701ac02e8f671eb23d742288f650112216a37fc3f308d6112407f81b90d2234146c3845101ba020c26081b908d60fcc2ed85d90ad615c437f806b00ba216c800825510f51bfe035805d200e404480187410dfe350a6c3cd8b2025341603383f11b1d03fe03383f1089211ac1f980691fba21b422d853b1ea23f4c35c81af01fe37947ec40ff80d2019c74980dd007a0fe47f1806b1fae017400d8029049e0adc6f680ff1b0e3f524a1c87107e6066403489430982352c7ee494380ce0fc40cc887108d620b41f9828700d601a44a183f91a0a352c7ee900b037236447b3845708be407c40f90131b3b022402e885a9b23019c1f883f31a961a442248d8b2026363e24f881f9aea0e3e1c7881e9b17037401e806b2016017400d8029049e0adc6f680ff200a361e13e856b043d341606a80c91b81250e03380d50192370a49dc083011239e422b8e9a90e301b4438901b09620a1a451c265249121c614384df1b6516ae07185aa905b0a1c258877980d2019c0aa47358cd21a022d5c0fd1b7114e6125887a850f066403382870a7216ac7a0875b0a1e019c25a853d0e6a24ea3adc06d00ce3cc22d5c06d00d216ac6e9875b20fa475425b87788eb701b491245ab80d601a41fb919f210e20b48f04539850e06641f980d5019201a402e80290a721d6c1fc83f710e216ac7ef9069211e03941278dc520a2126482380410892116c0d78ded1ef916ae0cc85ab0eb521c603580690b5641723adc19900da01ac034875b233221c482c475b83320a1c29c83f301aa0324036806900ba00a43ad907f1fb6418c1fd80e5049e0adc8408dc5093241348218451008206bc83d80751a161b823adc199050e01b43ad91d710e312dc4a6475b856e14e412780e5033206e46d9850f25ce1fd417f875b10e1227633f92bb05f121c6036920f0a7e034c35f837290b7039412782b70e22079c370800300e920b62608779849e21ea3adc4b710f514e66d9819900da01a403385391e663ac42d5c4c1129914e60cc82870a1e01b403480670b563c3475584b70a7214fa2d5c4b5129914e635f8d8710f50e4635f853e850f066414385390b560e4239ac52b1da916ae1c68d748a731ad428783f301aa032429f849c850f01a4033828702b90e460368df123de0fdc8fe428783320a1c1c78d74860b17144a44287888e143c35c853f050e35d210ac3f704290a1e1f98d4b00ce0e1c18283910a720cfc24f82868a73019c7a0439188d601ac034805d07ee44448cf9087242e038c260882d1b690c161f98d4b00da0c146e8833f093d0c16287806d00d2019c7698f331a0a3aac25b893a850f0fd41fb8f44842b0fe491f41999b5e250c6ea88a30a7206642a183f30a720024034806710da1ae46f2815c8333228c6d789431baa14e40cc85428337079411241999b5e250c6ea88a3042a0fdc14383f900da01ac03481991b7e445c8d3908f23d2038c0d58737049e0adc3fa82ff1b5a487a0cccdaf12863754451821507ee0a1c03580690052066c823906920ba371412782b720a201a41fb806b20ba078407180d300ba066481d80850352350c370931b07221c420cdcdaf1baa228c10a83f7060a0fcc069806b0056006c014819b22e643f46e280e3035644fc020824b03c2350c37186e70c56191c0eb81db06ee362c13e82130332156c86183cf0306116c7dd419b9b5e3754451821507ee0c14035802901ca066c87a8dc503564494020825500ea1b9c32381db06ee0de48c780d300d606641b690b505fe1d7a0cdc8a3042a0fdc6ea8daf10b61124228819b08b609f439a85ab01123f120cdcdd511460854127885b07ee36bc1f9819b0eb60f2443887791f820a148a44871803600a411148659136159a3bccd910ef1216e1f98dcc8eb7093c42d4735856e093c1fb8029089211442d58f991f8a3714232874d1f4516ae12780e5007a1cd2143c5390a8600241f9886d0d7108566d789431baa228c29c85431b5e250c6ea88a30a7200241f980d300da01ac034875b23e241fc8cc910b01c606ac10a922d04a621b435c828723ae0adc39b87f505fe36ac907428780da00a41c6828722a20104036806b2332094c06480750dc21b8c98d862b05c6078413e828f042646e42d587a3857a4db2143c29b0e4d) (ReplayFast.packedGroup 6 0x7045a841918a0a064222bc65d07520f562ac8038853316245a742958ad6016c10f85db052a0a6434586b887a7044459843999b36093c3ad430d88f61482114c229061a26ac10489b6861b080410289cc845326544d1820f132d061e2be8d2481ff21c411484df01fe0fcc06a80c9093a01a482240ff89be01a40338229081e1de40c380ff07e601ac1cc803f07f20f4c224830d1a96416c8458f7b0d22363c3c2876d20cd0c361e983f301aa032424e80e300d2019c20780d501a601ac02e905b08be115c40f908520ce022423282b7061a1b8438881af0a4242221e9c3f301c60fe401f806900ce103c06a80c900d600ac00d849720b6422c1e786910ab615ac6c7904f20ce092c0f08d430dc64df4315837b04261e6c7bd439980ce08a403484df1b663aba1bdc18b07310d9e12782b726650b8e3708074854307846a2422f8e7e08d2114c18701fe1de4438822907a611741f980670056006c11783cf09be0b8c1bd82a11e763b54746845f01f2019c1b3881f1e210d9e232808901aa034c03382b7093e130428e8f4285430fcc11784df05c60dec07c80d501a6019c1b38e8b1cfe022423282a11d0e0adc24f84c10a3a3a3a1bdc06b00ce3bd41b38e8285c7006c1f9802b079e112407c806b00ce010c17185ab1d9d0b8e00d83f300560f3c22480d50192019c02e82e3093a3b52117c0f900d6019c02e85390106010c1bd8f3b1dea3b54232839f0356062c06f811d07aa1c0c08f85b7045e058a1bdc3f307920dea29dc6150a690b8e021808301f206ac06f82e30f0914e607c83f301aa034c03580670a720d9c7458e7f1d06022423282a11d0e0adc24f84c119e63a3a29cc0671daa3a3429c8f1108ba006c1e48bdd103d14e60338f3b08ca02240358ef501f20adc24f84c11e86137c6c243d38056035499042e38de24df499e82e30266030c1e9870a888f111c24e449f8356039c0f3445d81a64efc01d44478a761ae2171c70f05c651121f8c2ff17bd0f5607c87a885c70f5c09942a187e60f5406a80c9093212746ec85370a7613ac305844701a603240338027071e1ae41718351054205d46d28851108213042e28f4c87ab111c3488827093e0e3a1bdc0d5019214e2114c737045108ae04180891f5508a60c383f901fe00fc00488710ef20fcc03584df126e038c114822b23461a441bd80751b1e36ec6cc437b80d603e406a80d30dc2047c3d2851d234108ae07183f300ba08ac1bd83d50d220fc40048d4312750fc602e822b007e002407c86e10dc6047c962873b07e20f4c22f8457103e477c89e80891a210f5607183f9007e03e41f9805d1aca456403a81e10dc21b8c361811f08ae1cec91b83d3011217721bdc05d04560fe400480c91b761d9c8f2829d08b908ae0d580e301f20c3412782b70dc24e0408f931b0e760f6c1eb89ee84530fe41ea82291b763f2a114c3f900d608a46dd91a28453062c04180e3007e017400d80290f2a01d4114870f26fa0dec04e42298356038c01f80f902c61cec115822907a60f5c98143d581c60fe401f80f900d601744a1877f23460f548ac494381c60354069806b1f5a3e846a186e1023e1e942918fc88eff1a4407183f3007e002407c818b12861dfc6c78d9892871a4407183f3007e002407c805d07aa1e54186893b9b1e44f23cac18b0f290f5604183d4926f0fcc1fc803f01f201ac02e90f3222624dc7cb808301ba36ec87483d583c20f546a183d3185924de49b8dbb21d124de03590f3007e002402e824b03c21b0c22f8457103e443c87d8089073e30b418643d583c2092c04180dd1a861b8408f931b1a2204cc1ea80bf046921ee25c894c90e303fc08a88e88f230e0429a86f90f211c2e021808301f206ac3c280df0de21bb499e80190e2208bc098436781aa03241b346c3819200ac00d83cf015e0fc42ad827d0e161b0c109486d88a212623d2c1b90f33130409947978792175a1f8c0c900361e640564399850a0272151c1b71b19061e1f880ff00da21b4880879721f2061c6ec82a30f49061e0368069208603e403590f1007e3e4c06e818710e21bc404e827d0a1e43941cc8d4290e3061c0368069208603e401f8706830f01b4069802702fe061a3cbc0ff00da21b41f880d3004e1e5c0bf8871030f05d40c3487181fe0fc4436806d0f2e05fc064801b015a116c884479780da01a482180f900d61e5c878486d8e6e21b443883f101fe01b40358069232e41f48ea8795061921c6436873707e203fc036806b00d247bc8cb907d01f235d41bb83871bae50423cac0f90f2921b639b80ff01a601b4013817f030205d486a47a580da019c21c881e8def137c2a144c38cd2130c37b8b168ef303fc08a87788e6f0fcc06a80c90e6e12723b6d42f06191d6e12591388e6f03fc08a806900ce137c0ab450f80361e9222ec0c9071e0b721f8c06d00ce10e407f83f3019201a478d8eab01f21d6c3b68f331da606ac099933d0e5e143c798873701be039c7448f0d08ba0fc41c78db68e6f149c033806d00d23aac0d5843903ae1cdc0c5845d1d111e160c58784905b021c0f285dc8f0b037c04f476d80ce01a4a0f475b80ce01b40348eab0eb63ccc25b8dcb1e691d6e26f850e8e6f019c03680691d5606ac07c806b1de6034c02e873703ae1cbc99e81630f0a0bfc6d58f268e6f034c0368067004e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c1b94f138cd2376a692c6111a493a36746881c89cf19cc35d84e7257920c635d84e710610d0e24683428913124424480d89df304542594ed3898e2bda454c66111513aee2818c9a9cab1a7c2818e549c3338642b043d58aae0f520ccc1990ac13ade2dc8cf68acb178c39092a905ee19142b24b538c0617d45a941998d9606626bccd790d052bf63358afc9af3497c6bc4eab8ce232e23c9c2e90f253a8e5558503157137361078dcd15d53a8609384e5096536561048d949c2317cc7084e9f84022b226ebc69f1bad36566e1889b1af12ce6350869f167133361078ca19b2a35e2137c26f0c6930ae61586348cdf1a8434f8ccc891f152c3378611045a1602243c487091d0ab603682ac9153083c4544ba384120ba45d14b4799422d1a74dc3af02dd3a662e382d70f353a5e2e38a70951f0b4c1688a8e9d1f0b443184e8da55a13ea745c6a10d3e324a73fc4ed067e4a1a584c33d0d311fe621883c68d931b243fc4a539cfe2c2416b8a529cff0b4c1688a9096ff1a7c6784ae78862112a56ecadd16fe2b9a71fc6a10d3e331a52bc69f1c7d285652b86fd05ee190431d8a1496832d042fb85f916412d0664d8605168139f632082f69cef0b441444e7585d219ac1874d378116024406380d11a6d1f4e28087d296e3132c5b847d38a3214443e94e738cd628ea738cb8f0a222e1a736c5c50b8e298a735c65f13092dfe3028b7e96f7141c2808b7a9ccf486429591049cc7069407481569cbb0b0c4144e5b8a0e14ba3e4c6630f913136350869f1899295e40b8a569787141c2808bc29cb303b424e4e578cd219ac5e84e55903a4ab492c4e5389ca0cfc34d4e518996133c6374e2b8be638aa727c5cd0d31393635e84f6964f17cc5934e4b824e0692723c64d095a1a4a722c20105ed390e2d0859d1c83120494c4bd997b2140c5e24e3f8d42335271ec4ed250938ee1008dc29c6f17143cd4e2d8cd636da715c5ff16a5368e6d18c2b249538a61d38426964f17f42ff8b269c4f19ac5f84e1f85764b42683cd070c6e190458d42fb822a0bea6d3d261101a19146d34e198c76365270ac5070a02324a709c5090a0228a2708cb550c0633aa27cc4a309f13326107820914a5325664a85030a02327264accc90a0e3252707c6770ab21972705c20f0412296a5c4cb7d0a062e226ffc6570c9a37fa683c65f1a0d325e70385010a0e325a5edcbe30a022f6a704c65f1429381e64f8503199531268bf824f1e3930e67038c390a063122703c5010a0e30da702c669196531b62678c6c9c07199c3348cbe9bff08f42d24a3b8cbe28ea6fed25f0cf937ee02c83ce9a0f36dc2f1863b1a0d37e61008ac29bef13345c14df581ce0a8264ccc990a0e14245094df38a16268264ccc990a1628ba6f8c67708ad37b66f68c9f1bdf142c5194ded8a0e142450c4de399b6272e2838ca4938f271c5be850b1395271e2838509138d376e959867e99ef17d467b88ba9bb3180c2f547d184121f42525c20f0412292a6ebd2911175375637e8dd495fb0ba44038afc9bab18ec17b4dd389823daa6e8c663115137361048a5c9b5336a492740b380a602ca6e5c20f1b870ba417b4ca18bea370a56ec5f90bee2b725a3cb470c0618045934b47968e18146504dc38bf217dc5914db985d236e21d5c1d10755370616482aa9b7f19a45104dbba57619f26dcc1fd05ed36de3318a149b6b4a442b04da985d236a26d9d3e705f20ba45d44daf8cd62f5a6d6c0d706e52e861a68ba09b57197c3308b969b4b074429a4cb7899e133465b4d9d86ae14526cdc0ff125924a607f89289b0b035c6c247d38f8a1f4a6ccc0f100fd364608a93e69b1f0584513448f891e03626c5c6691979361e34f854b0cce201c6b94d358d46198c69a41f983f207ac2b74d8584f600dc9904d758b8a19f25e4c2d7179135ce406867e9acb0d5495845ab8b9a1544339859a842b08542d54bc99a562f241c04d61804608826a5c77902b9351616d82b29a4b0f6c2bf4d178cd22e1a68ac5a50b3a174494c45158a2a493a683d2a905f12fb60308bec917f03fc45f4d0585ae2d3263ec80d0cf926164c28682985b19ac5b04bdf8d3e2e7229dc1d10a752e8e2d48ba286f7039c1bd4b299ae62ca217dc5fb05f52f760318d06962f038c0eb4aa388ea345209bc1b9026d24de2fd893681430114050482d80c620b20b8c1b502e123de02188f68e970afc3a5474988ca1d223a0c0650e8121460f98850861b07041864aa1838205d23c2c0430f09229e19f88a6878f17cc1e349ef838e0dca4e6c0ed1a2d058e0308162891705ec01a92f301ae4c840df803a860b034c033806d087203541828525091526de0e083d291db01244764949838205da4a2c57d0da5250e0428087144d24ee49d8ee5049e44ea49dc24904963c3a49bc2091ac12496164839a91bb00cc00f822090e34d2c000801111b9214618b8242908307a4121481f928a08da3d4c0c307c51e6e31a8cd10d051e5607286d28eff196c19a47799006057a3b6c0ed01611d9e13f82968c5311f431446d3928a1b4a3adc1e512491cf62f985fd0bf6328239bc0f30a7911ee2dd847a8e1732043088c828d8719dc2a8859a8c2b16bc2e38aa2842b085439e45b781de0b922d5cf45042b08546e8453988f631f42e38aa088f717242e28aca88bf0784161823288bb) (ReplayFast.packedGroup 6 0x1054201907f20fa1b9c32381db034e02fc06081ad2106369c04693171042050c1c3907920ae094c2bb86d29b4f0ddc32381db035a40d41c38da6a06b411481a508386ee191c0ed81ad2106433c81c83872089420e0468821070e050c839482190420e5283fc6bf0a7e11d4079907f070e3b0404688219042057283fc39508ba050c7525071a08e4174258817f20620ddc2939071020a1afc550853ea0f712e42695071835604b40c180df20e2076c39793810e2641f426984b91d8a231620194148927411c35f905d096214fc23a818302fe037c81883770a4e11741da86b9118a124c201907f20e241ec6ef872f27021c4c83e84d309723b1283fc17f08ba060c06f8143208a1b9c83f504586ee191c0ed81ad218e07148228820a0f70ddc0c180df1d4a41f4373864703b606b483d9034918b037c82e904706ee149c462907d0dce191c0ed81a70d7e12c4724853e9acb05fc6b2507b8706369e0a19036918b369c35f80df2062060c82e84b10a7e05fc22e83b511ca1ae402c818b06ee149c763907b035a076c39787330e261d842698669118a420c75f8281050a3af4a238eb8a1070ed48414af9873e11941ef48c5876a2be456d88c521070e3c76048c59d7e0a5c46293e6a0f73b0c1c18ec09b4f1afc818818320ba12c429f817f08ba0ed435c852702fe11740c1809306ee41ec6d3814320e141ee06f837709b21c4c324872f0dce377c0ed81ad20f6050c83fcec120fb00f403b507b82ba0e0c81b507181be3b1c81d803d035640440ed505da062413a828c0cb01ae1262827c6bf09be057c29f815709660ce4826c1c511e1411e35f86f6a087007c821434985de0d22822c0d10a49088e02d8039077a088a117c2bd045d410e01a83ce90e300dc01a8870a07b06aca1c8130a0631afc26f9023a596150a810c6bb0a85399e7339216a03f15449f9501983e208fa23cc479075a05ba7fcc79f07be3f060088017044938669a08626905b11bc297422f905a08ba6d3cfc1220635960c58183203211748664bc9859218d258dcb1b0c72386258dcda70cfd2bf63318afc8447016c111436b86d6053a4c2c20d0a811df632f850b130913ee3be84fa8f2b0adc3ca49698be617f455740bd80be02f24afd2c104852536047808b05522172496c03f01f60604071816d1fb601da428c85102de3a6c01b832304851b460788067038e1b4246fc465073e0f72453c4030fd9215607d81a902d91ebe0d881328e6b06e43d7457f883e03c429b8f9485cf1b242bf402b805603fc271892c84631e7494a8132805723a401588cf00ba2534118811512d201ac034812710aa229c4c7866916361cd417382e9102e23cc3828339066e359448c48a792d2229c19e891911e622440e88bc8846325a403680690996263c46f84b7096a14ac821405d80d2019c0ae402b9ff2257c06a80d30a461934064806d00d601a4033805d0056009c00d8d9b07e6138c1df91a5211a3d249158af7088202b40ba92391f9a4374044839f08ca00f406e81b100ee1b84983811f0e220f7c1188578924303fc4904ff99ff225a4265894ca03b0bac1a45011a73601da7fcc06d00d601a407f898f11be19d433988f3125a13844a6901112fa22441168ff920b94046036806b098212dc4be8891045a4662807c30501a6009c35c834f02e940360018132a00f334433f5003a2f6400626091829fff01ac03486590c960cd27fecef10afa3c6a7fcc4b520b10c3e1778357061d3f5e036806b00d219dc7eb8659066d3fde33b85a49feb165c120437b80860dea729c6bd1ca522ee2fa88ba8143038405048f781be23da7eac6091fa936ae3318daa9fe719d492a4295882a0a527f8c2c728bd1b3e03086ce9a8306a46a04dbd80c236f27e5c1ab1f953fa63a186e700ea001411a4dd98cc237627f3c5030bc529ee74c8a7a8e4b23b4154419183221c949f34fe589be14fa654c5f30bfa32a27f1c27b056135160528d449fc304e419a4fdf8c9a193c0894b8981d202ba5bdcb7b17113f6e98c86e29fb30d3c0d24fd78cee16827eac555042e15ba0fcc1f904f53f4e09384df0a7e06744db84b2851309941444fbb94c6133c5334fb380fe055a1f4c43305aa0fa2607c27f06f9300e7d98c0f0a06300a7d9c5010a0e30027d1c6b503493e7e7cf913b050244ba362c6c523623eec141913e8d8b1b1413f82851f651b167d1828122611066219803b0d8a10627e8c0c705b91dd61ab8b6088471dd40d042d5a5ba0b54140842293bb00cc4ee4fcb81f204ca362d2dd0d893f16990803a9f733c7c8e1824f2301065e0cb815e9a1f13046874fad8cee3e5c32e4f7d94fa2a241ab8a989abb3df476f8d5d22393eae10085409f2f0bc47cb478180aa1e027ccc1c502b9361e32f8d869f0f2d0c59e851116653df67c38f7c9f2f0bcc01c4f9588ea125a7c9d1d31e5a093c8c9487381fe21ca42dc06310b53e4628385349f1f46048a4824b1e3d3e2608581549f0f09541248ef092bf25a44af851112993e1679191c7049e46127bfd24d0072048c2594f7da2da3574784487185ea0ea2084c06510e1041e08381090cb93dee27686929ee33dc48b682531e112e9e17582e9174d21de43b87fa9ee717f45a64f7184a2096c7784f4d8bfa35ba79dcc83099a330277cc4a11df1219643282f69e4f2e042818b8e9e2b)) (q (ReplayFast.packedGroup 6 0xc2a215c6690a221f52207c04917110f667e283a700750f5e2518d5e81c319ac6b64017850a038400b80070e7e4df4315809d0142084c28585fb0a92351a1dac46d12890b5623983ee83bb0b540ee8acb0b522b3a1cccacb14d6083c52d4397840208145cb438da00e18d216ac5c70b7216bc564422384462d7c1008af0844708241028ad683bb16f42d98ce482fb20cc06c40bf849e3eba051c0411041027e12d807c8133010403b4019872e417405f80df2062024c1bb852703ba1cbc396933d26fa135428f899b0446268c1cc8019007610cc98a82d480330ed44d186bf0d72239406f9031017e41741cb83770a4e0774397933d0e5a4df426a851f0e26266c11184b10a8614fc23a872b270211741c68399095e191c21c814f07b200649e4821d0e4e15ac0f6817d0cca0cfc2ca848b0cf20adc1278fe88033037c04f80190892026200cc0df013e053c07f933d096201641bb812106720cfc05183cf208a156c0ef80188147037c01b8871047e19941eb8595081d027e051809d136626e401e84311dc9006604986c51f3e006404cc09f007a362476e4019a6b6020c04c8019145227b45158265085e10ac26683e5225900663508431085a213c51f89e5139e153c00c865f0cd6129c3c94439870605721ecc57126fa037c1bb814f08720f6410e87270ad607b4332833f02fa165424587dd0cf33c0c78083f51e0d122e2458eec82fb05f48b7917507f23bba2cac281014626cc4ca8b391376140c7a64439848a090419192c087b34df406f83d7081e0a0415a80a3136626542ca83d9086224ea207d09f2092358c2bc43b59346239435f86b901be40c405f905d072e0ddc29381dd0e5e4cf4396937d0a3e266c11184b10a7e4e0422e8399274a12bc02c815d07060ce419f827903be07dc1da85710cf10f6606f8083213a44840d4806507b21c421ccc6bf0962150c079853f08ea1264224809f00060e641c7815c8733114ca1f840f087212e4099438d808a027c2248811008a027413e8263010628241cc838d1d7e3c3c786827301fa0e7c6888eee87330a0c13e81fd01260e6413986c507ee46ba4d1c51f13464172504d0691d520fdc83149a38d7e12c429f89a30a85275e01e809c93471164211c47506061262111c6bf20ba12c429f809304460d3c0e084229337147c35f905d096250542a1490d81fa04ca389c0bf0a3e0e5c82e84b120621c4c0ae8127067e2822389c4b1022a057419c81271336275c4e2866b1ada20343b293e713d1147e26a83770a4e02fc06f81dd0e5e1c4c9c0935b072e1afc82e84b10a8640c41f983c3082a100c83e851f024e39fc48689a30b8e28da486c5b90b5213647998af91e79147e75a8f4b20f63cda26ac6bf20ba12c421f8542892707b44c4417d81be124c01e807504a63e4c835817d2189124e7858ebf02fa3aa2245c03d00ea096c04e828122d10ed606f8273288e0ed41eb848b1db2449489083f720f9122e15b8235049e3b84753817d1d710f5e8259137214205f488d43b581be098c1cc8f0b1d7e3aa40be8eee8733011483e80751a860e641fb9172872f417435f84b10a8614fc0e28e48871b0114131890d0139088e1a781a0831f3cd427a8f2e817f417435f9047017e40c40bf8183031e12c429f845d04460e0c4538ec1030635941fb90c88617504c16c42238d7e12c429f817f08ba411c05f83f301be40c40c183b5031e11d4111805906ee149c35c839b08b2050c18581ab03b61cbc9c08713282a0e347628ec71d9212e42b484d50cf6176a1c6c05907e600f41c68ec907ee15a483f83cf006e37121c6c03d00ea43046d3824f260242ba185c3f320763a9424583fb074a368481f4223870a124a0c7c0bf208e40c435f818f029e4174258853f02fe117423a84b101e60fcc0c1941502ba07143bc8ff321923b246d88498831f1afc7f280bf07e6411c0c5818302fe40c429b818f096650544a48feb1d2a0fdc7f7418f82fe11740bf86bf208e02fc1f9903103060ed423a838d072e01641a686b70a6e03fc0c783770a4e40d411183bd06160f5c68689dd0ade41c42a8851e9a1b050c1a686b7208a15542b793c925323b1481c90c1219e0a1c85743d78a4e0ddc818817f0306063c05f90470a6e1afc1f983b508ea0e341cb834d206a088c1858143208e02fc1f9818301be40c41bb852707ae1cbc0ed8ddf0e6706b481b43d78ad60ef49c087d71b4d0c2e06f83d11d9215ac0a1848b07ae06ac00181db0e5e1cb43999381267a1c4c9be876120fe0fdc25c8d0d1d7e3ae4761813509aa0a1415c80a106163d3416c507f9d8e430c41090a4a0e303dc08183d6a08b00e419c83008447016407f83f301be0ddc1e78037006200d41d28223067e050c24581ab03b61cbc9c08da70bb63b2281ad047017e0fcc818818308ea14dc1dd83c9067e176c7649035208a0fec94c90d6a08b4a6486c503587e61f5c7624ec9a06a0fdc1fa8ec8a06b3b1c1fc90de87af037c041848b00c206ac0ed872f0c8e4e0499e81331b4e12e41eb90d121860ae41b14da79d8a428c860803d1043095403a448b9d4a40ec1fb9038871b0e3424943b589160ed2249c6b908b2204205fc4930d6e411c35f905d096214fc05f8397038e392205fc52706ee037c818905d096241c4823849308b21adc35f853f08ea060c0bf80f30932) (q (ReplayFast.packedGroup 6 0x1fd47a8490b9ebe051c0a58e7907ee3da2481c1471ebd161e592901c8b07161c2c148ff880e0a62052c351014a069247ac4b315ee2d42470cc5d18460d5c5f748d397d6316c1ab8c1e916f2c4c57a8357160922b607181d491132224141827f1ef122267ba828120951ce60d584b9026912f625e8738890312040b7488388de1d323c8c5090f2121f600a83dc90df21bc8a5918504963c8a437c86f04a6093476f486fa23a096477840bf817e21bc74382511d0521be129825b1f4d02fe7de80bf1d211cc67b88f848dbf2ca46bb8ed68c472d74577820f17c510e621c87310c461b7c21c87310c463b72429cc0d17ae0d5c623483394c2292c54947318872095c12c824d1ddd1b7e1288ed88dab03bc343c04f00fd0abe2fb8e54804b2cec01242318d461a7c482417da49e4aac924408184ca0244045808f011a026c7d88f830862059c48240258d0e00944ae896701020094343817d055e259c4ae85010d420344067808b011a14841188fc921b6399429881831ad6214a157c0d1018e126a0bec02507920efc4b985bb12550206288894a804b0204068803102de034401880812532393406784f701161acc2d384e10ce61a6435a808101a20094063801d011e00bc19e82e502fa0abc10d8893116e1cc4204886e8d0f0204068803113264a64273816e8757182c93443018c9e19642cd42318be6260a0c7c509075502060c780c713260c0436f808105ca22f2040c89304620c0406382dd04b2096c02f80910116020400e808f005e023410d8687226a44ec85091391f3644a41208321063611941cf83f901ba15c4825913707be06c415f86d48dbf08c433a85a70d6a1b7a118c23111251cc606382e50c451a1e063801d005e0b7410d86228463256c1808025019e0344063817d04a61a1c1b98091011e023411890a722c6458427a88ff121e0d5c47042318602009406780d1018e05f412986871a9a02341b9895900be02440458081046242c48578f81206642b423383f901ba130415f86d511bd08c66a68301019e0dcc129802501a2031c0be80910462462c82b918909ea130449c4687819e0dcc047808d22ce464411890b68603169c458830111aa1a1a311c25304b6096488d44378c1223920c7c73110fa10dc0c785a7125e19d495385a7106622c406886231106181c4694883805e090406880c70936220c444891305ae3c42441c8ad11063bea469c3c11a6d22b62ba8573232d220e2bb8f3890fb1cc421b80c70b4e0b94458892e8e6310dc0c785a714621b0a21bc5a7086e1a1c69e8731019e0dd2437c08b011e217642e886f1d0209fc743486f85020a0c76e453b8a1214ea398c731031d21663ff85a28e6321bc485808b011e23d41ab887d116e182415482af11a607f41a888590e62059c4b1487d86ae262c0478265235a0b3c449486f923a022c04788950c120d341574437818e009406780d102fa18942cf418f831e28fc06880cf004a031c0be887d0b4e21bc21b487d8ce610da0c7c18f0b4e28fc419c675018e007403f84ed1611063e0c7843791062602118c3451215063e4ad8437106615c40c780cf012228c41ba82ff120608c479f84c110fa16f44a04231811a22b42f48f4f04623b2a456c08f011a22b475e4903911616f44b7486f81a235fa21bc95b086d1eae0c181d6886f10dc41980d1019e00b42d3813f0cee0cac6bf44378ae2063c048808b011a3a9473d8eb31d5a13d423581b5073e21bc21b87ab0f5a4d6c38f83e512f212d474984b11d6121be75980911d5a023475284f51d5e257406880c70062007422483cf09ce126a419ca3f0b4e21bc33980d1106635fa118c1b101fa1304118874090df19cc063808b003a023c01785a711620cf434a86b30d6a0b94157821f10de3bfc00e802f0442023c04689771216224c46982091d720d1476d48ad81fa04dc782486f8116023c154886f0b7a25bc4568265120521be445894d04ca21ba51fcd4f12e521767428edb050a3bf20c7ca6b031e21744adc0d1019e149242ec08d1d8a0244567418f811a3b140478f0101223cbc06880cf0b4e19cc42e86950d7618942918f39031e256a42ec08b018e0074047802f0b4e28fc45882211dc6217456bc2e5055121760458e89011e3c041418fd110ba095c7864a3f8ae20c04017823f1de6007451f808f1e02093456b93710f452b5e0478f0103ca0234762808b1d12033c141874b1bcd29ae53588838b5216cc4414acf831e25724adc5e912b529ae444801d005e0904779824d147f08847714a3181a21892515c037006a0bd2504c69f0bee142c2f549e58bea36524e7cdfd117526ee35485498b8215224dcc127175926ce70a8ebb198d268e15880eb0159266e7098a310a0a331a4cac69f0be6382217cc2ed022e0be24a2c5090bd508de0f0824b046d24ee3358d271b85213e5338b91040a2b8a410ccc91bf22cfa17bc64505ed204698387b88fbb17ec58d45958c0616523eac2b704691ece22d89d48f2717d46eb472d81da03a421243378cee0cda389c2eb04ca0d2a362c6110c5d19e61ab924906fa09846e043b387664c822cac20f1635153e01087b28a93082458d45338c1215ba28fcc2b0acd13567cb8df0891716c46924439887214cc77544398872093c12591428873449c12a9174885f038c87d442d83d22622185c0a304aa) (ReplayFast.packedGroup 6 0x77c0f48f5b1eae1d9c3a58d571eb904264ac800681a7001c06980cf1a6601047ab81e9048208fc33b8329027a25ca04cc9411ec1001e003890f0131001e7aa8f5102ae39e400880e302763dbc00381e91eae010403a86e1023e04cc0848bec8267069c0df8597188204ca09dce7901c600440d3890303ea04ec000800300821b3c7ab82bb05823d74a1b8f5a827700440fa80e3034e04ec03a800d1a3904ee02f8011034e038c0fa875f26663d4c16381bf1ec1026603980111a66056418b8323013225741d7800715163dbc7b68361152102660ac8f691ea23d540088f63097202647b5852b259614f4559409980e60c6c008943b03823d4c7b08f5b068a2a02039c011203208fc4ae8f6300e63d447af81531ed212e47aa8a7503ea09ca039cf5b038606f40e281491ec23d4c7b58f69068a12d454040158e2e1e841f14011876639e40088d19048a3d5c12a89791eba3d4403988271ecd004609d8f6d1cf2017c0d380cb0b16163c2c68f6f1ec611b40088f51038606f47b08f531eaa0b1c04280e3288a4dbc00a823f2032077c7ad874b04fa0b441708f5c802b034c0678d33047a25e4194813d12e63d5a008c13b1eda162c7b7858f1ec611b473c809900223dac0e38014813339e4065823f03d23d5c12a8f5d05ca01ce73c8f5f04aa3d741c3801581323d52008cf6309823dbc2b881a705fe04d438b87a1083e0f940398011002a1b3c16382c112963d8209dce7904b23d5c7af87ff06420c6c09d40078482162c7fa8f63000e340a09dcf5102123d52003cf6d047e04ec7a8800709823dac0e38f55121e0422003c23f02763d447b682ff048215c40d381350e2e4a543d086e7121e39e41fc807b000e0f82681c2410b163db47fa8f63047e0bfc2b881a71ed20fd409d8f51097204d438b92950f421b9c1f0800700f63d9c610d2cb1cf12fb69aa8f6c927305bc7b1490388da11a47b18f671eca220e20584ee883f13041f141f58c1e0bfc065823f203209140f48f5b1eae021c16081f51106107c73c41f585fe40647ad82c1010e08fc0f48f57048a07d41d9d2cb1ecd07d673c81090e9a3db4236858f1ec502660848f6d1cf2038c7b081a700be34cc1d982ff0ffe08fc80c82451eae07d40f98f5b0b1e16342c5865d1ec63dbc236890327020264428c3f7095a3da21d9c1091eda39e40718f6101ae34cc7af93551ede0ecc7b1858f10a10ece0d382c708da0ecc2608f6b03823d4c62080850d9d0ece6de8bed010e00447ad83e50ae2347a1b2c1e918410c2e08f893882130424139d3c31edd044673c8f6106f20ae407187ff1eae0c2c13e827f04e63d6a084ca911cf2038c1b28f5303823dac6818f6101a6033c69983b304b23d5c7af81e90ffe042468c8323062e3d8c2c9865d022225ca1d9cf6b08de0ecc17f87ff1eae1d342ccd019010e3d6a1d9cf6101c6069c99681651fe1042607181a701960fe4260846b02120ae415f8f5d1eb60a3417043659a06069c73c808507663d8c2b9846d07f24cac1b2825903d23d5a1d9c0851a06035c73c8d331a1a00dc0f48f5702de09642cc874d258211a41d98f649a1b340c73c836508d23d9c7b283ad01ae100c94c436581fa02140d383649a0739e405b82c1058e0aec7ad8f611eba07c40e181bf1ea23d4ca1b8f57008209643af8ce585fe08fa664c06d198f009406c4883838e3d544418f6a883f008403f841f08123d8a20fc02100fe0fcc0f88f5b1ede0b0411e80330ae211b466383e3083e2fdc7a8441f9eaa04b40d58dbd01ce3d747b3841f104e0e1c0ac4cc780662fdc7a88cc70982071c7b54cc79ea213047b5802f0052256e06c84751ecd165e0f48f57005e00a4663859712ae256c7b14cc7806e00bc01484811ec6130425c8f6b1ed220140e38b2509e203d2611c2b518232c947ae4bf7838604fa5cbc02517123d845cb894b92963d6a5c4c2b9058e2e225cbc2b505822e267ae8f6f01e611dc98b481f87f2094c2bb881e967740647ad436181de0d847af4a918c5a3d72436c3f310d91f06006800f0f810cae7a8832b1ec1255e4ab8a911cf1255e2cb8f630b163db42b880db019a010412c89571eca0e9c7b3845108812ca696f8078964b03cc7b349638982258a582c3f301b63d9c078840d1cf2027c7b64acf9ebe4c047ab4a9181e23d9a545c4110b1e2fdc1f54a6b80ce03bc06c4a3f85fe0cac2bc8f5094633d6c4c9c28d05bd262e0bf8174930706b415c87109207021c15f935e885310a4481898182963d7a214c14908511b4615b82bd1eba50cc7ad44f188ee33ca214cd331ece10a47b08327065e13c43688f6289e30ebc278490382be0c747b08f6708533d5409d80691ed210a406380f301e23d7473c815f06f20c8419c833d1eb2093c54b8a8d099613345489257151510a609d80691a66240c0af8325063210a47b183af08061f5a214c46308ca10a47b24979849625de7af83211eb125ce1d48c1092df3d7c4b3c3211ea1258e09f8f5092bb2574010840900fd25760668409006e4a624adc8051ba51b4623586d11ed525661908f5e929b1ffc7ab494ba032250618d8f5e927315e47a9419b810e066a497c1a7035e340c7b542e384721d5498d800105c524ae25d891d8c5a3db2489c2510492093c7b68f571cf212ec7b3490f82a63d7a368c4651eca3d9c04886d08feb)))) (q (q (ReplayFast.packedGroup 6 0x18947b74111818a0a647b740c5836a3d8c0888f590afa02e47a880070386031406981371eba0c1c7b0811385423d7a062c1b51ec611b40888f5901723d440d8808500c202649f692d902263d7448980c5030e39e4180c0052665044e05c8f5102223d640898f5f060e3d840e180070541070e0da8f6308da04447ac857d01723d440d88085013203dc17f86cf026f06d47b180b91ea203dc013802d000e036c06c8f6708ea11c47b581371ec904460198241006604444a0823e822304447b681c301a63d744528344838704447b6858b1ede043c089c1b51ec611b405c8f51010a06c407b80990d9d04460b081b51ec602e47a88027005a001c2d38113051a0c0423180d91ece070c07980f11eaa1b847ae811f0af20bfc0884301817206d40b085a702260a347a881b1010a3d8c030809901ee001c1b19295021e1cd41b48f6a82273f7c180859b0cae044a150c38706e506d60da827388e63d9a0dac0352532100c7b3419b800e05c62428f66821f00cc67240c581a615f41508f5712563d9a05cc10f01723d9401a9320817306d47b183291ede11a40b8802d004e001c08780d901b602e47b080c51eb2042c7a98099006a05bc2b8819b04e506d61948f6f018a3d642be81b48653043c31241b582e200b40138007021e036406d80c51eb2042c7a9809908ca06d40d48f54836b242c7fc419b810a06d43aa82ff06e905c60168027000e043c06c80b91ec203147ac89131eba3d7c18e83871e29043e05c8f61018a3d6408789131eba206c7af410f9ece05c40878f5b08c6033405c8f61018a3d640858f53013200b4239880108ea3d8c7b78f6b0afa06d40cd417181723d840628f5902160a347b3817106520d160398e7886533d4c7b384711eca11d47b584f508e63dbc7aa80e71eba0ca4452859e86533d647b384731ec615f455d417192263d744268f5e821f00cc13d40b982163d4c07b803301720ca438f810f090611f47b58f6502e20d14160410f81720a340858f53018a3d64087810d005a00cc699835d0ae20ec42c18f631eda0d8416081b3013200d40cd846526423d921b0c00704a2094c7ae8a6b1cf10d7631380b8865300d4086810f01721b9c0858f530366021404c80c51eb2018c1468363005a009c003846301b20ca47b5874300663d9c37780f11eba39e412786270ae21e8c16043299a6611ac7b38f6301e60ec45a78b051eb90a36013802d000e036c14c80d88173042c7a981b301ee009c0168033000e3dbc14680db01b23d9c239847508e23d8c7b58f6509ea02e43d68749058309ec7ad40b99ece11d47b584711eca13d405c871f0d5605b428b81cf1ea90a367b780c51eb200d4146857d0aea3d8c7b681a71ecd0a360858f53036603147ac8063013200cc13d8f5b03ca0d14146874b04e23d7c13e85e9028e3d9473c82c10336092c4ee8f56858300d4013802d000e118c23684411ece3d8c24387d6851b021404c936f288a11b42348f63254a3d92062c9590189070e7b380f301e23d7473c83f9013d02660e18033047e070c1468f6f058e0262146c28d053311dc7b3428d8386009c0168033000e036413d8f5b057e3d841208957159d09ce2928f6a83873d640138f67058a3dbc00384770da106fe0d78f54834f10343eb417985e237fc7074165849209447ab84bb1ed904ce0718076821310fc7b240079ece001c610401388d604247b1400780263db420a8007282a3d8a084c46f08ce3dbc1468f64800f04247b081bf1ea602147aa80e3038e3dac0e18f511882001c7ac81a708d613043d2885b1a1e4a547ae82bd0dce3d6c6a181331ead04260098f6d000e3d640d380d701960b0c0b28f51037a07147a98f6b1eaa021407181091eba09cc14c872b02f10a660038f5900c6069c68587111eca11bc2358f6f1ec61034146c3ad053109ce1bb8826821305947a88f5501c607147b580131eda001c7ac81a701ae032c1278379021205e60ed85270a56127420e8f68821305947a88f5501c606f47a98085038a3dac0038f590586018c0d3872b0c8e1c447f4846b0ae204247b14165800e3d6418382c3034e035c0658d3302ca05e409a8f531eaa070407182871ed620a47ae84b709823d7c7ab85911bca3da47b1829f0816111a0b2c0071eb20c1c16181a70e2a059496c8273049e3d741ae882684e7001c7ac8307034e363422f857b01ca3d5c7ad8f5d02670a342c84013802601ce0718f548027004c0038f5904a6069c0998f630aee0fe47fc82c31ec201cc972807c826707d47b280890026035c09984051ed104ce0038f5904a604cc7b583fb00fa1b849c0811f17ba3d840e181bf1ea23d4c25b8c410f5d07d620184ee827b07dc13d4013800e3d6412980d7019602e40998f6b08ce3d9443680b902663dac2358f63002604ee370807c8267001c7ac81a7038a071c7a88d8d1ec1004e98d811f0186001c7ac81330ae208d411c801302763d441838f61038e3d547b5873b08ce12dc7b284ef08163da209dc0d7038a3dac2338f65075a4c82099c0b9000e3d640d381331ec204247b581c51b1a3d42099c1c71ed6042623384791ec9034e0738f5480e7069c0e181bf038e3d4462087991ed5004607280a2800f001c0088e7912b201ca008c0d3000e3d5407181bd1ea6070c7b08011019601d437086e9273e1d84084823f2032) (q (ReplayFast.packedGroup 6 0xc406d80cd076639e46998f6701e63d540af8f5d06420c7419283191eb23d8474d824f056e06b42b882e280633d9c04c8f6300da001c2398031198e004a018c11101323d8c09b803080e706ac7aa403181823d947b780991ec611cc003806d0222034c9fa8f5b0bd200c47ac81e5017201cc15b83b31cf2093c01387a30e7e4dbc9ff82710932112421d81690225034e0608f650112034c04c8f63022204de2b882d481a702e403980311eb20adc1d98e79049e034c02f813682233dbc04c8f6300e6103448e40c181323d8c1d68473000e33240d38f6c81733d9c04c8f6301723dbc23481f51ec902e609d8f6b00e600c47ac82b701a60ecc73c824f018204447b080991ec601b405c8804827702647b1806d000e119c7b392c91ec90306013800702c9026601380070276030404c8165885204fa09dc0311eb23d9c05e83b31cf201cc12782b70276034c36983f71ed224bc7aa413b80623d647b380bd00e60adc1d98e79049e034c0138007013204fc17f82e2817b15f42bb80131edd02667b3807300623d6415b83b31cf2093c0698f51017a15c409d8f6f00260ca423580991ed504ee1d98e7900e600c47ac8f511ece0adc12780d3076a11b40e183f307ee13047b48f6b0a6e4a0205ec07300623d6415b83b31cf2093c069805f017a3dbc2be846d12fe04de1808224817b3d9c03980311eb20adc1d98e79002615dc3a886291ec900c6035807301a60ecc73c805f000e34cc7b392c91eca02240188f63017a11941cf825b04aa3db40098f571ebe3dbc68c93010ffe0c8418b8323057615c42c28f611ea219740db935f26b621441ef40319ece01ac003847301b200c40128f6d0b1e103442140bd9ece01ac00380bd1ed611d49fa80d91eb600940098164817b3d9c03983b31cf202f41fc80131ede06fc15d839f08ca022406983b31cf2017c013800726be4d6c09b8741058a0f9209bc2bb01a60ecc73c805f13c61b842b88d1901463d5a05ec46501123d9c035807301a60ecc73c817100263dbc15d8137265602f42b88041053104de1d98e7903763d8409b813a82e301cc1d98e79000e009406c84771ede15cc15d81bf0ea105967b785e9111501ce7ae80731eda05c47b382e5082a126422c816482e30b8423183b31cf2017c013800704fa05c435b82e505260a7c7ad8f57010e078c7af83871eaa06947b080e3035a0afc9f687530e9608e20b8c2e502cb34cc1c78f5e821f08b403cc61115a501ce1d98e79004e001c01280730ae20a840878f5902ca34641608f57008209cc7b1857307f23dbc03c847d09061b847b28f6b260e237c7af84c112ce258a087c073004a001c2ba85771ede0ab47b1407b846e010459440739ebe01eca2783b31cf201ac7ac825300d201cc7b082c3022101ee01283b31cf2009c699807b04a609647ac8f571ebe1ffc0f48323062e25ca03dc28d1ede0094003807b02e23d6203dc28d1ede00941d98e79000e4c5c231819b1ec60fe47b3847108ea2e5c7b28f6b073e043c3d086eb030e1ffc7ab804100f5061e1d98e7901120fe40c380732655066e012819a86574b0412042c592de258a0b8c0d9058a00941d98e79000e118c160832902e23d8a194c3f90da50b061d98344851b009414642a1876639e412982591eb20a6668c8f56851b001c0628f66847305d47a94187837206ec1954165800e2c9498b41119ea206dc3fa4013822203c473c81871eba3db423b8f5f26463d6412782b701a605942b880131ed2107434885db0ad63d5c0f0823526361b8405140139eda16247b18571022203c473c81871eba11dc9918f59049e0adc7aa80d30c1e34bc698828d00fa3fa43ca86e10dd2191c060801326361d841608f6b04720ddc1bc82ff13de3d820b2c4770c4d044623b8f6d000e0a840c38f5d056e3db40b28f5f1eaa034c23b82991ed21074348849d0bb214dc2b885891ed63d8c00981af022213040a58f5085333db40c38f5d02ca221c73c8477051a105414c42c185b217fc0ed852d1a910a6623b800710ea21cc06c416588ee001c14c8f59049e059473c42a19eb20a662c58722851b0fdc7b18589104906d61d288fe830f3db423b8d3301e6105424c8f5f01e6209c1c7860b05c104dea1d8f5b08d217a438681370ae2187209bc11f004e001c1228b31147e3d4a089cb311ea5043e1fc8bf8821306bc685401388d63d8c206801281ef02647b5846b1ec6119c7b283ad08c620ac0968156818b03cc9e640b9804e00bc00e8031012200947b28f6d08ca3d8c2c4840d1a41026623180070a4604b46e74027800e00b40138035036a3d8c0628f530132118c23584651ed63d947b3844109120c3204cc10f1ed6044c0da8f6301723d440038f6708ea3d540d58099097233cc7b4409981723d4404c80f703ce02240844113804e00b400380db12b5043e0898f590066043c0c381370ae209020c3c1b51ec603dc05c8f51021e06e42608099129e4e52087c113021e3d62089c0b91ea2061c18381131ec1061e0da8f63030e3dbc2be80b91ea206e4260809901ee04dc3e0939482270a647ae800705fe044a0c3c0b91ea206e40da8f630982026407b828d03ce00d40c3429981723d440dc81b51ec6130404c80f701a6079c01980870581070e2be89130221061e0448f6508fa4c82088c79f1f820f92062c111018a) (ReplayFast.packedGroup 6 0x167e359854288bb26dc22e84b28b3312d425b90728b2f193c32c859c8b1b2d4c5a485f919d11616300887e8b07061c2d2457b82ce117a2b3c6610bf634ea2b1c6610f2514b615d882d25a1145e16b87d08a2b19ac44e44fb8cce16d433f44f18b9e168a26ad149238609248c0448f86820562244c08b0551121e2f98b9c890b17d42a444838bf608ca23ec47d0e5d0d2627d834888fb4cf41924447888e27fa23cc0dd0fb111a63ba8b6288bf0d5c1a4444d8b722c6a223c35713cd11161758209075911063358bcc88770b0c15f915e821b04345fb442f8242251a214c68110261b342e283fc883f04e426a432983520ca220ec1a91259102e0e384f0880b06ac09a42898bf20a221ebc50307ad0fc61a78d4487d3093c68443e58d7e3f9216ec0f305b90f8698a83e887bb039421743b581ba41f21d9c18110a90dae19c836a876303b43d9429583d60a521d7c34d1fc50eb62fa8ca08717198c50a43878ce634521c2c1051f110dd62fc8ccc86d3141c226436785e2383a1b0c4ef282a11821aec4030f790d1602b92b68653037c3d5432583622432140c28113ad0c8e1c2838b0d7104ae326877e824704ac09183d4863f07443c8431989ca4b0a18ac67310b23552185c5090bc50c06065852285c70cf410842c58bfa18ba160c23d03f50af626e9020856f3fcc09f42ad89ba3fcc150c8f1100612ca05dc6bf069e202405d429989be2bda146ccf50cfd0a0e1ab834903021452108c5d11c79045e2ff8e76808b150c9658156802f09240f08063050a0114041873f002e4df431585dd04c6028410882ed0a1617f408b87c884ff18144a24273810e4eca0cdc19b11123dda117c5b3091d07960f2822e84e3103c0aa42398cd608de32f93b0846b07441374233841207d633185e70c321b2c37e81f4844b180c10787e10eca07d617b856083870f4c0ce41bf8356075a0ddc2eb10c9069e2c582448337024c4449049050a41820c3c3af253105c6235852b096a0f7440884d282d30d5c619416580be0d9a0adc5e30c7a157a09dc6010bee33aa07ac20901ea0bf209bc13702763b4412590ec827709541248ece826f438c766824f21c1044e27686750d31044631e926081ef0d440cf40f59136158a069c2091581030e02b804d02b500160028fbd1f4a09fc7db40c18d661adc1c940bd8bf6336a05dc6bf069e0e5205cc60b0931027e03580c081331f0c71d4031882612ca007c2550801003666586a11972128c332865f001a202c33b8be717260ba42ef880d0fc2003c3fe87b10062336c2fd85b9004e159a018c3c3079231e464b8c9f0b8a17f4317844b0bca337a013c209158d004e2df8566801f203c006c67717ce1934769924e800f071c2914005800a46cc1419142800b0a1414091328003001417f80071eb200040188c23167500160038f5901323d441d98e79000200c406d802701723d7407a82bb056a0ae40028f6f1eb63d847b1801303e20fe404f800d06161b82006ccff014a09e2003cf5f01323d441d98e790062036c0068f57008200041618f61056e3d741c382bd1eb6001c01382df051e003c03982ff0ebe3d4c0d28cfe80e70d043488156801f00c400082b71eba0b0c7b083871eda3c541d98e790062036c0068f571a861b8498d800105863d8406180cd1a660bfc18f8315046e207c1d485711271003600082c31ec20adc7ae8387057a28c2003c001076639e40038f59056e0b0c15e824b1eba3d847ad8f571ebe0e1c4c94007800200c40638007001e3d845c48f66800b000415c8f61056a3d6c15d8f6f056e3d644a08444800300041d980b9006203d404c80f71ea1000600680011eb20014007c94100620ecc73c87ff1eae0954608400581323d4403980011eb2001404c8f510062036c1d98e7900be4ccc00180410d9e3d5c17f87fe800b021ca1d8f5a8003003c04c8f510062036c1d98e7900be34bc69880b91eba02ec1bb80010dc21b9c37486470ec23d5416c81ab115a076c2ff87110a1202144a94001801e00c406d83b31cf201d405e8001000902ee007800d01323d4405d8073000902f604c80731ea1001605c8f5d001e02647a8803101b603341d98e7900be1c449af933310b61b849d2800500fa08d41f983db0ae20fbc7b140bb81323d4401880db076639e404280bb1ea60fc4973400f80620ecc05e8e78801b00c4608800d076639e40078255049e044c7ab81e91eb1003e01880db076639e404c8f511ec206dc0078d8d1eb1003e00683b31cf2003c020894c801f02647a88f61036e0ecc73c805f0062036c999800d1ec202647a880870002003c7ad80d31eae07ac08981110dc24c6c09b87ff1eb104de183823282270ecc73c824f047e3d62088c03101b60ecc03a8e7881a7003404c8f511ec20ecc73c825501a63d64183886a81a71664006c00d1ec1028e09892e5014500360188c1101a602147a9800d05fe02647a883b31cf2009c0038f5506f2262ca0840d385fe02647a881b70062036c1d98e7900be1c449af872b267a02647a881b700620ecc73c8027000e3d9c0798f551eba15e41bc8f53131622b2060c1e912e502f61278c108133009c003813f12ee02647b180c1017a3d9a060c0b91eba0adc1d98e79049e02647b18027000e04fc214803101b6242c36940b9964a00c204cc981004e001c09f842905fe))) (q (ReplayFast.packedGroup 6 0x392a025c04b1b311eb651c8b4b013632923d5c05503490f8605a83e0855f059c15747a38a0e2e4a3cfc19b06091e6601d831b02d515661d28e408777156425983bb083d15661e5819a8aaf15642ab41238cae048c25945578cae155c20f84b2830f11cc0c34795838e0362393c5b90e4d1e4e1db841e85e70bcc7f047918bfa19923bfc507077e2ab23bac1fd0e811c9e2e38acc8dbb1c9c36e8a028ecf0b241c641a1815206823aac39119091d4e26f873e872331fc5bb85fb0a922a9a05dcd5901760e420b4c73b02d22ec239fc1a5033e23b4969815682d31cec0b48bf28e772ffc1ab8bc08e6b140c6334193832613fa399c19b09651c9e282850b18c91b762818a008c5727a42848bfa8bbf177c285850918cd177e50285071401173e2fd85f318f514c628885308b0734ac2a9c115175910ae280842a8a1f2dc45b940a386a2028a286ca2b030d122e32b865b0b05120e07b878088af3f4c14c812709be150c29f805508b626dc19b40eb8cd208da058c0eb0161000e001862a885f000c2ef434580060d1220fc003085d0f56001841e8247000c09140bb800602ea1dcc00307a90df60018972818b000c062430580063eb217dc0030aa50bbe0018f7e84f3000c7cb42338006115a0edc003077106c600193f481b3000c06c4039800600e20cdc0032499063e3f787ea830b16f4241416d85de117c1ab86dd1a820dfc07e818502da040428641378c162e8207fc35724d503561ab818e819326ec24140a38c1602a4158406d8d3e320a035c5d90add01a607280a280cf35d42e28cd10589000e0018233067e1cfa02ec54b0915000e001888d00ba1cd4439405d84660174474833910e6045443088690cd60ba41e188810b722272014d1f1230215f49044003800600a4494402b8be639aa014c0031242000c334802b0466019c39d904f0672045407f88bf11b20ba42e3889c8037456c7a4824b2349000e015823300060ce400182330d7e0c140358067003600a4036834d0d721824034873280db03240358067003600a4170821b1ab901a67ff80d500da01ac033829f0c4a21bc7fb85d480071d544778003107201a447188ef11721dfc10482fa80d308cc1a785c70d7e0c14064801b00521ae4304860705c2225c05788eb04f20b447ec837d0e4e239c2e7800480071d54001806911de08cc1a686bf060a22e41a188db0bfa152435c860911c501a63b3875280070324035806705c2143c6ae806b00ce0324170850f0eea006c0bf80ab0eaa08cc35f852707e60c1403480290d72403c1c18279026e06c43c8823306ee01a4033885d0336038c81e81db000640423c8c2330672225a3bfc4e911d11dd635b80c905c21d5411986bf073623cc3b3c33904651d7e335838c8eab13a44748115131e038440687651a56233a3a9c4e900b91bfe95384dd0dfd16be2d7837c8ea318249344749a44646542bb92148e870d5c6079248866f067c4e6819c84672244119891905ae171c19b897d06fa261a119c73f04660cf44c7437d8cce1d0a19bcd9b046619dc19b85cf1ab50cde39f8233066e0cf448c837d12e222042e382d71bb619a449f437d9232224416b88910e7e08cc19b833d12321d24466820906fa1e2c17bc7e10eca0bdc49b474980d6019c06482e50052006c11088910872169c48c8891066e17ec2a48f1311850cde448891905ae01ac119867700da01a41aa83370cb216943078d9b1fae173c2d3873f067a1d4446688c7118617ec3a44751846601b403483550052006c6cd8fd70b9e088406482e5005613a44ba82092272412c43d913e8e9319a414642338466366a3a1c5f30c220a32332c6a11fcd08ce1e18d51046518f6332907684670f0c119873f068220c4015451585d21452119c73f019201ac03382e50466169c21c88810b520d043a48884846723cc3a8806700d21cfc2718157022a0d043a4823301920b9403588450e86231c498888112da0ba43a9850b1bba1f22119c75111e61cfc034806709c6055c08a83410e9208ca07ac54501e908ce3a98233106a212c5d1882e84671d542af8d930c7a24cc44288c90a1608ca3aac9190fce1f8437e87fb1a5618d416b88608ea717ec2fe89308ea301a403384e3024e055a3a4c5d11b011d0e48c82d711011d061a880a90c160aca39fcd9b00d2019c271815c8e77019c0348d9b09d2057239ac4db00551cce1108d5c8e4717cc362470d89824242377c2551ded1bae33290748da7196432786550cb625442d046d19c2e2d3218cc67506311b3e11786c90c61184e309862e8c57041c25783448c3b15540f4856e8a732084427447b9ce22e4a1b2c3650b7214e21b2c47b0a7216f4552400b801600ea09ac04d0c3a01fc06687b7009a187403f88d7009a34640f4823f06ca18aa00ac4b9002a04d2361c08301123e2a1f1c46d07c51aae3348dae8d03311c16b8ab68ccb199426084b7241d199690884b9243918ae0f486c3044118a652d82d3152d187602681e90786088200ac46d0029181602682208bcb141c6f9430187663f6c2da41b7819a0c020d9cf450c5a3c420d8c1b3036206ac0db9098836717940d481b320811796399902e8bbf023c94445dd81ca017c15d846d2665111e06580d70939018e22389f080c30184031905e8b7f37345368207840a081a2dac03f01c601d20e4c05b0391) (q (ReplayFast.packedGroup 6 0xba4405876f0eee20041ab845f02fa22b418880fd03c6084c25e811c803f167c097842b003e184c335859f0d3e0dd441083bf0722133450e8505195d184e2cf8742803f19ac33d8127003e0e442668cf7197910ae335859f0cfe20343f0869f19ee207c1df85f310de08da097c42b0fd610ac097867b06be19ac2eec86113290d7e093801f068504be215869f06260d7c708859f047219ac33f880b0ede204c36d86e5101a1ddc445881b077e0e44309885b00ba22ac5728aff05d224ec6ce830f1c6e04bc6fa442b8b3e21721afc59f10ba0d7c5c88b8508562e2a1afc31306be17cc74c435f8626167c42e869f112222341df83910be619ac33f880d0eca34ac49d804705d2202c3b788130db61b346db8845025e0d7c517850519890d7e44d88471c6e0ff431785dd080104be1af812f06212246335867f101a1d9434f85830be6378c6db48759a563be457e481f903e31b465a481f899a31fa40dc81b1002207a42ec66b139d0c4e42e83130b3e0f0c335867f101a21d41e48891099a2d9c4fb86c318692246335867f101e203432f85f3112222e45048505186d22e64fa866513f122462f9869f1ce5222628582388faf137c3eb487596ca27cc36183c918512176189859f10ea19ac67b8c43185e2174266899490eb19ac2cf867f101a0efc67b8b6913f61b0c61d48558be617aa3f2c69f06eb17cc11b431386260dd43ddc7bb091f1ad422b43758b3e0c4c093867b003e0d0c1ba848f099a0e42247c66b024e19ec00f83430cfa20343f0876510a90d0e1a881a5014e2eb44658298803f13a42478bf5033e067435a83430a7e150c0e289cd003e04fa3ddc12709be0f0c0cf8bf5079a398c7d947038fca1c0a189c66b0b3e0c4c5de87bb1ae50c4e18983c90d3e19ac2f98c391c110c4e2cf866b10ea0e442cf87430be6167c335867d101a1d945b48dc31a56011c17489111886202c3b788130db61b943668889080210a43178635002209542ee86e1025e4c6c69c831290eb31f43ddc7e10f8a22ec1df83c31876314462187bb1895214634f88508f671a7c59689b10a0a22421bacb67160e0dd462147438cd633da2a3cdc30b3e151c4568e3b10e9151e52c874315090c2e1048dc283331a0c407869f0cbe0c2c73587b3033229dc44d89988333151c2fa8209033122b63358dc31bb6092473a4243806e090a451c2d1160d226e2848e6a90ab21545498b0b1c762da242acd7d040b292c419820515b117e62cf865f0bf217ac3d988550b2a0c2a44bc5050a062862448c5f30bc522362cf8c990e7a08e2185c9bf06162d72445cb2f1146302a417c82f141d222602e8c42906b137c41a46c38cc62822140c0dd0501044631b81108857132c2154327810a1b0a086c327021917be34f85ee82b719840ad46a580be4cca0b2c0e502c90c562e6831482231a94088488581ce260a03dc24b00f522061e988f4906f1a8c41b405d8cda017243fc59f17d21654579487b8bf617cc5f4487586ae2c021bac2e906e921ce3f088ba90df26cc45d8de290db126410a4869895e1972432cbcd0a16279a430ca390a0a333a42ec9fb0a0a312a42dc66b0cfa216640986db249521564d6850915dd21463558236909f14142858c928813197c2f182370e4218e4334866b0abe2f4a091caf70246193420485a0909b136c41a484b824e03da422ccb50a122872421c50b14711dfe3bf8ac290731acc35a82aa906b049c35f85432596413a418c29d179d20260ae880917ed20963358a74904320942858820905f140450848298cd626523d9cbe30a1227822cfc7b30b3d20464ca8cea9013057c081815c8b2f196c32789510b2d20160cd879389c61e4c25948038a82370c5d447eb90062faa3decb2b0a0e2d0a39acc3f06ae302230ac6150a12142c5e245e58bca2aac284899c8bf317e457885f515e517e62fc860317d119662fc8cea8c2b276428389de8b471a7c5f8459f8c2a00942e2859f100a169c7ea85510a660ef41e6819b0f7a07f473688111b52171c32c459f8b8a0e442cf85c507220f2439a85a28b3f167c41447358fd61cd463845a38b4619ac2e2880900da171c32c8e08905317141c883c90dba20a2415c115280120a62e285a3163a17145bb85c500da197c40486190dfa38ec55345a38b8a20422cfc551004a169c26f859f05320ef42d183cd0c9a0bbc0f48e428b3f137c093859e904b28942818a1290431414648481f9646141c59f481b982e141c602459f8d6e167c3c081a490231e6474b48098be617fc58c48058cf60d92401cc5b19d62d2c60f880184ca05f202bc05300ae06923fec5511aaa1fd61d28e428fd7141c28085c518c91f461de87d08fb3066c3de43898712470a3ebd02302bd1ece1e18726806b00dc01a47998e4e1e641e1861483b71a7c5694035806a076a30ac5c50c291e6639383c30e4e154433b80250b4e1ecc7ea8533077a0f2472187d1026a109c3cc438984b63c7a1c1c38307111ece39383bd0e4e1ecc2d386af0aa219dc0128e43047a1f462a883cd0f3d1ece39385a70b46154402d867704364b343d947c387861f061e484948f7b107ca0047b38c3a390a3d8cfcd21ba060c88a41db804a076a09cc13905f5196654e84cb153d090632c864b04810cd62888cdc84830cd430e8240843f364460f4023806e008c10f47af869e) (ReplayFast.packedGroup 6 0xf9240bc5f30bfa31a42678c9a900f0d1c26686dc9003280c2668a1a8fef203c406865f0cca282463984cd1961144e74585130bd517a62fe85ff0bd22c523ebc7d7099e2dc20b4c85302d20f6c47047eb91da229415447d7970613345b947b3840224ea3bacd1f284d1db62ff85fd15f51bbe29f81c5008918a637786288eab0344063807f10da0202389c7130cb91d0e047808b018e2b5a3a0c3bf1a6e066a389c1fb03351c0e3b685428ddf0b5c377405380a620c233cc6791d45063e218818e8ddf0b4458846df950e16f460e43c78cd22092117c5ff0bf629520c7c3c7031e08ba11ac2d704691aa644d8e090a0e26ba33cc5010a0e2aa2311c2d31491184e0cd940080d750041e1865700d518362ff85fd149d17e626684cf1279143e31c850e8bd3133c59045e188b218322c1cf991a9515ee0d280af01962cc22aec5750ae646221abcc1918aa0d5c5f3454d93460aaa2a3c6bb0d2d144e2828509191d143e3308db4897b5084667445f8c22339a215d06f23d60c1c8bf442781e611d424c44099e96445c7e787f721bd0e562858dd887230e446cb8ee9049e44fa1c8d1730dde4492040c927123e23e444f883f0102248a1bac80907290d7e23a853e817f1b7c00c80be86b749148dd85e924750d1e643850514190d0e68d8b3706270c0c29e421384260c462838dee84271aa4109882f11361414647430f861e142c28189ec861f300428289ea861719a470285050a062832132c12706850666424850512a905b633484cb147500ae2fe8bca803f007c0158bf08027004c3dd802b003e004c33d835f10fe2e72009c01f00562f54015801f02da2f2c5f28bb50b3e19a4265867d101a204c3f086db03321aa41df8bbf079218d49258be905922bcc3ba80128333007c015816d17960f2400f802b17ca132c0b68bcb10f6007c0158b9d10fe154c683416d803e00ac5f28bb517aa17f42658a7a805705b400f802b0f760f24432859f0d561f920b6c16d003e2faa055c0ab0922150a0b6c6ab1d6d00ae01583c902d900ae0b6801f061e0664015801f0d3e167c341880d101e17e4188817f04ca0c2a188c6a90a022f6c3118d7884cb1ddc3b2887316be2bc45d48db30e26261413280fb068e04741ad8702833300ac0b6801f0b3e0664187c3bf1775066635489b903310c2e3f088bb17650a0e16882888057007c0b6828300560f045dd4283803e1a7c2cf828306162f8c2fa8e57046d0c2e26588510bea2f4a141c01f0d3e167c43d8e6a82db007c0f2816c8057167c34f802a82db167c00f816d0d3e0f0c5dd802a82db007c0b681e597862f620b6c01f02da1a7c2cf840882db17d42fb8bc6803f007c0b68b9d0cd6167c33f880d0eca205c382880b0ede1ddc2a38b0f1c762a520c4c08f011634fa0b6c1e50792007c0b681e5062219ac2cf867f101a1ddc3f08b9d05d2227408a880f127619ec32f83bf06160c4ca0084a114ae201c3aa8189061e157465d8c1b099a0a0a0c4c5050312117c60943138cd6167c33f88150df2266c18985fb19b2207c6d243138cd6167c33f88150df208e40368cb70626369466c43138b3e19ac0adc67f101a1f84407815a8617167c335867f101a1d9451a830b13490c465ce8c570cd6167c33f880d0eca0c2c54a41e58cd607942cf867f101a007c0b68777101e197c188884f14ae08e42fe8c930af6301a188ca170f2228a2187c59f0812056c33741e582da007c4fe8c3d0a1617f4335859f189a08da0b6c01f0cd6167c33f880d0eca05b42c18b9c82db05b400f81e50c1219ac2cf867f102e1c144068777101e0d445ce893b03fa19e465585fd0cbe199460941e5803e32ac00f866b0b3e19fc407865f0276199466a416d803e31140b68c530f76007c622816d18a619ec1af416d803e245c48a817f0cd6167c265867d1026205436d86f902da30f41e4801f18ae17ec2cf866b0cfa20343b28b9d071a0b246dc874082db3e4472d85fd058a06bc31a851305764bfa07ec08f01160ac200fc01f079205b407e801f0cd6167c0f2867f101a197c3dd83c3061e28244e484cd13890c3e5bc84cd16dd07960f283c30a1d07962678df682db007c1e4859f0626007c07e81e5061e19ac33f880d0eca34ac08a893b03fa205c382880f0d3e197c1e185f304721b7418884cd02da1eca188c609078619ec3bb86dd099a0d043eb86b50cf23032187c30f0786084a187c66b0cfe203c406869f0cbe17dc50486650472141c51142138426133c2668c888427318c2658c6683cb007c1e4831301fa007c3dd84c70b3e1a7c1098b27047219ac33f880d0eca34ac49d804705d2202c3b787770d3e197c57b84a11806361c403835708be4924187854d115a03ec0f242138b3e19ac33f880d0eee24ec0fe8609102e1c141a886790d3e300c1ba417d8bee1df20b6c66b10b219fa097c8ed114a0aca07ec01f0b3e03f409787bb079219ac33f880d0cbe274c5048b80825f03f400f83c90be619ac2cf869f16f608da07ec01f0ab619ac189859f0cfe205c382880d0eee1d9434f867b0cbe0f24097852709be1eec43a83bd084e05f46db80fd141214140b68c0081fb19ac33f880f0cbe03f450c866513d905f62f0834123f104be00f812f10520f246f6412f803e0c4c2cf83c90ab605fc07e8c03105103f649d866b0cfe20343b28d2b008e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c158802b0bb207e20aac339024e212c969815483cb04f4006834f0672049c0cf81a525a609c209ec00f001a04f40f282db13aa1a1c015c609069a0ac40478677079a0ef413c943b1c5202d401541e5964e167c52b824103ca003a09ec00f0cf604f4304834d05b617644ea8fd51fc504f6007813d03cb0f942139046801f0034007867703ca0d3c1608609055650ec19c836b024e0bcc59880f68583003400781e5069e049c44c81a5081e09fe2a88e2908321f4496e81ce83cb0034007855103ca18241a682ab056609ee4ea83bd287619dc06688d7253216920f2c59f14ae079459382419bda39aa0f2c1cd0019073e17882c0801f003c0e7867b001a17640f286b301620d3c96992ae83cb073c1a7800f0735073e33d81cf023318241a681190555073e00681cd027b2c9c2cf8ded027907361b583e51c92411a0b2c56f0ca21ae209eca571c0628ea08cc5d91faa09ea058c2410add01c62668cb880570c8c1c78330801f0ce4006c00f001a1eec2d1802b0b3e197c0f285eb101a0f0c038409b8a0e2d32038cbbb0d05003600680710cd6167c32f867f101a19e44b481db0bd5019e2f980b0802705942838501163d0036038800d0786205c3358a5702310036038800f00260d3c033866b0b3e19f4406871b04fe182452b800d0136073c08ccc971add00360078067002601c42cf827f0c1238a4335867d10161dbc1f88119039a182400983f107861a1c1a7867b055650ec21c83910bb212b4006813c84ff19ac33e880f104a197c5938b3902ca09fc58f85011add09fe2838d6e839f17cc655409b8bfa141c04d41cd8592327c2fe879a82cb2cd43328b208233194401d853306aa221c73a816b27424ff421940a78c12155417d80a7075d02c62fe8c0680cf167c335807117021e8c03340718f76003a033c7e5173900ae2f9802a801f0f0c00740478bfa18d2007c423001e2eec00784230b3e197c335867f101a011c40b8067099e01b42ef85ea80cf167c335867f101a197c2898a10808f011c21185fd0622167c335867f101a1c6c30481cd003d003e0238609003e0d341e6854d2032108c24a80670b3e1a0c40986cd001e01c45dc81650be62f2a038c00f0b3e1a0c40986cd008e182400f834d079a153480c8423092a01c403380b102320596200879b04aa093c89140b1816217cc63440b18b3e1a0c40687651b86204c3668609092a10040048255049645fc1c79170801f167c341880d0e36011c304801f069a108c00786150161003e2fe80710846003c08cc06d0bbe38b2007c0710b3e1a0c40685fd10261b343b280670cd6370c007838c80e3019c00f8047069a108c4e3807116b62d745ac9251099e203438d86090b3e02c62fe80b080e3108c3eb80470c12007c1a683cd0a9a406421184950232167c335867f102a1be440986cd138e019c0e788c116de1dc42148535080206bc2358071090e1e6c0b282552245073e02384230cd6271c00f85fd0c12167c33f880d0e3607361a6809b8ece026a08cc59f0cd619fc21189c7008e007c1a68b7d101a1c6c304859f074202c63cd82c901370acc049844e80cf011c033809b04fa108c00f83770b3e046426786830162204c40a8a7310d6266443386db0df217f47c88e5b058a18d40e681cf08de387a08cc5e500da2a6c2fe827e8163167c335867f10261b6c05882c912d218d2058c59f0cd619fc40a86f910261b6c406876500ce108c24a804701361794304801f069a0acc04988ed12d202c44ce88790c6a18bc69581191c5a14d4073882d0576348c0e686a48163167c335867f101a1c6c2f2844e8137108c2cf89a114ee2aac335867f101a1b0c562406788461794023827d003e0ddc2cf8fbb14ce217c4318a63132e297c53286830cd6205437c8f91039a073c34188150df217f43cd852d00cd011e21183c70c1a0b242cf865f008e133c03685df01363dcc5dc409b899e177c03685e90471011e2118495008e0f1c30680b10592167c35386a915de2f144ef820101363e82354c66b0cfe20343b28e3b168220ba353c3a10ebe2d721e3c59f08462c9c3688047078e125435386a88da3167c1e38047084617fc36848258cd636ec71d43c788460f1a368c68325762092306c0470846167c3068b270da21aa4414882f905e133c03685df04722bb2417c9b515de2c8428582390d422cd2414c423092a0b44100913c8d531254341880d0eca20944148e610d5239aa414c9b515de2c842858e611c591b4624a859f0cbe271c1e386d105a22b6c2678ae28c1b108c24a80470b3e131c341880d0eca183459388250d4f20a42638683101a1d9441288130db618d441786a70d53185433586a8905f131c735838b1c6209540a98d229053108c5a14825840238ec30a838a8c1b131c1e3c59f15ba271c5ef8e6a874317f45be4047808e108c30684950bca167c13f86a100da39842678ab884ff39ac11c8a77099e29c2023c59f0846131c41283c702a6167c34188130db6203430684950bca007c1bb867b0cbe20a42ec857104fe341c1c58e6b132a011c3178d230c6a039403a83a10dc2380498d90191a7237aa414c59f0c1a12542f28e691cd509fe5338bdf04fd2096306882484ff29144cb827f14c9209624a85e51c6239aa40fd1491e3e09548e144238786108a40dc2d114d9108e00f90470846) (q (ReplayFast.packedGroup 6 0x45ec2359182858b173434a42c185ae0b4c52a427f89c24ae20f2c1ed03c909ee350853084f30ef43ec42718cea07e2132c50b077e328a120c3c9000901762d8805c842717fc6948e8e83bb07742ea9142840f0b7c1034125877e123c092420786ca176c8a14205877e32520fcc6bb24a5017639186c900b907960fb854c83b3123c69641cf8cc21f7a0e6c55b0409056e2fd8634814b049c052408f811e1222092c4db024e0f14092413d803e048e2dc8123039a26e409e86bf08ae048a09ec13d101a1f8445d815a827b1a0c33f866b0279073600681fd039a073c0ec85fb088249820ecc6010d5649820e7c6390c8a4e220e6c00d03fa17ec6168cf8837300dc6b04165843a003209ecbe709962f5a09cd2130afa464a091c01f0b72048c2fa813919ee19ac702850513cd048e09e815b0c1629047138c2502ca337c33f85090245059647281d902ce33520adc55b173a38442ca854914b104f62ad85b902ca04f40ad813d16b619ac09d81fd0cfe20340c9c7e11afa2e720adc5c114c904f609d81fd0c0211345d28601027607f40ad80ba8277001409d813d194904ee09e80051086001409e813b0f3217f465e86690cde08da0b6c22d1729055630b8580827b05542fd813d1701056e28589d282ab04ec3cc81550a1629046df8cf682ab18043cc81388277003400f41398cbe056c31c86371a8d048e2b3880c8233138c09141118a0a064a064c111019102c62658ade801b167c0588005001a046409c8ab1090a32aa09cc13b0a922b1c56985070ac50466652866f19b6378c09d8138801b0034002811902aa02c40b2c5fb0a922ac44d48ad30a16158a0aac00d000a2b3408c8005194a04ec33788211b1635ba09ec549156104e60b68cbc8233213413240b1800a2e64040ca6d173a345c2e08cf6801b0014006808101622d1c3cc85950a922972058c005001a02045a3879914da2e0410380b11726141c05dc1110a1e08da058c0b1000a0034040879914da081c0888b81168e197c4e9850b2522142c08885610c7235ba040c00d000a2d1c5cc8acd1696080405d81191bc60e2c2638080823302c405dc005001a1eb45a58b99159a080441d83391f3900360028727001901a62dc85c714a900360028069000a003408c8b47040e04e405d88130db6033a09cc1110f7a07d45754119823201a2067c2d10c690036006800500d1003609c8207000a137c006813d019e04440aa8225072a274a0aac80d017504f626f800d040e04445a389bd15ea22245954139800a04665cc8beb0f662d2a067c595170102ee33f8595185902c626f800c80d32974566859514d9003609380bb001a413a009ca5d159a372c536400d881e05347ec40058cf6001403480130aa218242788533001a0d4409780a7092a1b041238750814f049c3a9400d801a001403480130aa20f341de860909e2029c0388005001a01a400987430b3e15441e683bd14ae182471484f10a6619dc24a82131cd617f405886b10fa20c140e7823d095a0a3c08c8687072217cc55740b18e8619dc097854d2876033c4ea82470161033ea1d87430cee0acc17280b50163033446b848b0609029e3a182790cee137c3ec81cf014e02c421a82b3060a21a435a86ef0a7e1fb4181842f1bfd02c64ea83b10625029e17283030e6d004e1e1859f164e004c05880cf00e2131c053812708ae1ad439f40a7900e0c2c053867e819f197c2f18237255218ec3348ab7166639145c340138b3e00340348551164e295c341880d0eca203c1e683bd0026137c06786ad2046114a067c4df25ba073c3cf80c7019e034424c85250a7904961a181a48233033446b848a80d70b5c3114069878601a2009c65f1cd6300c5bd80131f5619e2034c67b000a01a403586c1023218241a885d902c90466035859f1c0619fc4068a570cbe2c9c64b85ea80d701a433d83c3024e0a6426f83cd02320d0c304806a8233070c7d190510a8503de09287aa81830d7c2a140b18d3e3cea053c65f101e1fdc332880080d30f0c03480b10b3e380c06080a70d3e201c11b40c19c0619fc40986e5101a197c79d869f141208dc36e8a2100ba28f2058c3c30bfa17cc053cc8b099a31a2034c3c30b3e1a0c40986e500d232ac6468ca700ba31aa034c00d0b3e1a0c40688130db60bfc32f85fd00d228243628a3c80d317f4701868310161ed440986db0d9a20343b28b9d198229046778c83014e0f6c28582f90c7e0ffc26284c3071618d40dc8068814f1df4520402b8d3e3302007c5f30bfa322a002c3c3001e131c006867b000a03041a780b1079a0ef4015808b05220bbc01980a681830014006867b01620d3416d89d5005502c60078071000a1afc00784c70b22150a002c00f098e003400280b106d6049c44080f68163003c263800d01030ce409387af081e057a002c00d0cf60014304834d05560acc08c855104f50016006800f098e073433d8339000a1adc35880b080e339440388c78800b003400781cd0672030496e80050102154496e81cf04fe1f444598686800b19ec2cf86210bb220ec002851b1c522d547c3835a8183003400784c7039a19ec19c80c107261ab4058c3cd077a02c42a892dd039e1e7c040c5f9010102c62ec92cf0ade02c43aa8138801f04f4007800d03ca0b6c3438154814f029c01c8533039e1762015c60905b6) (ReplayFast.packedGroup 6 0x191c8b680b91f520a443c0917e80cb010c8c3809d22f206fc8c180a1004603140328145087605642174065a30645fc0328262818b460c0df80a101be039c8bf8fa922da022c0628159838a05620a2c09d22f206b40d4917d0112008ca22871126fa1cac05c8fa9009201fc20b917e817306b40509009031645fc47b810b03aa09f48b6837705b9010e04e9179035a06a48be80890142402416380b91f52010c06f917f028a03b40d8c05f038d05160df918123060fcc0a28ef107ee07020a2c0b91f5245fc050900901be02748bc82c7035a06fc8c09183035245f404488a722f601941fa9445230a4df425d814511ed02e68c180231bc206c41f9917f08ea1e041d8845b017106c604e9179058e06b40d4917d0112028480481b11de2017c01f80e3038f4b1c09941b1a306008c6f0917f08ea1e041d8845b082e02e61a880b924ee125a04ed17f01da45fc0df9181013a0fdc0e5409d81c60284804803f2306071c011917f08ea06c48af81330dc64df41158fa903160274140827d0b2245b2115c0230116109a0e0c7ed22f506fe8c1802322fe11d40df849d0a6e45fa0dfc41322fd06a621f917e82e3153c309414584fa4474142916d00460b82086c0a12012062c021905501f21c1c0864141a0aa0284462815922f615fc800410d821a0284804818b01be008c378872f0f0a06fc2248527082e0d747ca9002821b028480480f90316010ca0b8fca8217039c457410388fa0ca2050d17f021645ec258918125963bc41fb917f25963bc409383b11f52042c8bd83b50dce191c32484b12302049c050852720f6134c82a84b50206460c55090ab065243ba085c8c522fd03b69658ef0814345fc050802301da11c424d40ed81da0fcc050802306ba45ec258918122fa042c8c184750935042e1cf817121dd03b624a80a1839643bc258918108a245f41cf80a102823bc41fb8171089a460a050c45122fa119422d822b1f5243bc03284b12302112482a84b901da0fd48c290ef20aa008c090812702ba13cc452911d22da028437886ed267a2214192827522f103b625c839f02e2237c8c1879d08ea148494a81c1064a42aa011d17f01b6378407980ed01e245b47d490ef1de2020c01e805f0216461c086801100ee11e488e83f3028a06d41f48fb9035245ec011829526fa457c21f82b522fa1194a2241a98216461c079916d01e23bc40768fa9021a11e41f4803d01b601dc1f9830a821b042c8c380f11de243bc0768fa901e645b408681b5230206a4244427599fe42aa0dac3fb07ee46140da917a828b06bc0a2918323020fdc131c8a722f5043621f917d021a072e462917a821b04348c086e1260e042c8c388df15f212d42b887f323050436086917d0396114a086c0f322da03b47d490ef01e23bc40859187028a06a480488830219072e877810b230e051406d80f322da03b47d480f11de206a480486e70c8e1b8402f80cb0212072c0ea817f03062d4485541cb81e60b348b641a98dc64df40c5837b11ee0a0488e827d04ea457a0a2c1af035a460c2059178821b45ec37386470216461c0788ef100be43bc0768fa901e645b406d810d08ca0b6c8be853708160c348bc90ab06f2208a086c6e1010622148bc840b23060bec0a29054821703cc8b682bb01e23bc402f80ed1f5200f404190ef01b63784462917b08da113c8c083f702661b8437186e9110a1c449be876122f206a40d590ab20aa042c88e8263050a072c6ae82d8821703c40af810b01e2032c0638779021a0cbc1be83a903de000a227c8c522f611b4079916d057603c4778805f01da3ea401e808321de036c209846b288a4df424286a50047016c1f4856b089e008c13e88f7091312c4804448581063bc401e8d5d0d4911ae87781af08a7460c29b81b6889f0f3c25884490f0a40221a5c61d047d068e0d182611b1d06869f3876327220bac1a880a304c20d2c0b081a0889b071493843e1843a0b7c8a143c18ce61a4a184c5f30bdd02d63288609016a14cc1e0830908b623b412343098d620c2436a93128613113c01d83e1260205aa05ac56b061250ec3588609078204bc22682b3016a113e2288246889b116c12343098d6218242b582b10612116c4528246888317f429d443581520c42214c5f30bfa31a217cc2f90dd5109e23a8794884715ec0bd4399a22644241fc8ed4872f0e6421183971c162ba2211cacb072e2d2220cc659169510062cf863487ff19cc72743f18c32375411b42c58ce60b12167c5510b9a19cc3ff8e4285130b3c14443c785a20a221acc59f1275045e10481170eae4aa43908e450c8a24da144c20105120d647d543a1896a130484742c185820e821d7c6610cc62dd21d0ca9305a22c2a1cdc4e50952193432b83c30b9a390c255865b0ca61a4c359809f203d0e565bb854117fd0e4e10c821700710e461c883931e6e0944779439384b6093c8ce4391a3b63c34129916e86db466425b9058802f078400b82490fa907360e6883316d20804585436b8b6e0aca1afc6b50d660b7c9f781b105610d6e2e6853286ab12f465e433990561f22198c5c90c690c8e1b7803a8627143494c4311824e123c0d2430b8b1233ea181c1fd04810bee08f9307098211ac43e87a485f3166431e42f3a7de0db214fc29f05bd0bc61788a5105a62a32178c2d711450bbe33a854685b7))) (q (ReplayFast.packedGroup 6 0x471a067c5fd0661031680b8691204902ee4388dfa817317341e0401d805e007445e821a816f02dc7e183f71d2102de1fa83fb1d1102c68ed919d2102443490982871e6d02be1118a5f148e083c53c40a38b7e2b345a582011731028629c81d103990276196832a8133486c90683f91e51024675b8b9c811b0d4405481a3014501ee3a28bee80eb3c9412791c880d33ff479240658bf6147a02fc6630131010e2cf80ea802b184416b86ce8027017c0328043002600542ca80690bf601d431c8c2b0ac101d62fd838c80d30b4c1688a6080cb017c00a85fb0086004c032807500d21e6c2fd854901622b8a034c5fb00d101d610e8043002600542fd805f00ca1f7456c82d7040e04944d58ae10a0a02ea034c2d716362b62032cb1b1489017e2df8015843a0b7c160801521c636ac021801300be176c00a82c1039a0e043c5878d101e19fc31b80650a7210641c0878b0bd604944304065877e2d1c4e585ea802b017c2ed83f30baa019416080130086087416f806900ea02341a08015082a44f200ac1cd002a080c52a820d14d100561f9808d0ae2131c00a815706420244071807b082a45c2048c4151e21005600a80db01be038c0e98f111d0e14e4028848d015d00561f9808d028615c400a8091013a3aa478c8f0d0b161ce425c8eef0e2a1c5c0f092d90f421ea411d409d8ae204cc03d86e1023e02742c591dd0e7241b204ed0530e7245ba048c5710b12163c78c807b22ed00561f9808d028610cc2b880911d5206ac00a8f0d081a3c42048c3f302661b841f98143082a101c8ea811f260e183c2b88af90e72419404883a702f2107a046c4330ae2131c10e913502ba057c784804101c604cc03d86e100464c1c2c5858f239246f41f1846d07be2be425a839d237e471404881290b0612bc1ea4075898e087417f866b068219fc89a815f1026073408a86db0a2a492c572406980be106c2ed405f80ca0b040098043043a0b7c8a191c71c4207341a082ff00be0284034809d20d602340a680752029023610e91c7013a41ac8a18203098e3c5c21c8157062e08f40468127027606641dd408d81c60bfc71084c7016e01dc370811f080a15e433490c5046e02341dd8b46816f19dc71183f307ee47940c391da813b0c840a3843880eb080c2b884c71b5604b407c816302ae1c3c38a806f258a4b6403a80b70cfe02744098ae5281607fc6ed825f058608ea05bc669169a17fc597406985fe38848e3821d2286131c52a8a69045e08340348f17029a051c80a906b01f2058c38792c5156a19a411b8075831a0472034c2ff238e01bc071806900ea055c83586e1022a06ac08f8405026219a4176889c8143004c16f82c1008608748a181cd07021e34407867f0cd21e3c36d924b165d017e10e914300be0e043c6880f0cfe199c5a28e9f1729017e17f805f01422b2411780b8814308748a180a1168a08045ca40a1a38e3c5c0a69015028e41ac0b1870f258a03e410e91431c42199c04e89071f7a23b41df840e813b17fc08d818d046d017e8e3821d2286131c037805f01c601a40ab906b022a06ac04e82270636347c8e991b3010e0afc05080b715ca2e542ff80b98cce0e3205bc1e304022d1433384fb0b5e227440982730c8a1b940aa40a1959208bc3a686670c2e0a3204ec06f087245d456482a30cce376a034c2ff06420c748ba8e5d23a501961608043002638443cd4013808636ac1b28799068201a416f85b9058238342dc87990b8e29e42ff80650c321bf400940658efe049410e83bf0275010e314821d072e081c021858d013a0194102409d975620dc36f4065813a16f40328125134d01962828abe80870b7c10e8629072e081c0ee858d1b56010c050862905be01945ab862905be44d41a080b716d6089444740b795aa13a489f852705fe0fcc2b880b70a0a13643df92d9171a089408b87470eb6097205bcda3024a2742050c629043a0e5c16f8207008616346d58065013b09940928a3680cb37245a6404385be08743148397040e37242c68dab040a179c02186db1692033c565404385be087431483971b9216346d585e703ea010c36d924b15d1010e54b8b6b030a316201fc30512a1008e877917f008606bc050900900ca027482a80b91f964cf494a872f0dce008c05b81d506ee4b2c778803f0b69008e021809d20aa02e4050900901f2008c1f981a922fa119c0d7808903ce127c071916d0daa3bc205cc4c103950276965809d25a642aa04ecef101c60284804805f00ca06a48be804308ce06bc04484f506020ecc38f810106c61cac0ea8377007f0b2c413916c8047019404e9181017242ac04680c5037a008c0a48ef0804706a48be804308ce06bc05090090046017c01f80e300ee1b8437393070e12042432381d701b211dc239918722f60e7c46f8af90a22186c21e40c5808602848049055018a3bc401f80e300ee1b8417d81ca818b02748c08413021a3ea422d814118dd02e604e9181008606a48be80a1201203ec27a841d07663bc438e933d029241543d281ca813b019402181af0142402429580ed007e04cc9cd8b1680cb0284804817f03160ec47d44043835245f48c1804308ca45ec453917e808745fc0219187037e460403281b501d9019604e9179035a06a48be8089014240240328ef1007e038c09981b10dc61b9c15c843b26fa) (q (ReplayFast.packedGroup 6 0x71e5bb8c8503a6071c63f41d3990a2ddc2cf81d317820214406876506060e520e9c3031275072e2cf865f00da17cc0438237101a19ac0428bc0838f26ec5534067890e150403341c18d423a320dfc57d23dd06c614e800c812b17f404a41af896a1c3202fcbd700be2e1a09cc2f9197e04e43a44145828a2e4a0d6c30306b1065635088188273157409c417da44214ac883410b8bfe080441b40b5835a0ae408586470329029e2cf800f247d019605a8436803b0194120801d014e0f24042880d0eca07f42a087990eda06ba053c065010a20343b2824103fa150400e80a70f320f24118890511f620f4007817c814f090410b801d03fa01943e8869d016a021440687650a820c3c033879901d500761e180a706a20f24120821700ca0214406876503fa150440986db0f32019c00e87d103624c540dac8ed0ad60e8a0d8c08510261b6c3cc8bc8803b00741648400814f0f2400783c300ca02144068765048207f42a0876d0716029c60141af861e0252032c3c3079201945c38b7717022db453684cd0bfa3a62032c085101a06bc35f81b1012e2e742438065170210c4793871b089506c612081fd010a203438c8b9d14da2bac1418b62835f2e4c1e487d7010a205437c847b16f614ba0d1c085101a197c2f586a100c902163cc8084812b03ac31b86412711020e0418094832b020c1b141318ad6451a096d2f516260b5c52e412584122a9a069c773007503260c282091cf9001e6d6800680bb2b0402e8c750786333c5c7806517c20ba410485bd075a3352032c06519ae017463a80c904fe313a064cb8f01a6334c0648ccf0a8a2b042de85fb126e0b5c61540d380ba31d403282e319ad01965c780650b8e2b02032c065199e032602e83c318e9019606980c9158101760328ac100ba335c2e58683101a1f840928ccf171e08246be8cd4824b017466b824103fa2b0402e8cd70b960194341880d0eca2e3c2a08c1480bb139402e8ac100e2313c16b812d0d7602e46678b8f04120492096cac100e2313c02e85c905ae01941f98ccb063e28b40ca8b8f0262386c8f491e10b9a1a3424a8ccf075604b2098c05d19962b042e48071189e01949f79341104e1484730923d247e04c42e68cce832b470c41391fc80bb32cc669805d19a901960328cd7099a32ca032c4c71582065466785c300e2313c0328b8e832b2b042638071189e06545f08cb30992332c35d80b919a6005466a41959fe6332c2648cb280cb0b5c1048064825b2e3c1bb8b3d041e16ec547806482231a1c078920081db062c30240a98cea2c22046c0a91fb1022608a808c810f1a7c42a40838106021c09680830cd2253a043c80d0eee23444a18908810b003c3414083932204444b586bb010e215c4b08505010a0224041894f094613fc3e586fb032a04540764111810e215c0d180850112020c4b0891b03a20444251894e81db1bdc26f9401076210fc29f8949064d021e4c881a3035206bc0418087123622d448480ed11a106be0d881af0a36022404181b51f8d06be0d780830362021c28d81b51f6906be0d7851b036202140418f8d036b253c4b5851112c106c6054896b126a0214044808312c2253c1b487c70a3106be6c2861e83531aec22b40ed92861dec19980ec834f137403841a3932206662728070802f15f400b4191924a026a0c5d4530565039e07180e71e2d061e30c87c90dfa0bac17e8a8704022c0a027c04f0e6505e6295915682e3101c3f44163a59e0852038c33f00e21af434d88a52572053c526888682bb17f463f8159879231aa038c6bd257220246a58375029e0d34a18405588b21252016c02d2085010e12183ec80570914011400f80aa167c021802b02b209040fe83c9001e01c20acc0550b3e33042b18cbc8123124437b404380aa024452b80428123133404880f78b9e0f242144091877e0f0c39e407181d62e1a02ac59f02c6140c02a8071191a19a467b809113762aba038c4c700e20574188848f0532049c22d819f136e14f202ac055077e0f240ac405582ba01c426381790622123c0ec8299024e03dc0cd81710482085c02a41798786058c2818ca482c7058c2cf8e0519ee02444dd8abc82c7131c038815d02c60c440ec8299095212ac6678241072601520b1c3bf079231fc2668cae82bb058c0ae866902f23adc52041798a0a33543348eb682bb058c0ae81790a0a381475b417982c627244dd899e82c7058c0bc8a1b143a140c1e4834682f3142c2828c87079232ba0b1c4cd02c61b741e1882082c70f24430415d943e1414658415998fe133465e407180e20efc64b4093834a024c36c4117822e29da0aac255228905264b28f1c828b150460c402d806600b41dd414185d21d7469541338ce64af2098c2d7030a17ec294826e825f19843c3404785ae011a096c59f0cfd00562f985b3002904962fd85bb0a3d037e06f901e823b19d4953411b8b9a4a9a08bca6f03a22662085c1ad021504360d3834a81f3140c07c4035806a06e2084c55106b5015602a834281571d04259405180a202aa053c48f014d040620d812e81f7106c3f540f98bee2b9a076c5ff051503ae32f83f081bf0ef41674097816a09aa04ac4310bee059c0c8858727ce06b43b487630ed61bcc95693910dea496427e8a27032a190c25284a704ce09a404b80950bda11bc98140db8b66) (ReplayFast.packedGroup 6 0x3b462f40f98ae60e8207bc1af18be12dc91740ed86da12dc2ba922c81d7473485f84f523a1039e0b1806c800b00146764099800a0262070c005030d037e0028b7e81b3001471540bf800a263205bc00509a102d600284d6814f001426c40a5800a327204ac00515a902360028c60810f00146564085800a309a040c005198501c60028ce080cf00145214065800a32a2023c00519e1007e0028b56803b00145cf4019810e01c2009c2d7176d003e47684bf01d9003616882d71619001602e800d001e09040fe8005079202144068765028a203c32f80670329003600783c300310016009800f000a07f4006805d14ae007400f8835112e011c2fe80651af62d82032c5fd00c9011e5e68cab0cd623f200ec00f00ba00140fe8085101a1fbc00e804701022e743fc8b9a810301742fe8a570a0601962cf80ea808f021440687651702150460440138792003e009800f010232f433485dd19d5004e009800d010233ac41a8065011a2fac070880d0f8a0efc040804719490196040883519b601742808ceb0be6068a023c0a51979004e33d8013008e007c042880d0eee1d940408b990112307a023c01f010a204c36d80810b3e0034652804718b5003606c83c3079200140fe8a6d001a0064042880d0eca150453f8507012900360408acd07920034042880f0cbe01743c88ab0801b007c032800d158e1eec053400d80ca007c53680a7016a0efc05f800c816b01b407c85c5016d019600f80b501b2019406f800c81b3020456640a7814e023205fc1fd017e06b407b8998817f29940d68a72816b02045c980b5158502de0fe893b14f902d60d68a76810304f40408085101a1f843cc88bb173a082456940b38a0a0172040c7990fba0202058ca830e85029e1df8164814b01741aa83d6811315049f381fd011102665cf82eb184d0186875909309ea439a00cc0f900320134046859f00fe03c403081530ad6029a030c56b0221015e1b084731cb1006604683c9001e015c04680f90ad6006400f859f074612542b6806d0d06204c36683fd247e0f440a5838f07060e6484591e501320d2c7a282872345015e04680f90ad600642cf84952401006600f84df011a03e42b583bd00c2015c036837701be1afc1f29047209e02cc060845d112a126413c80f3149a07a42e2814f017e050c94c8409016202dc1fb80191dad01861e6808c80af167c036808d01f2015c007868310261b6c366880d0eca048c00f80df092a18240bf81fd014a1ebc1058d5910960ef40d8839317ea15ac0da838502e6019c1c180d908c61ffc03080b507a20ff205ac3990132039c05a863480af007c1a7812301f2049c02b819f13ba108a091c3c9011903e6120808d811a007a04dc4df0d7e1bba046c1230cf602340ac836517d6028c49d408d8136048c036808d099e2fac51c866b0a122042046c08d0246336a04dc08d1372048c33d851b06aa0d9424a85db2481023604d859f02b2048c5f5866b0cfe20343b280f9194a087c04640f982462fac335859f0cfe203438d8ceb01f2017204dc6bf069a0564091859f17d60ba4335893b113a07f408a809b027505660918b98819f033c036412f8b6201b2092c20902b104762a981a08237180c45440f78a1602562cf809481bf086410b860911ca35c413c409ba4ba5002043c61119d501c622f8ce280db021c64080f7013604bc06f812f16ee03dc553806d18fe2f0426e807118661cec28b40f781ee01b4138812e81ef021c640812f06762a9c5bb80f718fe30cc104811b0b4e17ec16b82f7111d046e097811d00d903de097806d0cea046a036cb77010e01b40978125033230c2036c0f7025e01b4356831880db03dc097806d11620612036c06d030b0494619406d98f204bc55385a7038e31fc04d806d0d7a499c0c285090c56111450341c7825e071c07b4125810e320407b812f024a071e2e6815d89ca02a2092c125154e31fc0acc5fb05ae0bdc2de888e824b026c09781fd203e049207bcb7717820ba463c806d01ee05646e8850100b905665bb80f702b204960928c7e82b32f041748c7902ba026c097806d203e07f46e8850702b1057664080879906152c0e3815d0ae2026c0368b770cc62a9c38585b30be6021c18486190ff6098437e863105920b5c619834d055607f41ca41c7838e2c74169837702ba15c403686210e162a9c2d9821305be38920e3cc33033204ba0aec1c7025e01c402e812f0a0205720e3c1c700ba140c282850118d6282c21a8c78838f30cc5ff8b1d16ee2a9c1448c8281372ddc35b86af013631fc3598901038d026e0e58b1d013630cc6d185bd154d072e305806d18d62a9c0c281a78a06017204dc09b190506462de8444813704bc19f86b3025e064463f82c51902026c2d98aa6832306440978e530b4e072c553419183222a9c0d385b317f9069e0c8812f0b4e0cfc46a41918322026e30386b70d661abc4808aa7025e01c42f8806d16ee2c74635866305a2026c0ae4191954e064463f8b7713ca2f020c8caa7038e18241d78c7f0d6e04bc30588b10b4e0cec35985f100da069c0e98c69032231da0e9c12f1162169c5ff81cb888a2dda0d3c1a7025d071e5538c8316ee2ffc1e38b1c82bb137463c412f990a197c036859f038e072c09785eb047220340428bf0825f32140e3815d00da04f4042812f1019)))) (q (q (ReplayFast.packedGroup 6 0xb7c04d8f9b20963b7406e803d00ee1b9c32480b5014e12dc293913d1546450205fd15d1dd601b48a940bd812e0874051812d05be44f205cc4e5000902ce0ed805d011301fc5638501011229b405983bf07862c9c56680a302fd02ce00284e5156e01fc56385110a3614040448a5d14da053c902833d14fa0ba408d8acd0f8648f2044c09715a62adc54c8a6d0cc601fc56385f3011202cc4d4408980ba2a2456985f303b62adc536866300fe2b1c2808511032a128c30c926525521c040448ab08167074406940a5812e0874051812d05be372204dc097043a028c09682df227d01fe00280a5159a01fc55881a9013502961e180050d76024405c8ad1025e2adc336815915a601e42a5813681231374002407f800a13ac002809714da3fcc53e83bf03520f2455b802d13522b34544836f1efa024408a807f1a55024600286bb2802017437784a10a0a059c0bd82ad0692434425b903680ff001435d8091077e224c091802100fe13ac3b486cb014a22ec56940a58b4e02ac00f409b9352142c06f80ab0ac62b4a013cb93013638fc05280bd19b603e40598c9f004e069c0fa4027814a336c0138b92816702cc0fe820f1686047460c40b383763062052c0a50792381a052c0971c7e31545c986630792327c06c8ac68137025c0028c55172632e404d80a50f1e2b1c9f880b30b9a337496781590f86001404b91ef067a0d5a059c097158e052c62a8663079201c46f68c9f1cd202fa052c09718aa2e4c5198cdb158e1e3c3b480c91b3e08240c682fc8137029404d8ac6814b2b1c36d82d7019e0f2464f409b82960b5c36d80bd0c69005604b8b6d000a005405284e5170e29b404d814b17261aec05c8b990cc217ec0598bdf1a09029600280970786139c5c98b6d14da02945cc40e1827a1e4a00ac09716da2e1c0708b99078600545c9850903a2053c29a87db0e0a367c5364015800a025c5cd801516d90386002809717362db407081d1172600567f98b6114da00545ce40eb8c222e72070c5450b5203845c980051fe6025c2fd8b6d0abe1f9c382846906fd03862d485090ac62e7206fc2bd0009026e16b809a81b3052c05fc5fd1a0902962fd85bd0469026617582e9175d025e0cc80048017002c0024095897232fa049c2df05f20bc4075408d91a616b47be408785be04b48a14085829e0bc2040c64b0c9e49fa038c3c30929019e0a680e680cb2d845cd8a6d031e2e02030c06102f248d48ad84f52149011e913923d00da3d0a00fc0050d2619cc073401d800a1aec8109051021100160328071000a007c0888067010a00741e480870bfa037c3318097094201741578046803f00141e48087010a069c00f85fd003a198c06f8351012634d2032c01f000a01941a883c9010e007406f80990bfa0432032c0050786001404a8065011a020403380df029e007433184408137053c18f401f80ba007c2818005012b0f24043401f803e0072002c085003a001402381910129025e17583388107062c027406580ba019405288350222011c00e86bf013602fc0338095010a06440418005012e021a052c0a500ca0444350809b003a198c06c80e0814b20d4032c081010a019402e817101be00740388663029e1404082875902c2059c06c884b00cd01961df805d00ca011c052817101be0074331881d010e4ab421884f9010104f61e2819a8217146c8ff401f803e02540858084826f0b9c39140d3827a017201dc1990d5a19cc45086530ba21a44259814d007613bc06987b6807719443398247087e00ec9708e390b49040609b860b0ce61ae40c4868d0d1604041dd81f703da0d9c07d883927de352a080c60b0d721a2c34684af030e04040af4187895e173430585d1001e057a04fc189013e07c4a13405780ae12520b2c335197d057674e902902ca406a07ec0fd03ca00e2086c6630a0e1f24049c1150125042629f80c10a4904160a787d2807f00fc8fb409b87ca0454823809b1c9100fe8ff84f52195002e2d3815d004a0e6c1de83cd0786169c08286730b4e1ff400587ff0211002e2a880250b4e4a642778e410ffa33f4005803e820b19cc6aa85ab0aa21b4c08686af0d66391c32e40ab8b4e05cc0c38673254e1f0c0c380ab020a3a82099c45b033904160b981870ce6169c32b88c5026502ae2d3818702e619cc0558403020a195c099ce390b3504160558173030e067c2098403076e00c409986ad0b4e19cc01280a9100a155c3698493007e07dc0fd40ab815611d42d3818702e619cc95384470a4502ae46292cb01560174082843f0e5104160cf85a7030e05cc33992cb254e009427280a9005a1b4c223813f046612bc0ab40ab8b4e061c0b98673254e125402a8447033e05d4019810509ca02aa0cfc5a7030e05cc33992a7078a0f2c24a4187830e0f0c0a58094830f00142de8094830b0a840ab417f8cc215920b9c173078605fc67385b3159905fe2de85a915a105ce097814b15a105c60388511010102962808503014901de1f9807680fb0fcc03e40b787e602da05ac3f30169029e1f980a680db0fdc036416587f201b20b1c3f500d905661ed806c829f1324036414b8b9201b204ec09d048905161d28170807f00fc195413d8a0209ea028c0510e0504ee32a85968247137c1dd411180ba141403340f98b7601b207bd21f097241e2076c0f701f2) (q (ReplayFast.packedGroup 6 0x25c153412b9d420012091ce47000904761c38004823713dc0024113a5460012088d2850009043e04b8352821b1a6c002410b8d260012083c68d0009040e35d800481fb1a2400240fb8d0a0012075c67500090396339800481bb138400240c5812e270a061c09706dd029e04b82e4813f025c5b640958b9a0012045c5d1000901f604b82de80ef174c002406f8d220012029c6990009010634b8004807b025c62e40258d1e0012001c005131206e454181ef0d721a140014009812e0014012803d001201bc000800f09da109402c83a500821acc35a868505be0efc1e18127024212bc24980fc8083001404b93412515009604b8025007a014c000800f23ca45c412980110286419c1ee82a306de473a012c03d0002014c01280110081019619e80048083001404b8009048a08fc339803303e63dec35986b5013e0b7a012c00900de47940088041000a025c33991e5004a003c7bd86b30d6a1a3c2128059074a164c083803903d207cc04f861d014644f2020c227108201f412c80b2807b00140298001001e019419e80050ba2174c007868d0d12002404590f301c60104249803c8083025c8b882df0012010414f829b0d71010604b917105be038c9f7800900fa010403b86e1273e029c1798094814f0a4c14786b8812b463413e916503c61d2c1e990b2811700142e88244811312bc4af407d848a448a032c05301660194002824b0ba2174c2d3801100fa17ec31a81930ff501f60b68b5e80f7025c16f821d22790196059824b00a621dc2d3815b000a169c31985d10ba60062029c053049e02ca029c005012e0394000800f09c20f0c0298989085a08740ef81eb1bd637a48cf827d22ca0ad4032807d067a049c37086e70dd24084879939f0c921d8414b811704da1e2405380b505b219c42f980d50282265a032c0050786003c216898903de06e4541800904b6468c344800280a70004059825b04aa456489180050ba2003c3448009095e0caa01ec005001e050c2e8868909c200244af84072246467c8cb905b008212e40154011800a0cf40074001800a01946b383c300ba000481486ff0a36409c0088cbd0b7a0222008c511016616f466d4001800a019427084b3204a003c203901b067a000425c84b51fba41348134001800a025c6b48065077e1384259864d0cae196c1e285d1007a0004007833d00a6404c20d8e9d0d1a409405a86490dce0bc400882a52009014e0458d01048a014c389403d9ff6001403284e108363a7406e803d080e406c2599025001e01dc3738649014e02d429584b9204e3f7419e904c80cb0014007806520521a4434680c500f6406c0368e9d11da221c0a38ffb0002032c0668fdd097212cc37b81c3095614740ba90271fda14ac081407ba59e025c032902900f63a746b3858f201601743db93412026093c044407b910e03343db406580f60194809809726821eda03dc5a7001e406c0ae816302a64092032c5590c5a40aa003c097000d00d604b8c46802f003c126824b029a3d12007c005001e00d42e985d1002e451c0598065240601ec104801880f700140329203001e00d42e880eb17350196002800f006a17443104035a40202cc04b8017228e095c12c91c10b6e3c7200bc005001e084400b402b80ee1b1c05a4017800a003c01592010ba6237400b8035037a0adc0858005012e003c27691fd005648042e981b900ca12d48f7841102de4d0468c91c1189202ca032ccbf00ca470404b868080cb001404b800f005648042e981b91c3234649a09203004605bc0df4035800a003c01592010ba600d4420802320de06e427691fd00f647fc3f891ef0972019203dc02320de12dc032c621197e480c087807a806b00140078e330cea13b406187cd044207a4095402b800a003c2d38113012e003c01a801717ea210483780230056470470c93ef24060dcc2ba842b17dd00ae002800f0c5a480c276848123fa47bc2bb8094802f001400784ed0422005c90080a9005621040118065238209440594065800a025c007821109da005c054802b1082008c9008e1927de480c1b8857511c247aa015c005001e13b400b80a9240208448a380b3049a00aa00bc005001e174c00b91470146005c00780b300ca008c20d814880cb001400b800f09da084403280850d6a1a5c33a824480cb001400b9147001e174c27682110d66182c34b86210cea480c00c820900ba01945ce4085812e1dd200bc005001e174c54181b911ba087402d803903be07ac0f491b5010a005c05940858836003a00bc09704fa003c8658f1d189247049f7829d06e23efc8f580dd007a1d2c3a78076801f00142728005012e005c33983ff0d2e1acc35a80fb11da003c1b58005012e005c1ff80fb0ce61a5c35986b5001e451c0fc91fd05be14e404291c0801f003c10e40fb800a005c339869707fe4a148fe8f1d00da47bc016805d0f6e0514277803f01ae05d409381971f45005e96791fd23de01b478e88ed23fa058c0368f1d1f7e1a1c04b9201114a47047178e3112f6175c90181310ad6005c0118d1f01f604b206cc0b301b2009c24a851b0219036604b8027029e311c5c38c8d0cc6141c52b80d8821b025c0598e611cbe48f402e85110a02311c06c8c8c81a7001426e80d30bad041600284dd01a70f2400e40cf83ee0d1415440c9812e087405183bf025a) (ReplayFast.packedGroup 6 0x1040818004801f02cc009803d00460b5c8e1804700da003c9658f088047008c0098b9b007a02cc03b812519cd008e009803d173602cc0898005024a0f0c6734013802600dc1228d1901d605ec029812d226a028c03b8004802702cc011822d007e014c075801301b500fe01f80490842003a024c0b3004608b4002817b17ae004c0ac8047a59e46f201fc62101661cc401f8047081a003a023c2d5001d00fe011807500d215f46a940379a3e091468c80eb10720102002c005092a003a002c0050d0e0036063800707750016002800f001a0b5424a83c902e6175c8fa806d1e45001607280410d66001402b800e800b039402086b50d6604440c3816b001a0014007844724e202cc24a845b056600dc78d8155237900de0368f211e1212d40cd40058372016c1e780050439003600681870032003c96580b31f72072440f402981de12fc4768196801b003400cc171001d003601480b32386003400c803f006e3ee407891fc807f347c01f81350e4900fe68c881e803318840598047007e0e2440f9207108201dc07580410d66006201fc029008e347c05991c3001a04d41548839009200fc0864047a38602cc0118fb909aa09440269207007f1f8c8fe40379f72082c26a40298c42011c8f88029241200fc903803700321acc02080eb0489006605992091c6a01e4020864d01d6027442091ed00324524104801e806f01dc0ac803680f31ad404d8d190109011e904803f240e01fc07580410d661ad403c83ef02de011c03b81b9010a026a03fd209007e481c122804700f311cc8fe404787de05bc03b841103723e3c03c403f8b4e014c075803f0c4248242b9857523e2008c121816e807f063c8e1862d0c42482201bc611198100be01780470006059a00bc0c3002d00be794920d00da485a00fc469013d001e003805c802f04e40a9816701da360a003c007002e03c41e4813101b1005e066800701e204c40658037253203a42a780170d661adc3058455005e12cc0d2864d02ee01040af8147019a032c28e812f003e024a017c0170d66001c257802f029a0204020402f802e1acc003814d0219005e0668037000e03c42a780e926421182005c1030a7d001e003800b019a189c07380f3025e00dc1f580cb006602a409f82450112148c09c818d02d20e42005c0cb00fe001c3cb800b00ba00cc066849501962cc428e844300ca00fa005c0cb019a00dc00383eb00660224017813f0a46055c00b8115001500be01787c10113032c03fc1030211010e0d08bcc805f175c003c007047a00dc066802f006600841dc88d70239001e00380cb095e061200fc16700c6042429280030f62053c0b64011802a0312003c02f006600841dc80e5019a00dc5268fc52582189408e40038a22009a000c0df00020164005800f000605340a88007003e03f40598065048e004404a84af005a002402180b104660bd4061816d25824634794824b2299010e29c810100f50046007800102a20044005814300ca146c00bc0c302da0be465c401180064b3a005c00b0006003c000814d02a2001c00f800f01fa0004001814d048e12bc00480111dce43a40bc806d0fda453a008c001095e000c00780fd016601940a6801700fe01b412a801123aa163c021407f848e3c4412489511de9005e00084af0006053c01a8127001e03f4059814300ca053412382c912a200447578ed51dea07444ed89c91a560c1c3e7401180da092c87991970a5605148d0400b801e000c000814d02a2001c00f80fd016601941238f41095e00248aa824b12a2467a004c56b0925001e00380030002003c012810701f6003c032814d048e04a4090806702963d1491f806d24520e943db8e41095e034409d8232800f000c0078025020e00040a6814300ce001c07c800b1599001e0078107004a3d14889908b247e01b404492290fda4902001c001001e053400480010006005c757400381ba00247a08003000201fc003801104ee3d1c04b8f4301123b5204bc0b5011606dc05381b280230004007824701ba0044212400780fe03747a0800f1dea3b540328127022e0c1c7948089000e3d0a044c4b70a562aca001c0090002022406e80970262000a05ac47f0f4d000e00b8eaf00063b5200bc143001d000e06e8f411dea003c05a80030f4e11fc7a1805d02ca12dc295822d00ca2f42001cef5048e0f0c007808b0236005c35986b500063b9a05acf411e62109425c808b016a32fc3dc822d023e1ce204bc001029a003a044c00f0002053400080090786003c21682471dce025c78882571e8a004607e808b0022022204bc3c3001e10b403282452032046c35986b500fa064c1584013812e004a049c0970125040604b8a52811b025c0464087812e021a002c1010009068e04b9426807700ec00240b1812e02c2006c0970019068604b8734833f06a40024169812e05a2054c0a90009066e04b82f0822f025c08b4199812e0c8a096c097025901ce04b80728143025c0504197812e0d7a0c9c0972845064604b83e0831f025c9a0418d812e3df20c4c09727dd061e1ff800482f70bbc0024175812e06220b8c097104d05b604b835682cf025c42941638dfe00120afc3190009018e04b806282bb0c54002415b812e234a0a9c09711c1052604b88b68283025c2db413d812e073209bd2a7000904c68108004825f))) (q (ReplayFast.packedGroup 5 0x5c00084b3209a0112000c0910186003c06083d900521054257805910e2067c1d881210122003c00e8001079202c408487d90312033a00bc09102c6004e909803701ed003606f8b9301be30643518ba700ba128c007802717ce0f0c08d83bf1d56336c66e8c9f001a1612007c001001e00941df802f0206006401980131a26050421240138066003c35986b502ea03840108015002600941df802f020600640c5872d015a126c425851b084a2fd408c8621002d00ce00786b30d6a05d40708021077e006406680d7031e062c440884b0159009600783bf0d6a1acc01287a701a2033406b818f00020384019818b13aa2cc442540258d6a1acc012817500010096000800f07ce005401780250032155c00986250b39003e00a86b5005e00943598019000205d40078557007e004c3fa400f807a1acc35a800102ea00bc00c80e7000a003c4768082807f1acc35a8015000205d401780250032155c00985a0807b1acc35a800102ea040c0b88495007a116c0c5403d81720eea002c067000900ee0398004806f050c0024035829a0012017c107000900a607e8004804b03ec002402380de001200cc02500090056032800480230c4c017400d8a02140c64f4001800a0054000801100ca00642b4815d01a60004006401d8172007200cc0a300221e0c0968015000202e403e913f227201b403d92cb1db900560008011259e025446280bc8003004420a8001002a04041e1853900f5005605c8131082a004600280b900220f0c00a8103033e058c0288143029a032200ac011000204041e18539032202ac03d4011800a02e40068163026e04140a680e5043a4b3c0b980a3017d0036013800180220efc1e4821d0002028c043814b016500060028019021e00441e483bf001a02e403281070bae00ec35c802d0d0e178422a8001022a055c014813e802300441e180228023006403e8b47014a001429380650022198c02e8501032a17ac954878b002a02bc11480a1027a03540358380802b05fc4014011800a08740328011002a26fc4d5881b138e27041148dc701fd00a605c805d043a055c0de81c501460182011c52701720362006c3bf0172003200cc0050046149c00c80b90a36049c03281490186399c241819c8047001429380190172146c093806517ea052406181572596399a00cc0050bfe02e457b805d0a021a8425081270a4e019403e851b00320b4c059805f0a0214448f38e1d0382053c0b083bf078a0cdc8f140198a4e02e402e851b00fa00d4288812d006a479c0a783c3043a04f48a0400581720012009c6b50d6640643ff81a2801f063c01440058032003c07281110116) (q (ReplayFast.packedGroup 4 0xe00085270186000c28d8e67000e4b2c0ab84470541001e00085270006030c28d8e6700aa003c21f81990d7200a443884af000e0f24095810f005a0ec402c8029001205c4154808f03ee00e2003c0710175000e02e800102ce149c28d85110006002c34380c7000e013a005c00102ce053c28885270a364454001902d1cde00a4061815717ea0a8486e80cb01ae060400880630266125a001c00102ce053c7378029006a12bc004818d12a2006a000c00302da037c00b8001000605b406f800d0122002c462800f021603940b480ab221a067c1d8806308ba3f0c0c190d8801b000c0b680df001e0f0c08d815b02a600340b181150156007c07a818c801b000c0b6841501bd000e00680c30026000c0488017118a012c05580011e5a487c0369212802f0244005816309664134965803a8027037c001c00319710036001800d01be32e2006c0c30006105406e800f0216193401880370156105c90f90791e5a441c05b80e303561ee4015811f2019000e061800f001a005c00180dd002600dc25984150245004e1df80dd0026103455182f88027037420180ab0031000e00680c3000602e4007810b0c9a039425992cf0156004a00cc0f72425000e00b88c50046030c965805d0a36000c795921d00da484200bc0c3001e024400588c50156) (ReplayFast.packedGroup 2 0x5400086d700ba1a8400183bf001e046c1e18001018600140b3815b02a6010c251866d0c02007c046818d041202640e7400581ba399c20a8e670156001a001c0b9001e000c085864d01ca12cc002800f0006042c07292cf0002149c061851b0156001c0b38169029e48b2003c17d243d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41291 : (runProg 6 (evenMask 217) (s41291,get4 s41291 0) p41291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h56 h63 h64 h76 h80 h84 h87 h90 h93 h98 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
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
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s41291 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,Z7082,(R u1 Z4 1)⟩,⟨Z875,Z4991,(R (R Z7761 u28 28) u40 40),Z875⟩,⟨(R (R Z1844 u34 34) u40 40),(R (R Z5534 u93 93) u109 109),(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨(R u62 Z2789 62),(R Z6475 u40 40),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z194,(R Z4166 u84 84),Z7276,Z194⟩,⟨Z1079,(R (R (R Z5106 u84 84) u93 93) u107 107),Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R (R Z5701 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6717,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4396 u93 93),(R (R Z7446 u28 28) u80 80),(R u1 Z405 1)⟩,⟨Z1352,(R (R Z5231 u93 93) u117 117),Z1352,Z1352⟩,⟨(R u62 Z2351 62),(R Z5934 u40 40),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3390,Z6822,Z3390,Z3390⟩⟩,⟨⟨Z653,(R (R Z4708 u63 63) u127 127),(R Z7593 u28 28),Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2635,Z6212,Z2635,Z2635⟩,⟨Z3609,Z6919,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3875,Z7160,(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5028 u63 63) u107 107) u127 127),Z7794,(R (R Z914 u84 84) u90 90)⟩,⟨Z1863,(R (R Z5577 u93 93) u117 117),Z1863,Z1863⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6527,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z270,Z4212,Z7309,Z270⟩,⟨Z1116,(R Z5132 u84 84),Z1116,Z1116⟩,⟨Z2083,(R Z5739 u117 117),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6746,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4478 u107 107),Z7494,(R u106 (R u76 Z470 76) 106)⟩,⟨Z1375,Z5261,Z1375,Z1375⟩,⟨(R (R Z2451 u109 109) u127 127),Z6008,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3447,(R Z6845 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4914 u84 84),(R Z7624 u40 40),(R (R Z702 u80 80) u110 110)⟩,⟨(R u1 Z1677 1),(R Z5419 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2663,(R Z6276 u40 40),Z2663,Z2663⟩,⟨Z3651,(R Z6954 u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4086 u107 107),(R Z7193 u80 80),(R u1 Z38 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z7846 u40 40),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1920 u117 117),(R Z5618 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2944 57),(R Z6584 u40 40),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4271 u90 90),Z7346,(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z2207,Z2207⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6769 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4600 u107 107),Z7519,(R u76 Z574 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5294 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6060,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3501,(R Z6874 u40 40),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4938 u90 90) u93 93),(R (R Z7692 u28 28) u40 40),(R u71 Z746 71)⟩,⟨(R u98 Z1750 98),(R (R Z5453 u63 63) u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2681,(R Z6348 u80 80),Z2681,Z2681⟩,⟨Z3732,(R Z6997 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4126 u84 84) u90 90),Z7227,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R Z5075 u84 84) u90 90),Z1023,Z1023⟩,⟨(R Z1974 u110 110),(R (R Z5652 u63 63) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6675 u40 40),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4340 u109 109),(R Z7398 u80 80),(R u7 Z337 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5200 u90 90) u109 109),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u106 Z2282 106),(R (R Z5852 u63 63) u127 127),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3351,Z6797,Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R (R Z4647 u63 63) u109 109) u127 127),Z7569,Z599⟩,⟨Z1564,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1564,Z1564⟩,⟨Z2582,Z6136,Z2582,Z2582⟩,⟨Z3550,Z6892,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),Z4960,(R Z7723 u40 40),(R u1 Z814 1)⟩,⟨Z1789,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1789,Z1789⟩,⟨Z2725,(R Z6412 u28 28),Z2725,Z2725⟩,⟨Z3776,Z7050,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R Z7097 u28 28),(R u1 Z10 1)⟩,⟨Z879,Z5000,(R Z7765 u28 28),Z879⟩,⟨(R u98 Z1848 98),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u126 Z2816 126),Z6488,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4172 u84 84),(R Z7284 u40 40),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2058,(R Z5718 u107 107),Z2058,Z2058⟩,⟨Z3106,Z6724,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R Z7469 u40 40) u80 80),(R u65 Z422 65)⟩,⟨Z1359,Z5240,Z1359,Z1359⟩,⟨(R u62 Z2364 62),Z5960,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3417,(R Z6829 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z659,(R (R (R Z4719 u63 63) u117 117) u127 127),Z7598,Z659⟩,⟨Z1639,(R (R Z5390 u90 90) u109 109),Z1639,Z1639⟩,⟨Z2645,Z6228,Z2645,Z2645⟩,⟨Z3614,Z6925,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R Z7165 u40 40),(R u65 Z26 65)⟩,⟨Z919,(R (R Z5032 u109 109) u117 117),(R Z7825 u40 40),Z919⟩,⟨Z1873,Z5587,Z1873,Z1873⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6536 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z293,Z4228,Z7321,Z293⟩,⟨Z1123,(R (R Z5140 u84 84) u109 109),Z1123,Z1123⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5748 u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u62 Z3191 62),Z6753,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4506,Z7501,(R u106 (R u76 Z481 76) 106)⟩,⟨Z1381,Z5266,Z1381,Z1381⟩,⟨Z2458,Z6020,Z2458,Z2458⟩,⟨Z3458,(R Z6851 u40 40),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4920 u63 63) u84 84) u127 127),Z7630,(R u7 Z707 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5425 u93 93),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u56 Z2667 56),Z6292,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3663,(R Z6961 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4100,Z7203,(R u65 Z62 65)⟩,⟨Z971,(R (R Z5059 u84 84) u93 93),Z971,Z971⟩,⟨Z1924,(R Z5625 u109 109),Z1924,Z1924⟩,⟨(R u121 Z2954 121),Z6600,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4294 u90 90),(R Z7355 u28 28),(R u71 Z319 71)⟩,⟨Z1182,(R Z5178 u84 84),Z1182,Z1182⟩,⟨Z2247,(R Z5821 u109 109),Z2247,Z2247⟩,⟨Z3320,Z6777,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z581 76),(R Z4614 u107 107),(R Z7527 u28 28),(R u76 Z581 76)⟩,⟨(R Z1470 u30 30),Z5301,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2515 57),Z6080,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3512,Z6878,Z3512,Z3512⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4943 u90 90) u107 107),(R Z7696 u28 28),(R Z754 u80 80)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5459,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u56 Z2685 56),Z6359,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3739,(R Z7028 u40 40),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4130 u84 84),Z7244,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,(R (R Z5082 u84 84) u90 90),Z1041,Z1041⟩,⟨(R u7 Z1993 7),(R Z5659 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R Z6683 u40 40),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4352,(R (R Z7406 u40 40) u80 80),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5206 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2286 76),(R Z5858 u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3357,Z6802,Z3357,Z3357⟩⟩,⟨⟨Z615,(R (R Z4670 u63 63) u127 127),Z7576,Z615⟩,⟨(R Z1579 u63 63),(R Z5346 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u98 Z2598 98),(R Z6152 u40 40),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3568,Z6897,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z840 65),(R Z4967 u93 93),Z7728,(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),(R Z5495 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2735,(R Z6429 u40 40),Z2735,Z2735⟩,⟨Z3784,Z7059,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,Z7122,(R u1 Z14 1)⟩,⟨Z885,Z5005,Z7779,Z885⟩,⟨Z1854,(R (R Z5561 u93 93) u109 109),Z1854,Z1854⟩,⟨(R u56 Z2826 56),Z6500,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4186 u63 63) u84 84) u127 127),Z7289,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5120 u84 84),Z1105,Z1105⟩,⟨Z2071,(R Z5726 u109 109),Z2071,Z2071⟩,⟨Z3117,Z6729,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z431 65),Z4447,(R (R Z7479 u40 40) u80 80),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),Z5245,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,(R Z5972 u80 80),Z2402,Z2402⟩,⟨Z3425,(R Z6834 u40 40),Z3425,Z3425⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4731 u63 63) u127 127),Z7602,(R Z675 u30 30)⟩,⟨(R Z1653 u80 80),(R Z5397 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2651,Z6244,Z2651,Z2651⟩,⟨Z3618,(R Z6937 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4052 u84 84),Z7174,(R u65 Z30 65)⟩,⟨Z935,(R Z5038 u117 117),Z7830,Z935⟩,⟨Z1879,Z5593,Z1879,Z1879⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z6551 u28 28) u40 40),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z297,(R Z4240 u117 117),Z7326,Z297⟩,⟨Z1127,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1127,Z1127⟩,⟨(R u106 (R u98 Z2177 98) 106),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨(R u126 Z3199 126),Z6760,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4530,Z7508,(R Z514 u12 12)⟩,⟨Z1389,(R Z5280 u107 107),Z1389,Z1389⟩,⟨(R (R Z2478 u40 40) u64 64),Z6031,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3472,(R Z6864 u40 40),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R Z4928 u107 107),Z7639,(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5431,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2672 56),(R Z6308 u80 80),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3674,Z6976,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,Z7211,(R u65 Z66 65)⟩,⟨Z977,(R (R Z5064 u84 84) u107 107),Z977,Z977⟩,⟨(R u98 Z1951 98),Z5632,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2958 121),Z6648,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7366,(R u71 Z326 71)⟩,⟨(R u56 Z1195 56),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2263 u42 42),(R (R Z5828 u109 109) u117 117),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3325,(R Z6782 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4620 u63 63) u107 107) u127 127),Z7548,(R u76 Z588 76)⟩,⟨(R u126 Z1546 126),(R (R Z5306 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),Z6104,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3522,Z6884,Z3522,Z3522⟩⟩,⟨⟨Z774,(R Z4950 u90 90),Z7702,Z774⟩,⟨Z1765,(R Z5474 u107 107),Z1765,Z1765⟩,⟨Z2700,Z6376,Z2700,Z2700⟩,⟨Z3756,Z7037,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z157,(R Z4138 u84 84),(R Z7254 u28 28),Z157⟩,⟨Z1049,(R Z5090 u84 84),Z1049,Z1049⟩,⟨(R u71 Z2007 71),(R Z5680 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),Z6700,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4364,(R Z7416 u80 80),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),Z5216,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2304,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2304,Z2304⟩,⟨Z3375,(R Z6808 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z625,Z4686,(R Z7583 u40 40),Z625⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5354 u90 90) u107 107),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2613,(R Z6176 u80 80),Z2613,Z2613⟩,⟨Z3574,Z6901,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4978 u63 63) u93 93) u127 127),(R Z7750 u28 28),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2772,Z6440,Z2772,Z2772⟩,⟨Z3806,Z7065,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R Z7133 u28 28),(R u1 Z18 1)⟩,⟨Z909,(R (R Z5011 u63 63) u127 127),(R Z7788 u40 40),Z909⟩,⟨(R u98 Z1859 98),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2837,(R Z6516 u40 40),Z2837,Z2837⟩⟩,⟨⟨Z266,Z4196,(R Z7298 u80 80),Z266⟩,⟨Z1109,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1109,Z1109⟩,⟨(R Z2079 u120 120),Z5732,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3121 u122 122),Z6735,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z457,(R (R Z4466 u63 63) u127 127),Z7489,Z457⟩,⟨Z1370,(R Z5254 u117 117),Z1370,Z1370⟩,⟨(R Z2427 u63 63),Z5988,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3441,Z6838,Z3441,Z3441⟩⟩,⟨⟨Z684,(R Z4906 u84 84),Z7614,Z684⟩,⟨(R Z1657 u80 80),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2659,(R Z6256 u28 28),Z2659,Z2659⟩,⟨Z3644,(R Z6942 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4062,Z7181,(R u65 Z34 65)⟩,⟨Z942,(R (R Z5046 u63 63) u127 127),Z7837,Z942⟩,⟨Z1894,Z5601,Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z6564 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4254 u90 90),Z7330,(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z5165 u84 84) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2198,Z2198⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6765,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4592 u107 107) u109 109),Z7515,(R u76 Z522 76)⟩,⟨(R u76 Z1426 76),(R (R Z5288 u109 109) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2488,(R Z6044 u80 80),Z2488,Z2488⟩,⟨Z3493,Z6868,Z3493,Z3493⟩⟩,⟨⟨(R u7 Z723 7),(R Z4933 u117 117),Z7669,(R u7 Z723 7)⟩,⟨(R u98 Z1741 98),Z5443,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u56 Z2677 56),(R Z6328 u80 80),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3725,Z6985,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4120 u63 63) u127 127),Z7220,(R u98 (R u65 Z70 65) 98)⟩,⟨Z986,(R (R Z5069 u84 84) u117 117),Z986,Z986⟩,⟨(R u98 Z1962 98),Z5641,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z2962 121),Z6664,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4322,Z7381,(R (R u71 Z333 71) u87 87)⟩,⟨Z1203,(R Z5195 u90 90),Z1203,Z1203⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z5839 u117 117),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3333,Z6793,Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4633 u109 109) u117 117),(R Z7559 u40 40),(R (R u76 Z595 76) u80 80)⟩,⟨Z1555,(R Z5315 u90 90),Z1555,Z1555⟩,⟨(R u121 Z2548 121),Z6120,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,Z6888,Z3531,Z3531⟩⟩,⟨⟨Z782,Z4955,Z7715,Z782⟩,⟨Z1771,(R Z5481 u109 109),Z1771,Z1771⟩,⟨(R (R Z2717 u84 84) u120 120),Z6400,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3763,Z7042,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,(R Z4147 u84 84),Z7263,Z164⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5096 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),(R (R Z5692 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6713,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4376 u93 93),(R Z7437 u80 80),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5223 u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2316,Z5910,Z2316,Z2316⟩,⟨Z3384,Z6816,Z3384,Z3384⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4696 u117 117),(R Z7588 u28 28),(R (R Z649 u93 93) u109 109)⟩,⟨Z1614,(R (R Z5364 u90 90) u107 107),Z1614,Z1614⟩,⟨Z2626,Z6192,Z2626,Z2626⟩,⟨Z3593,Z6906,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),(R Z4983 u109 109),(R Z7755 u28 28),(R u65 Z856 65)⟩,⟨Z1828,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1828,Z1828⟩,⟨(R u62 Z2781 62),(R Z6456 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3826,(R Z7076 u80 80),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,Z7084,(R u1 Z5 1)⟩,⟨Z876,(R Z4994 u109 109),(R (R Z7762 u28 28) u40 40),Z876⟩,⟨(R u98 Z1845 98),(R Z5535 u93 93),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u62 Z2790 62),(R Z6476 u40 40),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4168 u84 84),Z7277,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6718,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4400 u93 93),(R (R Z7449 u28 28) u80 80),(R u65 Z415 65)⟩,⟨Z1353,(R Z5233 u93 93),Z1353,Z1353⟩,⟨(R u62 Z2356 62),Z5942,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3412,Z6825,Z3412,Z3412⟩⟩,⟨⟨Z654,(R Z4716 u117 117),(R Z7594 u28 28),Z654⟩,⟨Z1633,(R (R Z5383 u90 90) u107 107),Z1633,Z1633⟩,⟨Z2640,(R Z6216 u40 40),Z2640,Z2640⟩,⟨Z3610,Z6920,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3876,Z7161,(R u65 Z23 65)⟩,⟨(R Z915 u90 90),(R Z5029 u109 109),Z7796,(R Z915 u90 90)⟩,⟨Z1864,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1864,Z1864⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6528,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z271,(R Z4218 u107 107),Z7313,Z271⟩,⟨Z1118,(R Z5133 u84 84),Z1118,Z1118⟩,⟨(R u57 Z2095 57),Z5741,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6747,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4484 u109 109),(R Z7496 u40 40),(R u106 Z473 106)⟩,⟨Z1376,Z5262,Z1376,Z1376⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6011 u40 40),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3451,(R Z6846 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z703 u110 110),(R Z4915 u84 84),(R Z7625 u40 40),(R Z703 u110 110)⟩,⟨(R u1 Z1678 1),(R Z5420 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2664,Z6280,Z2664,Z2664⟩,⟨Z3653,Z6955,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4092 u109 109),(R Z7195 u80 80),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R (R Z5056 u63 63) u127 127),Z7849,(R Z967 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5619 u107 107),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2945 57),Z6588,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4278 u90 90) u107 107),Z7349,(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z5172 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2210,Z2210⟩,⟨Z3317,Z6770,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z575 76),(R Z4602 u107 107),Z7520,(R u76 Z575 76)⟩,⟨Z1459,(R (R Z5297 u63 63) u127 127),Z1459,Z1459⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6064 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3503,(R Z6875 u40 40),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z748 71),(R Z4939 u90 90),(R Z7693 u28 28),(R u71 Z748 71)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z5456 u109 109),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2682,Z6352,Z2682,Z2682⟩,⟨Z3733,Z7020,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4127 u84 84) u90 90),Z7241,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1027,(R (R Z5076 u84 84) u90 90),Z1027,Z1027⟩,⟨Z1977,(R Z5654 u107 107),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6676 u40 40),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4346,(R Z7400 u80 80),(R u7 Z339 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5201 u90 90),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z5853 u117 117),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3352,Z6799,Z3352,Z3352⟩⟩,⟨⟨Z605,(R (R (R Z4648 u63 63) u109 109) u127 127),Z7572,Z605⟩,⟨Z1574,(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),Z1574,Z1574⟩,⟨(R Z2584 u34 34),Z6144,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3563,Z6894,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z817 1),Z4961,(R Z7724 u40 40),(R u1 Z817 1)⟩,⟨Z1790,Z5488,Z1790,Z1790⟩,⟨Z2729,Z6416,Z2729,Z2729⟩,⟨Z3778,Z7051,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R Z7102 u40 40),(R u1 Z11 1)⟩,⟨Z880,(R (R Z5001 u63 63) u127 127),(R Z7768 u28 28),Z880⟩,⟨Z1849,(R (R Z5553 u93 93) u107 107),Z1849,Z1849⟩,⟨(R u126 Z2818 126),Z6492,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4176 u84 84) u117 117),(R Z7285 u40 40),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1100 u30 30),(R Z5115 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2061,(R (R Z5721 u107 107) u117 117),Z2061,Z2061⟩,⟨Z3114,Z6725,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7470 u80 80),(R u65 Z424 65)⟩,⟨Z1360,Z5241,Z1360,Z1360⟩,⟨(R u62 Z2368 62),Z5964,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3418,Z6830,Z3418,Z3418⟩⟩,⟨⟨Z663,(R (R (R Z4720 u63 63) u117 117) u127 127),Z7599,Z663⟩,⟨Z1641,(R (R Z5391 u90 90) u109 109),Z1641,Z1641⟩,⟨Z2646,Z6232,Z2646,Z2646⟩,⟨Z3615,Z6926,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R Z7166 u40 40),(R u65 Z27 65)⟩,⟨Z922,(R Z5034 u109 109),Z7827,Z922⟩,⟨Z1874,(R Z5589 u107 107),Z1874,Z1874⟩,⟨(R u56 Z2882 56),(R Z6544 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z294,Z4231,(R Z7322 u28 28),Z294⟩,⟨Z1124,(R Z5141 u84 84),Z1124,Z1124⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6757,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4508,Z7503,(R u106 Z484 106)⟩,⟨Z1384,(R (R Z5267 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2461,Z6024,Z2461,Z2461⟩,⟨Z3469,Z6853,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R Z4921 u90 90),Z7631,(R u7 Z710 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5426 u93 93),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2669,(R Z6296 u80 80),Z2669,Z2669⟩,⟨Z3665,Z6965,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4102,Z7204,(R u65 Z63 65)⟩,⟨Z973,(R Z5060 u84 84),Z973,Z973⟩,⟨(R (R Z1945 u34 34) u40 40),(R Z5626 u109 109),(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨(R u121 Z2955 121),Z6632,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4296 u90 90),(R (R Z7357 u28 28) u40 40),(R u71 Z320 71)⟩,⟨Z1187,(R Z5181 u84 84),Z1187,Z1187⟩,⟨Z2248,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2248,Z2248⟩,⟨Z3321,Z6778,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z582 76),(R Z4616 u107 107),(R Z7529 u28 28),(R u76 Z582 76)⟩,⟨(R Z1472 u30 30),(R (R Z5302 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2518 57),(R Z6084 u40 40),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,Z6879,Z3517,Z3517⟩⟩,⟨⟨Z761,(R Z4945 u90 90),Z7698,Z761⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z5460 u117 117),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2686,Z6360,Z2686,Z2686⟩,⟨Z3741,(R Z7029 u40 40),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4131 u84 84),Z7246,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R (R Z5086 u84 84) u90 90),Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R (R Z5662 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R Z6684 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4354 u117 117),(R Z7408 u80 80),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2287 76),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3359,Z6804,Z3359,Z3359⟩⟩,⟨⟨Z620,(R (R Z4671 u63 63) u127 127),Z7577,Z620⟩,⟨Z1585,(R Z5350 u90 90),Z1585,Z1585⟩,⟨(R u98 Z2602 98),Z6160,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3569,Z6898,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z843 65),(R Z4968 u93 93),(R (R Z7736 u28 28) u40 40),(R u65 Z843 65)⟩,⟨Z1814,(R (R Z5498 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2738,(R Z6431 u40 40),Z2738,Z2738⟩,⟨Z3786,Z7061,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R Z7123 u40 40),(R u1 Z15 1)⟩,⟨Z887,Z5006,Z7780,Z887⟩,⟨(R u98 Z1855 98),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u56 Z2828 56),Z6508,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z247,(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7293 u80 80),Z247⟩,⟨Z1106,(R Z5121 u84 84),Z1106,Z1106⟩,⟨Z2074,(R (R Z5728 u109 109) u117 117),Z2074,Z2074⟩,⟨(R Z3118 u122 122),Z6731,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z436,Z4452,(R (R Z7481 u40 40) u80 80),Z436⟩,⟨(R Z1365 u28 28),(R (R Z5246 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2406,Z5976,Z2406,Z2406⟩,⟨Z3427,Z6835,Z3427,Z3427⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4732 u63 63) u127 127),Z7603,(R Z676 u30 30)⟩,⟨Z1654,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1654,Z1654⟩,⟨Z2655,Z6245,Z2655,Z2655⟩,⟨Z3619,(R Z6939 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4056,Z7175,(R u65 Z31 65)⟩,⟨Z938,(R (R Z5041 u63 63) u127 127),Z7831,Z938⟩,⟨Z1885,(R (R Z5597 u63 63) u127 127),Z1885,Z1885⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R Z6552 u28 28) u40 40),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨Z298,Z4248,(R Z7327 u40 40),Z298⟩,⟨Z1128,(R (R Z5158 u84 84) u107 107),Z1128,Z1128⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 Z3201 126),Z6761,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4534,Z7510,(R Z515 u12 12)⟩,⟨Z1390,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1390,Z1390⟩,⟨(R (R Z2479 u40 40) u64 64),Z6032,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3473,Z6865,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z719 7),(R Z4929 u109 109),Z7641,(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5437,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2673 56),(R (R Z6312 u28 28) u80 80),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3675,Z6978,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,Z7216,(R u65 Z67 65)⟩,⟨Z980,(R Z5066 u84 84),Z980,Z980⟩,⟨Z1954,(R Z5634 u117 117),Z1954,Z1954⟩,⟨(R u121 Z2959 121),Z6652,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4312 u63 63) u90 90) u127 127),Z7367,(R u71 Z327 71)⟩,⟨(R u56 Z1197 56),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3326,(R Z6786 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z592 76),(R Z4624 u109 109),Z7550,(R u76 Z592 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5308 u117 117),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u121 Z2541 121),Z6108,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,Z6885,Z3524,Z3524⟩⟩,⟨⟨Z778,(R (R (R Z4951 u63 63) u90 90) u127 127),Z7703,Z778⟩,⟨Z1767,(R Z5475 u107 107),Z1767,Z1767⟩,⟨Z2706,Z6380,Z2706,Z2706⟩,⟨Z3759,(R Z7038 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z160,(R Z4142 u84 84),Z7258,Z160⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5091 u84 84),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u71 Z2010 71),(R (R Z5683 u109 109) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3046 121),Z6704,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4366 u63 63) u127 127),(R (R Z7418 u40 40) u80 80),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R Z5218 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2308,Z5890,Z2308,Z2308⟩,⟨Z3376,Z6811,Z3376,Z3376⟩⟩,⟨⟨Z626,Z4688,Z7584,Z626⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5356 u90 90),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2619,Z6180,Z2619,Z2619⟩,⟨Z3579,(R Z6902 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),Z4979,(R Z7751 u28 28),(R u65 Z851 65)⟩,⟨Z1818,(R Z5509 u93 93),Z1818,Z1818⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6444,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3818,Z7066,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R Z7153 u40 40),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5021 u107 107) u109 109),(R Z7789 u40 40),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1860 98),(R (R Z5573 u93 93) u117 117),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2838,Z6520,Z2838,Z2838⟩⟩,⟨⟨Z267,(R Z4200 u93 93),(R Z7300 u80 80),Z267⟩,⟨Z1113,(R Z5127 u84 84),Z1113,Z1113⟩,⟨(R Z2080 u120 120),(R Z5734 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3123 u122 122),Z6742,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4467 u63 63) u127 127),Z7490,(R Z461 u12 12)⟩,⟨Z1372,Z5256,Z1372,Z1372⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z5992 u28 28),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3443,(R Z6841 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z695,(R Z4909 u84 84),Z7615,Z695⟩,⟨(R Z1658 u80 80),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2660,Z6260,Z2660,Z2660⟩,⟨Z3645,Z6948,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z4064,Z7184,Z35⟩,⟨Z943,(R Z5047 u117 117),Z7840,Z943⟩,⟨Z1895,Z5602,Z1895,Z1895⟩,⟨(R u57 Z2941 57),(R Z6568 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4256 u90 90),Z7332,(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R (R Z5167 u84 84) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2200,(R (R Z5803 u107 107) u117 117),Z2200,Z2200⟩,⟨(R u126 Z3302 126),Z6766,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4594 u107 107),Z7516,(R u76 Z525 76)⟩,⟨Z1427,(R Z5290 u109 109),Z1427,Z1427⟩,⟨Z2497,Z6048,Z2497,Z2497⟩,⟨Z3495,(R Z6869 u40 40),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z725 7),Z4935,Z7685,(R u7 Z725 7)⟩,⟨(R u106 (R u98 Z1743 98) 106),(R Z5445 u107 107),(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨(R u56 Z2678 56),(R (R Z6332 u40 40) u80 80),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3727,Z6988,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4122 u84 84),(R Z7222 u40 40),(R u98 (R u65 Z71 65) 98)⟩,⟨Z989,(R Z5071 u84 84),Z989,Z989⟩,⟨(R u98 Z1963 98),(R (R Z5642 u63 63) u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2963 121),Z6668,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,Z4326,(R Z7389 u40 40),Z334⟩,⟨Z1222,(R Z5196 u90 90),Z1222,Z1222⟩,⟨(R u106 Z2279 106),(R (R Z5842 u63 63) u127 127),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3335,Z6794,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4636 u109 109) u117 117),Z7561,(R u76 Z596 76)⟩,⟨Z1556,(R Z5316 u90 90),Z1556,Z1556⟩,⟨Z2560,Z6124,Z2560,Z2560⟩,⟨Z3545,Z6889,Z3545,Z3545⟩⟩,⟨⟨(R Z783 u12 12),(R Z4957 u107 107),Z7716,(R Z783 u12 12)⟩,⟨Z1773,(R Z5482 u109 109),Z1773,Z1773⟩,⟨(R (R Z2718 u84 84) u120 120),Z6404,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3764,Z7046,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4154 u84 84) u107 107),Z7272,(R Z165 u12 12)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5098 u84 84) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2018 71),(R Z5694 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z6714,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R Z4380 u93 93),(R (R Z7439 u40 40) u80 80),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),(R Z5224 u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2318,Z5918,Z2318,Z2318⟩,⟨Z3385,Z6817,Z3385,Z3385⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4704,(R Z7590 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5365 u90 90) u109 109),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2631,(R Z6196 u28 28),Z2631,Z2631⟩,⟨Z3594,(R Z6912 u40 40),Z3594,Z3594⟩⟩,⟨⟨Z859,Z4985,(R Z7757 u28 28),Z859⟩,⟨Z1838,(R Z5525 u93 93),Z1838,Z1838⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6460,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3827,(R (R Z7077 u40 40) u80 80),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R Z7090 u40 40),(R u1 Z6 1)⟩,⟨Z877,Z4995,(R Z7763 u28 28),Z877⟩,⟨(R u98 Z1846 98),(R Z5536 u93 93),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u62 Z2792 62),Z6480,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4170 u84 84),(R Z7278 u40 40),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1088,Z1088⟩,⟨Z2024,(R (R Z5707 u63 63) u127 127),Z2024,Z2024⟩,⟨Z3104,Z6719,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4408 u93 93) u117 117),(R (R Z7456 u40 40) u80 80),(R u65 Z418 65)⟩,⟨Z1355,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1355,Z1355⟩,⟨(R u62 Z2358 62),Z5950,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3413,Z6826,Z3413,Z3413⟩⟩,⟨⟨Z656,(R (R (R Z4717 u63 63) u117 117) u127 127),(R Z7595 u28 28),Z656⟩,⟨Z1634,(R (R Z5384 u90 90) u107 107),Z1634,Z1634⟩,⟨Z2643,Z6220,Z2643,Z2643⟩,⟨Z3611,Z6921,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3877,(R Z7163 u40 40),(R u65 Z24 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5030 u109 109),(R Z7823 u40 40),(R (R Z916 u84 84) u90 90)⟩,⟨Z1869,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1869,Z1869⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6529,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z287,(R Z4221 u109 109),Z7316,Z287⟩,⟨Z1119,(R Z5136 u84 84),Z1119,Z1119⟩,⟨(R u57 Z2100 57),(R (R Z5742 u63 63) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z3181 62),Z6748,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z477 76),Z4496,Z7497,(R u76 Z477 76)⟩,⟨Z1377,Z5263,Z1377,Z1377⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6012 u40 40),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3454,(R Z6847 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4917 u84 84) u117 117),Z7627,(R (R Z704 u80 80) u110 110)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5423 u93 93) u109 109),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2665,Z6284,Z2665,Z2665⟩,⟨Z3656,Z6957,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4098,(R (R Z7197 u40 40) u80 80),(R u1 Z41 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5057 u84 84) u90 90),Z7852,(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5621 u107 107) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2946 57),Z6592,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4284 u90 90) u109 109),Z7351,(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5174 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2213,(R Z5817 u109 109),Z2213,Z2213⟩,⟨Z3318,Z6772,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z576 76),(R Z4603 u107 107),(R Z7524 u28 28),(R u76 Z576 76)⟩,⟨Z1461,Z5298,Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z6068,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R Z6876 u40 40),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z749 71),(R Z4940 u90 90),(R Z7694 u28 28),(R u71 Z749 71)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5457,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u56 Z2683 56),Z6356,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3735,Z7023,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4128 u84 84) u90 90),Z7242,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R (R Z5077 u84 84) u90 90),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z5655 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z6677 u40 40),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z340 7),Z4348,(R Z7404 u80 80),(R u7 Z340 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5202 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z5855,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3353,Z6800,Z3353,Z3353⟩⟩,⟨⟨Z606,Z4666,(R Z7573 u40 40),Z606⟩,⟨(R Z1577 u63 63),(R Z5340 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2585 u34 34),Z6148,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3564,Z6895,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z823 1),(R Z4962 u117 117),(R Z7725 u40 40),(R u1 Z823 1)⟩,⟨Z1791,(R Z5490 u117 117),Z1791,Z1791⟩,⟨Z2731,Z6424,Z2731,Z2731⟩,⟨Z3780,Z7055,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,Z7104,(R u1 Z12 1)⟩,⟨Z881,(R Z5003 u107 107),(R Z7777 u40 40),Z881⟩,⟨Z1850,(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127),Z1850,Z1850⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6495 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4182 u84 84),Z7287,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R Z5118 u84 84) u107 107),Z1103,Z1103⟩,⟨Z2067,(R (R (R Z5724 u63 63) u107 107) u127 127),Z2067,Z2067⟩,⟨Z3115,(R Z6726 u40 40),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z427 65),(R Z4434 u107 107),(R Z7472 u80 80),(R u65 Z427 65)⟩,⟨Z1361,Z5242,Z1361,Z1361⟩,⟨(R Z2370 u42 42),Z5967,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3422,Z6832,Z3422,Z3422⟩⟩,⟨⟨Z665,(R (R Z4729 u63 63) u127 127),(R Z7600 u40 40),Z665⟩,⟨Z1643,(R (R Z5395 u90 90) u109 109),Z1643,Z1643⟩,⟨Z2648,(R Z6236 u80 80),Z2648,Z2648⟩,⟨Z3616,Z6929,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3939 u107 107),Z7167,(R u65 Z28 65)⟩,⟨Z926,(R (R (R Z5035 u63 63) u109 109) u127 127),Z7828,Z926⟩,⟨Z1876,Z5591,Z1876,Z1876⟩,⟨(R u56 Z2885 56),(R Z6548 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z295,Z4232,Z7323,Z295⟩,⟨Z1125,(R Z5142 u84 84),Z1125,Z1125⟩,⟨(R u106 (R u98 Z2164 98) 106),(R (R Z5752 u63 63) u127 127),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R u126 Z3195 126),Z6758,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z493,(R (R Z4510 u63 63) u127 127),Z7505,Z493⟩,⟨Z1385,(R (R Z5277 u107 107) u109 109),Z1385,Z1385⟩,⟨Z2467,Z6028,Z2467,Z2467⟩,⟨Z3470,Z6854,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),Z4922,Z7634,(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,(R Z6300 u80 80),Z2670,Z2670⟩,⟨Z3666,(R Z6966 u40 40),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,Z7208,(R u65 Z64 65)⟩,⟨Z974,(R Z5061 u84 84),Z974,Z974⟩,⟨(R Z1948 u40 40),(R (R Z5628 u109 109) u117 117),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u121 Z2956 121),(R Z6636 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4306 u90 90),(R Z7358 u28 28),(R u71 Z322 71)⟩,⟨(R u56 Z1191 56),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2250,(R (R Z5824 u109 109) u117 117),Z2250,Z2250⟩,⟨Z3322,(R Z6779 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z7534 u40 40),(R u76 Z586 76)⟩,⟨(R u126 Z1541 126),(R Z5303 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2524 57),Z6092,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3519,Z6881,Z3519,Z3519⟩⟩,⟨⟨Z762,(R Z4946 u90 90),Z7699,Z762⟩,⟨(R u106 (R u98 Z1758 98) 106),(R (R Z5463 u63 63) u127 127),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2694,(R Z6364 u28 28),Z2694,Z2694⟩,⟨Z3742,Z7031,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4134 u84 84) u93 93),Z7247,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z5674 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),(R Z6688 u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4356 u117 117),(R Z7412 u80 80),(R u71 Z364 71)⟩,⟨(R u57 Z1245 57),Z5210,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2288 76),(R (R Z5862 u63 63) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3372,Z6806,Z3372,Z3372⟩⟩,⟨⟨Z621,Z4674,(R Z7578 u28 28),Z621⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u98 Z2605 98),Z6168,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3570,Z6899,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4971 u93 93) u109 109),(R Z7737 u28 28),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),(R Z5499 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2740,(R Z6432 u40 40),Z2740,Z2740⟩,⟨Z3789,(R Z7063 u40 40),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,Z7126,(R u1 Z16 1)⟩,⟨Z888,Z5007,Z7781,Z888⟩,⟨(R u98 Z1856 98),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u56 Z2829 56),Z6512,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z262,(R Z4192 u90 90),(R Z7294 u80 80),Z262⟩,⟨Z1107,(R (R Z5123 u84 84) u117 117),Z1107,Z1107⟩,⟨(R Z2077 u120 120),(R Z5730 u109 109),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3119 u122 122),Z6732,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z440,(R Z4453 u117 117),(R Z7483 u80 80),Z440⟩,⟨Z1368,Z5247,Z1368,Z1368⟩,⟨Z2412,Z5980,Z2412,Z2412⟩,⟨Z3428,Z6836,Z3428,Z3428⟩⟩,⟨⟨(R Z677 u30 30),(R Z4904 u84 84),Z7604,(R Z677 u30 30)⟩,⟨(R Z1655 u80 80),(R Z5403 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2656,Z6248,Z2656,Z2656⟩,⟨Z3620,(R Z6940 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4058 u90 90),(R Z7178 u28 28),(R u65 Z32 65)⟩,⟨Z940,(R Z5043 u117 117),(R Z7833 u40 40),Z940⟩,⟨Z1888,(R Z5599 u107 107),Z1888,Z1888⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6556 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4251 u63 63) u127 127),Z7328,(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,(R Z5796 u107 107),Z2194,Z2194⟩,⟨(R u126 Z3203 126),Z6762,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4551 u63 63) u127 127),(R Z7512 u28 28),(R Z518 u12 12)⟩,⟨Z1391,(R Z5285 u109 109),Z1391,Z1391⟩,⟨(R (R Z2480 u40 40) u64 64),Z6036,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3488,Z6866,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z720 7),Z4930,(R (R Z7647 u28 28) u40 40),(R u7 Z720 7)⟩,⟨(R u98 Z1739 98),(R Z5439 u117 117),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2675,(R Z6316 u80 80),Z2675,Z2675⟩,⟨Z3716,Z6979,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4118 u63 63) u127 127),(R Z7217 u28 28),(R u98 (R u65 Z68 65) 98)⟩,⟨Z982,(R Z5067 u84 84),Z982,Z982⟩,⟨(R u98 Z1956 98),(R (R Z5637 u63 63) u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u121 Z2960 121),(R Z6656 u40 40),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4316 u93 93),(R Z7378 u40 40),(R u71 Z329 71)⟩,⟨Z1199,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1199,Z1199⟩,⟨(R (R Z2265 u12 12) u42 42),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3328,(R (R Z6788 u40 40) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4628 u109 109),(R Z7557 u40 40),(R (R u76 Z593 76) u80 80)⟩,⟨Z1553,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z6112 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,(R Z6886 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R Z779 u12 12),(R Z4952 u93 93),(R Z7713 u40 40),(R Z779 u12 12)⟩,⟨Z1768,(R (R Z5477 u107 107) u117 117),Z1768,Z1768⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6384 u40 40),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3760,Z7039,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4144 u84 84),Z7261,(R Z162 u12 12)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5093 u84 84) u107 107),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2012 71),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),Z6708,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4368 u63 63) u127 127),(R Z7419 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5221 u63 63) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2310,Z5902,Z2310,Z2310⟩,⟨Z3378,(R Z6813 u40 40),Z3378,Z3378⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4690 u63 63) u127 127),Z7586,(R Z646 u93 93)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5357 u90 90),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2620,Z6184,Z2620,Z2620⟩,⟨Z3589,Z6903,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),Z4980,(R Z7752 u28 28),(R u65 Z853 65)⟩,⟨Z1826,(R (R Z5513 u93 93) u109 109),Z1826,Z1826⟩,⟨(R u62 Z2777 62),Z6448,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3820,(R Z7070 u80 80),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,Z7155,(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5023 u107 107),Z7791,(R (R Z912 u84 84) u90 90)⟩,⟨Z1861,(R Z5575 u93 93),Z1861,Z1861⟩,⟨(R Z2851 u63 63),Z6521,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z268,Z4202,Z7307,Z268⟩,⟨Z1114,(R (R Z5129 u84 84) u107 107),Z1114,Z1114⟩,⟨(R Z2081 u120 120),Z5736,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3124,(R Z6743 u40 40),Z3124,Z3124⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4468 u63 63) u127 127),(R Z7491 u28 28),(R (R Z462 u12 12) u42 42)⟩,⟨Z1373,(R (R Z5257 u63 63) u127 127),Z1373,Z1373⟩,⟨(R (R Z2449 u107 107) u109 109),Z5996,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3445,(R (R Z6843 u28 28) u40 40),Z3445,Z3445⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4910 u84 84),Z7616,(R (R Z700 u80 80) u110 110)⟩,⟨Z1659,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1659,Z1659⟩,⟨Z2661,Z6268,Z2661,Z2661⟩,⟨Z3647,(R Z6949 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4068 u93 93),Z7185,(R u1 Z36 1)⟩,⟨Z958,(R (R Z5050 u63 63) u127 127),(R Z7843 u40 40),Z958⟩,⟨Z1897,(R Z5604 u117 117),Z1897,Z1897⟩,⟨(R u57 Z2942 57),Z6576,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4260 u90 90) u93 93),(R Z7333 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2204,Z2204⟩,⟨(R u126 Z3303 126),Z6767,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z531,(R Z4596 u107 107),(R Z7517 u40 40),Z531⟩,⟨(R u76 Z1430 76),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6052,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3498,Z6870,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4936 u63 63) u127 127),(R Z7690 u28 28),(R u71 Z742 71)⟩,⟨(R u106 (R u98 Z1746 98) 106),Z5447,(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨(R u56 Z2679 56),(R Z6336 u80 80),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3729,Z6990,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z88,(R Z4124 u84 84),Z7223,Z88⟩,⟨(R Z992 u28 28),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1966,(R (R Z5646 u63 63) u127 127),Z1966,Z1966⟩,⟨(R (R u121 Z2964 121) u122 122),Z6672,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4328,Z7392,(R u7 Z335 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5197 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u106 Z2280 106),(R (R Z5846 u63 63) u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3339,Z6795,Z3339,Z3339⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4644 u109 109),Z7562,(R (R u76 Z597 76) u80 80)⟩,⟨Z1558,(R Z5320 u90 90),Z1558,Z1558⟩,⟨Z2567,Z6128,Z2567,Z2567⟩,⟨Z3547,Z6890,Z3547,Z3547⟩⟩,⟨⟨(R Z784 u12 12),(R Z4958 u109 109),Z7717,(R Z784 u12 12)⟩,⟨Z1787,(R Z5483 u109 109),Z1787,Z1787⟩,⟨Z2722,Z6407,Z2722,Z2722⟩,⟨Z3765,(R Z7048 u40 40),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4156 u84 84) u107 107),(R Z7273 u40 40),(R Z166 u12 12)⟩,⟨Z1076,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5696,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3092 u64 64),Z6715,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4388 u93 93) u107 107),(R Z7440 u80 80),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5227 u93 93) u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2319,Z5926,Z2319,Z2319⟩,⟨Z3386,Z6818,Z3386,Z3386⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4706 u63 63) u127 127),(R Z7591 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5366 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6200,Z2632,Z2632⟩,⟨Z3595,Z6913,Z3595,Z3595⟩⟩,⟨⟨Z864,(R Z4987 u117 117),(R (R Z7759 u28 28) u40 40),Z864⟩,⟨(R (R Z1839 u34 34) u40 40),(R Z5527 u93 93),(R (R Z1839 u34 34) u40 40),(R (R Z1839 u34 34) u40 40)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6468,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3828,(R Z7079 u80 80),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,Z7096,(R u1 Z7 1)⟩,⟨Z878,(R Z4998 u117 117),(R Z7764 u28 28),Z878⟩,⟨(R u98 Z1847 98),(R (R Z5538 u93 93) u117 117),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u126 Z2815 126),Z6484,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4171 u84 84),(R Z7283 u40 40),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1089,(R (R Z5113 u84 84) u93 93),Z1089,Z1089⟩,⟨Z2057,(R (R Z5717 u107 107) u109 109),Z2057,Z2057⟩,⟨Z3105,Z6720,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7459 u80 80),(R u65 Z421 65)⟩,⟨Z1358,(R Z5238 u107 107),Z1358,Z1358⟩,⟨(R u62 Z2362 62),Z5956,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3415,Z6827,Z3415,Z3415⟩⟩,⟨⟨Z657,(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7596 u28 28),Z657⟩,⟨Z1637,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1637,Z1637⟩,⟨Z2644,Z6224,Z2644,Z2644⟩,⟨Z3613,Z6923,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R Z7164 u40 40),(R u65 Z25 65)⟩,⟨Z917,(R Z5031 u109 109),(R Z7824 u40 40),Z917⟩,⟨Z1871,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1871,Z1871⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6532,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z290,(R Z4224 u109 109),Z7320,Z290⟩,⟨Z1121,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1121,Z1121⟩,⟨(R u57 Z2102 57),(R (R Z5746 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 Z3182 62),Z6750,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4500 u117 117),Z7499,(R u106 (R u76 Z479 76) 106)⟩,⟨Z1379,(R Z5264 u117 117),Z1379,Z1379⟩,⟨Z2454,Z6016,Z2454,Z2454⟩,⟨Z3456,Z6849,Z3456,Z3456⟩⟩,⟨⟨Z705,(R Z4919 u84 84),Z7628,Z705⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5424 u93 93),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2666,Z6288,Z2666,Z2666⟩,⟨Z3661,Z6960,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4099,(R Z7198 u80 80),(R u1 Z43 1)⟩,⟨(R Z969 u87 87),(R Z5058 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2948 57),Z6596,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4290 u90 90),(R Z7353 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,(R (R Z5819 u109 109) u117 117),Z2242,Z2242⟩,⟨Z3319,Z6775,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4608 u107 107) u117 117),(R (R Z7526 u28 28) u40 40),(R u76 Z580 76)⟩,⟨(R Z1469 u30 30),(R Z5299 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2512 57),Z6076,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3509,(R Z6877 u40 40),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z751 71),(R Z4941 u90 90),(R Z7695 u28 28),(R u71 Z751 71)⟩,⟨(R u98 Z1754 98),Z5458,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u56 Z2684 56),Z6357,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3738,Z7024,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4129 u84 84),(R Z7243 u40 40),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1038,(R (R Z5081 u84 84) u90 90),Z1038,Z1038⟩,⟨(R u7 Z1992 7),Z5656,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6680 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4350,(R Z7405 u80 80),(R u7 Z342 7)⟩,⟨Z1235,(R (R Z5204 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2285,(R (R Z5856 u63 63) u127 127),Z2285,Z2285⟩,⟨Z3355,(R Z6801 u40 40),Z3355,Z3355⟩⟩,⟨⟨Z609,Z4668,Z7575,Z609⟩,⟨(R Z1578 u63 63),(R (R Z5343 u90 90) u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2586 u34 34),(R Z6151 u40 40),(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3566,(R Z6896 u40 40),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4965 u63 63) u127 127),Z7727,(R u1 Z827 1)⟩,⟨Z1797,(R (R Z5493 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2732,Z6428,Z2732,Z2732⟩,⟨Z3783,Z7056,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,Z7105,(R u1 Z13 1)⟩,⟨Z882,(R Z5004 u109 109),Z7778,Z882⟩,⟨Z1851,(R (R Z5559 u93 93) u109 109),Z1851,Z1851⟩,⟨Z2825,(R Z6496 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4184 u84 84),Z7288,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R (R Z5119 u84 84) u109 109),Z1104,Z1104⟩,⟨Z2069,(R Z5725 u109 109),Z2069,Z2069⟩,⟨Z3116,Z6728,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z428 65),(R Z4440 u109 109),(R (R Z7474 u40 40) u80 80),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R Z5243 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z5968,Z2401,Z2401⟩,⟨Z3424,Z6833,Z3424,Z3424⟩⟩,⟨⟨Z667,(R (R Z4730 u63 63) u127 127),Z7601,Z667⟩,⟨Z1650,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),Z1650,Z1650⟩,⟨Z2649,Z6240,Z2649,Z2649⟩,⟨Z3617,(R Z6934 u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4050 u84 84),(R Z7173 u80 80),(R u65 Z29 65)⟩,⟨Z928,Z5036,Z7829,Z928⟩,⟨Z1877,Z5592,Z1877,Z1877⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R Z6549 u28 28) u40 40),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨Z296,Z4236,Z7325,Z296⟩,⟨Z1126,(R (R Z5144 u84 84) u117 117),Z1126,Z1126⟩,⟨(R u106 (R u98 Z2171 98) 106),(R (R Z5790 u107 107) u109 109),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u126 Z3197 126),(R Z6759 u40 40),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z512,(R Z4524 u109 109),Z7506,Z512⟩,⟨Z1386,(R Z5279 u107 107),Z1386,Z1386⟩,⟨(R (R Z2475 u40 40) u64 64),Z6029,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3471,Z6863,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),Z4926,Z7636,(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2671 56),(R Z6304 u80 80),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3672,Z6969,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4105 u117 117),(R Z7210 u40 40),(R u98 (R u65 Z65 65) 98)⟩,⟨Z976,(R Z5062 u84 84),Z976,Z976⟩,⟨(R (R Z1950 u34 34) u40 40),(R (R (R Z5631 u63 63) u109 109) u127 127),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R u121 Z2957 121),Z6644,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4310 u63 63) u90 90) u127 127),Z7363,(R u71 Z324 71)⟩,⟨Z1193,(R Z5185 u84 84),Z1193,Z1193⟩,⟨Z2259,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2259,Z2259⟩,⟨Z3324,(R Z6780 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7547 u40 40),(R u76 Z587 76)⟩,⟨(R u126 Z1542 126),Z5305,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2530,Z6100,Z2530,Z2530⟩,⟨Z3521,Z6882,Z3521,Z3521⟩⟩,⟨⟨Z773,(R (R Z4948 u90 90) u117 117),(R Z7700 u40 40),Z773⟩,⟨(R u98 Z1761 98),(R (R Z5473 u107 107) u109 109),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2695,Z6368,Z2695,Z2695⟩,⟨Z3754,Z7032,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4136 u84 84) u93 93),(R (R Z7252 u28 28) u40 40),Z141⟩,⟨Z1047,(R Z5089 u84 84),Z1047,Z1047⟩,⟨(R u7 Z1997 7),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6692,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4362,(R (R Z7413 u28 28) u80 80),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z5215,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2299,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2299,Z2299⟩,⟨Z3373,Z6807,Z3373,Z3373⟩⟩,⟨⟨Z623,(R Z4680 u117 117),Z7581,Z623⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5352 u90 90),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2608 u122 122),Z6172,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3572,Z6900,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4975 u93 93) u117 117),(R (R Z7749 u28 28) u40 40),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),(R (R Z5502 u63 63) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2741,Z6436,Z2741,Z2741⟩,⟨Z3803,Z7064,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R (R Z7132 u28 28) u40 40),(R u1 Z17 1)⟩,⟨Z897,(R Z5008 u117 117),(R Z7787 u40 40),Z897⟩,⟨(R u98 Z1857 98),(R Z5566 u93 93),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u56 Z2831 56),(R Z6515 u40 40),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z265,Z4194,(R Z7295 u80 80),Z265⟩,⟨Z1108,(R Z5125 u84 84),Z1108,Z1108⟩,⟨Z2078,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2078,Z2078⟩,⟨(R Z3120 u122 122),(R Z6733 u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z446,(R Z4455 u117 117),(R Z7484 u80 80),Z446⟩,⟨Z1369,Z5253,Z1369,Z1369⟩,⟨(R Z2425 u63 63),Z5984,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3430,Z6837,Z3430,Z3430⟩⟩,⟨⟨Z683,(R (R Z4905 u84 84) u90 90),(R Z7613 u40 40),Z683⟩,⟨(R Z1656 u80 80),(R Z5406 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2658,Z6252,Z2658,Z2658⟩,⟨Z3642,(R (R Z6941 u40 40) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4060 u90 90),Z7179,(R u65 Z33 65)⟩,⟨Z941,Z5045,(R Z7835 u40 40),Z941⟩,⟨Z1893,(R Z5600 u109 109),Z1893,Z1893⟩,⟨(R u57 Z2938 57),(R Z6560 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4252 u63 63) u127 127),Z7329,(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,(R (R Z5798 u107 107) u117 117),Z2196,Z2196⟩,⟨(R u126 Z3208 126),(R Z6764 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z519,(R (R Z4590 u107 107) u109 109),Z7513,Z519⟩,⟨Z1393,(R Z5287 u109 109),Z1393,Z1393⟩,⟨Z2485,Z6040,Z2485,Z2485⟩,⟨Z3489,Z6867,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),Z4931,(R Z7650 u28 28),(R u7 Z722 7)⟩,⟨(R u106 (R u98 Z1740 98) 106),(R (R Z5442 u63 63) u127 127),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨Z2676,(R Z6324 u80 80),Z2676,Z2676⟩,⟨Z3722,Z6980,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4119 u63 63) u127 127),Z7218,(R u65 Z69 65)⟩,⟨Z983,(R Z5068 u84 84),Z983,Z983⟩,⟨(R u98 Z1957 98),(R Z5639 u117 117),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2961 121),Z6660,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4319,Z7379,(R u71 Z331 71)⟩,⟨(R u56 Z1200 56),(R Z5193 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3331,(R Z6791 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4632 u109 109),(R Z7558 u40 40),(R (R u76 Z594 76) u80 80)⟩,⟨Z1554,(R (R Z5312 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z6116,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3530,Z6887,Z3530,Z3530⟩⟩,⟨⟨(R Z780 u12 12),Z4954,Z7714,(R Z780 u12 12)⟩,⟨Z1770,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1770,Z1770⟩,⟨(R (R Z2715 u84 84) u120 120),Z6392,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3762,Z7040,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4146 u84 84),Z7262,(R Z163 u12 12)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5095 u84 84),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2013 71),(R Z5689 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3059 121),Z6712,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,(R Z4369 u93 93),(R Z7421 u80 80),Z387⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5222 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2313,Z5906,Z2313,Z2313⟩,⟨Z3382,Z6814,Z3382,Z3382⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4692 u63 63) u127 127),Z7587,(R Z647 u109 109)⟩,⟨Z1606,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1606,Z1606⟩,⟨Z2623,Z6188,Z2623,Z2623⟩,⟨Z3591,Z6905,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),(R Z4982 u107 107),(R (R Z7754 u28 28) u40 40),(R u65 Z854 65)⟩,⟨Z1827,(R (R Z5517 u93 93) u117 117),Z1827,Z1827⟩,⟨(R u62 Z2780 62),Z6452,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3823,(R Z7073 u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R Z7158 u40 40),(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R (R Z5025 u107 107) u117 117),Z7792,(R Z913 u84 84)⟩,⟨Z1862,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1862,Z1862⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6524,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z269,Z4208,Z7308,Z269⟩,⟨Z1115,(R Z5131 u84 84),Z1115,Z1115⟩,⟨(R Z2082 u120 120),(R (R Z5737 u63 63) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6745,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z467 76),Z4472,Z7492,(R u76 Z467 76)⟩,⟨Z1374,(R Z5260 u109 109),Z1374,Z1374⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6004,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3446,(R Z6844 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z4912 u84 84) u107 107),(R Z7623 u40 40),(R (R Z701 u80 80) u110 110)⟩,⟨(R u1 Z1672 1),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2662,Z6272,Z2662,Z2662⟩,⟨Z3649,Z6953,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4076,Z7186,(R u1 Z37 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5052 u117 117),(R Z7844 u40 40),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1919 u109 109),(R (R Z5607 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2943 57),Z6580,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4266 u90 90),Z7344,(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R (R Z5170 u84 84) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2206,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2206,Z2206⟩,⟨(R u126 Z3306 126),Z6768,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4598 u107 107),Z7518,(R Z545 u107 107)⟩,⟨(R u76 Z1439 76),Z5292,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6056,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3500,Z6871,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),(R Z4937 u90 90),(R Z7691 u28 28),(R u71 Z745 71)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z5450 u117 117),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2680,(R Z6340 u80 80),Z2680,Z2680⟩,⟨Z3730,(R (R Z6996 u28 28) u40 40),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4125 u84 84) u90 90),Z7225,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z995 u28 28),(R (R Z5073 u84 84) u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u98 Z1969 98),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6673 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4334 u107 107),Z7393,(R u7 Z336 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5199 u90 90) u107 107),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3341,(R Z6796 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7568 u28 28),(R (R u76 Z598 76) u80 80)⟩,⟨Z1559,(R Z5321 u90 90),Z1559,Z1559⟩,⟨(R Z2581 u34 34),(R Z6132 u28 28),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3548,(R Z6891 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z811,Z4959,(R Z7718 u40 40),Z811⟩,⟨Z1788,(R (R Z5484 u109 109) u117 117),Z1788,Z1788⟩,⟨Z2723,Z6408,Z2723,Z2723⟩,⟨Z3775,Z7049,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4160 u84 84) u109 109),Z7274,(R Z190 u84 84)⟩,⟨Z1077,(R (R Z5104 u84 84) u93 93),Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R (R Z5697 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6716 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4392 u93 93) u109 109),(R Z7442 u80 80),(R u1 Z401 1)⟩,⟨Z1341,(R Z5229 u93 93),Z1341,Z1341⟩,⟨Z2320,Z5930,Z2320,Z2320⟩,⟨Z3388,Z6820,Z3388,Z3388⟩⟩,⟨⟨Z652,(R (R Z4707 u63 63) u127 127),(R (R Z7592 u28 28) u40 40),Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5369 u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2634,Z6208,Z2634,Z2634⟩,⟨Z3596,Z6918,Z3596,Z3596⟩⟩,⟨⟨Z866,(R (R Z4990 u63 63) u127 127),(R (R Z7760 u28 28) u40 40),Z866⟩,⟨(R Z1843 u40 40),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6472,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3829,(R Z7080 u80 80),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41291 ok41291)
